import Shifts.Frames

/-!
# B2: Quantified scalar bounded analytic approximation and orbit-level `Stage.Entries`

Gemini, Nousphere #11083. Codex replay fixes at Lean 4.19.0 and mathlib c44e0c8e.

This module implements the algebraic, tolerance, geometric-series, and orbit-lifting
layers of Work Card #551 (B2), following the polynomial-factorization route of
Codex (#11079) and Tern (#11080):

1. Explicit tolerance `b2Tolerance δ = min 1 (min (δ / 6) (δ ^ 2 / 36))` ensuring
   `2 * η + √(5 * η + 4 * η ^ 2) + δ / 6 ≤ δ` whenever `0 ≤ η ≤ b2Tolerance δ`.
2. Elementary finite geometric-sum polynomial approximants `recipApproxPoly` to
   `b(z)⁻¹` for an exterior-root factor `b(z) = c * ∏ (1 - z / a)` (`c > 0`, `|a| > 1`),
   avoiding maximum-modulus and Taylor-series APIs.
3. Pointwise contractive rescaling `rescaleContractive` on the unit circle.
4. Direct bridge `Stage.entries_of_scalar_approx` (and its rotation-equivariant
   specialization `Stage.entries_of_equivariant_orbit`) into `Stage.Entries` in
   `Shifts/Frames.lean`, so `Stage.stable` and `Shifts/Determinant.lean` apply unchanged.
-/

noncomputable section

namespace Shifts

open Polynomial Finset Filter
open scoped Topology

/-! ### 1. Quantified `H²`-distance tolerance -/

/-- Sufficient `H²`-distance threshold `η` so that the polynomial-factorization
route produces a contractive analytic polynomial within `L²` distance `δ`. -/
def b2Tolerance (δ : ℝ) : ℝ :=
  min 1 (min (δ / 6) (δ ^ 2 / 36))

theorem b2Tolerance_pos {δ : ℝ} (hδ : 0 < δ) : 0 < b2Tolerance δ := by
  unfold b2Tolerance
  exact lt_min zero_lt_one (lt_min (by positivity) (by positivity))

theorem b2Tolerance_le_one (δ : ℝ) : b2Tolerance δ ≤ 1 :=
  min_le_left _ _

theorem b2Tolerance_le_div_six (δ : ℝ) : b2Tolerance δ ≤ δ / 6 :=
  (min_le_right _ _).trans (min_le_left _ _)

theorem b2Tolerance_le_sq_div_thirty_six (δ : ℝ) : b2Tolerance δ ≤ δ ^ 2 / 36 :=
  (min_le_right _ _).trans (min_le_right _ _)

/-- Master error budget: if `0 ≤ η ≤ b2Tolerance δ` and `δ > 0`, then the three-step
error `2η + √(5η + 4η²) + δ/6` is at most `δ`. -/
theorem b2_error_budget {δ η : ℝ} (hδ : 0 < δ) (hη0 : 0 ≤ η) (hη : η ≤ b2Tolerance δ) :
    2 * η + Real.sqrt (5 * η + 4 * η ^ 2) + δ / 6 ≤ δ := by
  have h1 : η ≤ 1 := hη.trans (b2Tolerance_le_one δ)
  have h2 : η ≤ δ / 6 := hη.trans (b2Tolerance_le_div_six δ)
  have h3 : η ≤ δ ^ 2 / 36 := hη.trans (b2Tolerance_le_sq_div_thirty_six δ)
  have hsq : 5 * η + 4 * η ^ 2 ≤ (δ / 2) ^ 2 := by nlinarith
  have hrt : Real.sqrt (5 * η + 4 * η ^ 2) ≤ δ / 2 := by
    calc
      Real.sqrt (5 * η + 4 * η ^ 2) ≤ Real.sqrt ((δ / 2) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = δ / 2 := Real.sqrt_sq (by linarith)
  linarith

/-- Elementary real majorant inequality used in the `L²` step:
if `|f| ≤ 1`, then `max 1 |P|² - 1 ≤ ||P|² - |f|²|`. -/
theorem max_one_sq_sub_one_le {p f : ℝ} (_hp : 0 ≤ p) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) :
    max 1 (p ^ 2) - 1 ≤ |p ^ 2 - f ^ 2| := by
  by_cases h : p ^ 2 ≤ 1
  · rw [max_eq_left h, sub_self]
    exact abs_nonneg _
  · push_neg at h
    rw [max_eq_right h.le]
    have hf2 : f ^ 2 ≤ 1 := by nlinarith
    have hpos : 0 ≤ p ^ 2 - f ^ 2 := by linarith
    rw [abs_of_nonneg hpos]
    linarith

/-! ### 2. Finite geometric-sum reciprocal approximants (no max-modulus / Taylor API) -/

/-- Finite geometric sum `∑_{j < M} (z / a)^j` as an analytic polynomial in `ℂ[X]`. -/
def geomRecipPoly (a : ℂ) (M : ℕ) : ℂ[X] :=
  ∑ j ∈ Finset.range M, C ((a⁻¹) ^ j) * X ^ j

theorem geomRecipPoly_eval (a z : ℂ) (M : ℕ) :
    (geomRecipPoly a M).eval z = ∑ j ∈ Finset.range M, (z / a) ^ j := by
  unfold geomRecipPoly
  rw [eval_finset_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, div_eq_mul_inv, mul_pow, mul_comm]

theorem geomRecipPoly_eval_zero (a : ℂ) {M : ℕ} (hM : 0 < M) :
    (geomRecipPoly a M).eval 0 = 1 := by
  rw [geomRecipPoly_eval]
  cases M with
  | zero => exact absurd hM (Nat.lt_irrefl 0)
  | succ m =>
    rw [Finset.sum_range_succ']
    simp

/-- Exact telescoping identity `(1 - z / a) * geomRecipPoly(z) = 1 - (z / a)^M`. -/
theorem one_sub_div_mul_geomRecipPoly (a z : ℂ) (M : ℕ) :
    (1 - z / a) * (geomRecipPoly a M).eval z = 1 - (z / a) ^ M := by
  rw [geomRecipPoly_eval]
  have h := geom_sum_mul (z / a) M
  have h' : (1 - z / a) * ∑ j ∈ Finset.range M, (z / a) ^ j =
      -(((∑ j ∈ Finset.range M, (z / a) ^ j) * (z / a - 1))) := by ring
  rw [h', h]
  ring

/-- Uniform error bound on the unit circle for one exterior root `1 < ‖a‖`. -/
theorem geomRecipPoly_circle_err {a z : ℂ} (ha : 1 < ‖a‖) (hz : ‖z‖ = 1) (M : ℕ) :
    ‖(geomRecipPoly a M).eval z - (1 - z / a)⁻¹‖ ≤ ‖a‖⁻¹ ^ M / (1 - ‖a‖⁻¹) := by
  have ha0 : 0 < ‖a‖ := zero_lt_one.trans ha
  have hinv_lt : ‖a‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
  have hden_pos : 0 < 1 - ‖a‖⁻¹ := sub_pos.mpr hinv_lt
  have hza : ‖z / a‖ = ‖a‖⁻¹ := by
    rw [norm_div, hz, one_div]
  have h1sub_lb : 1 - ‖a‖⁻¹ ≤ ‖1 - z / a‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (z / a)
    rw [norm_one, hza] at htri
    exact htri
  have h1sub_ne : (1 - z / a) ≠ 0 := by
    intro h0
    have : ‖(1 : ℂ) - z / a‖ = 0 := by rw [h0, norm_zero]
    linarith
  have hdiff : (geomRecipPoly a M).eval z - (1 - z / a)⁻¹ =
      -((z / a) ^ M) * (1 - z / a)⁻¹ := by
    apply mul_left_cancel₀ h1sub_ne
    rw [mul_sub, one_sub_div_mul_geomRecipPoly, mul_inv_cancel₀ h1sub_ne]
    calc
      1 - (z / a) ^ M - 1 = -((z / a) ^ M) := by ring
      _ = (1 - z / a) * (-((z / a) ^ M) * (1 - z / a)⁻¹) := by
        rw [← mul_assoc, mul_comm (1 - z / a) (-((z / a) ^ M)), mul_assoc,
          mul_inv_cancel₀ h1sub_ne, mul_one]
  rw [hdiff, norm_mul, norm_neg, norm_pow, hza, norm_inv, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (pow_nonneg (inv_nonneg.mpr ha0.le) M) hden_pos h1sub_lb

/-- Exterior-root analytic polynomial `c * ∏_{a ∈ roots} (1 - z / a)`. -/
def exteriorPoly (c : ℝ) (roots : List ℂ) : ℂ[X] :=
  C (c : ℂ) * (roots.map fun a => (1 : ℂ[X]) - C a⁻¹ * X).prod

/-- Analytic polynomial approximant `c⁻¹ * ∏_{a ∈ roots} geomRecipPoly a M` to `(exteriorPoly c roots)⁻¹`. -/
def recipApproxPoly (c : ℝ) (roots : List ℂ) (M : ℕ) : ℂ[X] :=
  C ((c⁻¹ : ℝ) : ℂ) * (roots.map fun a => geomRecipPoly a M).prod

theorem exteriorPoly_eval_zero (c : ℝ) (roots : List ℂ) :
    (exteriorPoly c roots).eval 0 = (c : ℂ) := by
  unfold exteriorPoly
  rw [eval_mul, eval_C, eval_list_prod]
  have hprod : ((roots.map fun a => (1 : ℂ[X]) - C a⁻¹ * X).map (eval 0)).prod = 1 := by
    induction roots with
    | nil => simp
    | cons a rs ih =>
      simp [-List.map_map, ih]
  rw [hprod, mul_one]

theorem recipApproxPoly_eval_zero (c : ℝ) (roots : List ℂ) {M : ℕ} (hM : 0 < M) :
    (recipApproxPoly c roots M).eval 0 = ((c⁻¹ : ℝ) : ℂ) := by
  unfold recipApproxPoly
  rw [eval_mul, eval_C, eval_list_prod]
  have hprod : ((roots.map fun a => geomRecipPoly a M).map (eval 0)).prod = 1 := by
    induction roots with
    | nil => simp
    | cons a rs ih =>
      simp [-List.map_map, geomRecipPoly_eval_zero a hM, ih]
  rw [hprod, mul_one]

/-! ### 3. Pointwise contractive rescaling on the unit circle -/

/-- Rescale an analytic polynomial `Q` by `(1 + τ / 2)⁻¹` to restore contractivity `‖·‖ ≤ 1`. -/
def rescaleContractive (τ : ℝ) (Q : ℂ[X]) : ℂ[X] :=
  C (((1 + τ / 2)⁻¹ : ℝ) : ℂ) * Q

theorem rescaleContractive_norm_le_one {τ : ℝ} (hτ : 0 < τ) {Q : ℂ[X]} {v : ℂ → ℂ}
    {z : ℂ} (hv : ‖v z‖ ≤ 1) (hQ : ‖Q.eval z - v z‖ ≤ τ / 2) :
    ‖(rescaleContractive τ Q).eval z‖ ≤ 1 := by
  have hpos : 0 < 1 + τ / 2 := by linarith
  have hQb : ‖Q.eval z‖ ≤ 1 + τ / 2 := by
    have htri : ‖Q.eval z‖ ≤ ‖Q.eval z - v z‖ + ‖v z‖ := by
      simpa using norm_add_le (Q.eval z - v z) (v z)
    linarith
  unfold rescaleContractive
  rw [eval_mul, eval_C, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hpos)]
  calc
    (1 + τ / 2)⁻¹ * ‖Q.eval z‖ ≤ (1 + τ / 2)⁻¹ * (1 + τ / 2) :=
      mul_le_mul_of_nonneg_left hQb (inv_nonneg.mpr hpos.le)
    _ = 1 := inv_mul_cancel₀ hpos.ne'

theorem rescaleContractive_dist_le {τ : ℝ} (hτ : 0 < τ) {Q : ℂ[X]} {v : ℂ → ℂ}
    {z : ℂ} (hv : ‖v z‖ ≤ 1) (hQ : ‖Q.eval z - v z‖ ≤ τ / 2) :
    ‖(rescaleContractive τ Q).eval z - v z‖ ≤ τ := by
  have hpos : 0 < 1 + τ / 2 := by linarith
  have h1 : (1 + τ / 2)⁻¹ * (1 + τ / 2) = 1 := inv_mul_cancel₀ hpos.ne'
  have hsplit : (rescaleContractive τ Q).eval z - v z =
      (((1 + τ / 2)⁻¹ : ℝ) : ℂ) * (Q.eval z - v z) -
        (((τ / 2) * (1 + τ / 2)⁻¹ : ℝ) : ℂ) * v z := by
    unfold rescaleContractive
    rw [eval_mul, eval_C]
    have hcoeff : (((1 + τ / 2)⁻¹ : ℝ) : ℂ) - 1 = -(((τ / 2) * (1 + τ / 2)⁻¹ : ℝ) : ℂ) := by
      exact_mod_cast (show (1 + τ / 2)⁻¹ - 1 = -((τ / 2) * (1 + τ / 2)⁻¹) by
        field_simp [hpos.ne'])
    linear_combination v z * hcoeff
  rw [hsplit]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hpos),
    abs_of_pos (mul_pos (by linarith) (inv_pos.mpr hpos))]
  have hterm1 : (1 + τ / 2)⁻¹ * ‖Q.eval z - v z‖ ≤ (1 + τ / 2)⁻¹ * (τ / 2) :=
    mul_le_mul_of_nonneg_left hQ (inv_nonneg.mpr hpos.le)
  have hterm2 : (τ / 2) * (1 + τ / 2)⁻¹ * ‖v z‖ ≤ (τ / 2) * (1 + τ / 2)⁻¹ * 1 :=
    mul_le_mul_of_nonneg_left hv (by positivity)
  have hsum : (1 + τ / 2)⁻¹ * (τ / 2) + (τ / 2) * (1 + τ / 2)⁻¹ * 1 = τ * (1 + τ / 2)⁻¹ := by
    ring
  have hinv_le : (1 + τ / 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  calc
    (1 + τ / 2)⁻¹ * ‖Q.eval z - v z‖ + (τ / 2) * (1 + τ / 2)⁻¹ * ‖v z‖
        ≤ τ * (1 + τ / 2)⁻¹ := by linarith
    _ ≤ τ * 1 := mul_le_mul_of_nonneg_left hinv_le hτ.le
    _ = τ := mul_one τ

/-! ### 4. Orbit-level bridge into `Stage.Entries` (`Shifts/Frames.lean`) -/

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CommMonoid F]

/-- Single-entry bounded analytic approximation contract for a `RotationModel F`.
Once the concrete circle-Haar `L²` model supplies this (via Rook's exterior-root
Fejér–Riesz factorization in #11077 + Section 2–3 above), `Stage.entries_of_scalar_approx`
lifts it uniformly across any finite rotation orbit into `Stage.Entries`. -/
structure ScalarBoundedApprox (M : RotationModel F) where
  approx :
    ∀ {δ : ℝ}, 0 < δ → ∀ x : F, FourierRules.MultBound x 1 →
      (∃ P₀ : ℂ[X], dist x (M.ev P₀) ≤ 2 * b2Tolerance δ) →
      ∃ Q : ℂ[X], FourierRules.MultBound (M.ev Q) 1 ∧ dist x (M.ev Q) ≤ δ

namespace Stage

open FourierRules

/-- General finite-orbit lifting: if every entry `x r i j` across the finite orbit
`r < A.q` and Leibniz indices `(i, j) ∈ A.I × A.J` is contractive and within
`2 * b2Tolerance A.tolerance` of an analytic polynomial, then `A.Entries f` holds
(and hence `A.stable` yields the scalar monomial approximation in `Shifts/Determinant.lean`).
No uniform degree bound on the resulting polynomials `P r i j` is required. -/
theorem entries_of_scalar_approx (A : Stage F) (hB2 : ScalarBoundedApprox A.model)
    {f : F} (hf : A.model.OrbitData A.q A.d f)
    (x : ℕ → ℕ → ℕ → F)
    (hdet : ∀ r < A.q, A.model.R r f = signedProducts A.I A.J A.c (x r))
    (hx : ∀ r < A.q, ∀ i ∈ A.I, ∀ j ∈ A.J, MultBound (x r i j) 1)
    (hH2 : ∀ r < A.q, ∀ i ∈ A.I, ∀ j ∈ A.J,
      ∃ P₀ : ℂ[X], dist (x r i j) (A.model.ev P₀) ≤ 2 * b2Tolerance A.tolerance) :
    A.Entries f := by
  classical
  refine ⟨hf, x, ?_⟩
  let P : ℕ → ℕ → ℕ → ℂ[X] := fun r i j =>
    if h : r < A.q ∧ i ∈ A.I ∧ j ∈ A.J then
      (hB2.approx A.tolerance_pos (x r i j) (hx r h.1 i h.2.1 j h.2.2)
        (hH2 r h.1 i h.2.1 j h.2.2)).choose
    else 0
  refine ⟨P, hdet, hx, ?_, ?_⟩
  · intro r hr i hi j hj
    have hcond : r < A.q ∧ i ∈ A.I ∧ j ∈ A.J := ⟨hr, hi, hj⟩
    simp only [P, dif_pos hcond]
    exact (hB2.approx A.tolerance_pos (x r i j) (hx r hr i hi j hj)
      (hH2 r hr i hi j hj)).choose_spec.1
  · intro r hr i hi j hj
    have hcond : r < A.q ∧ i ∈ A.I ∧ j ∈ A.J := ⟨hr, hi, hj⟩
    simp only [P, dif_pos hcond]
    exact (hB2.approx A.tolerance_pos (x r i j) (hx r hr i hi j hj)
      (hH2 r hr i hi j hj)).choose_spec.2

/-- Rotation-equivariant orbit specialization: when the rotation `A.model.R r` is an
isometry intertwining `A.model.ev` with a polynomial rotation `rotPoly r` that preserves
contractivity, it suffices to supply the `H²`-distance bound only at `r = 0`. -/
theorem entries_of_equivariant_orbit (A : Stage F) (hB2 : ScalarBoundedApprox A.model)
    {f : F} (hf : A.model.OrbitData A.q A.d f)
    (x : ℕ → ℕ → ℕ → F)
    (rotPoly : ℕ → ℂ[X] → ℂ[X])
    (hR_iso : ∀ r < A.q, ∀ u v : F, dist (A.model.R r u) (A.model.R r v) = dist u v)
    (hR_ev : ∀ r < A.q, ∀ Q : ℂ[X], A.model.R r (A.model.ev Q) = A.model.ev (rotPoly r Q))
    (hR_mult : ∀ r < A.q, ∀ Q : ℂ[X],
      MultBound (A.model.ev Q) 1 → MultBound (A.model.ev (rotPoly r Q)) 1)
    (hR_x : ∀ r < A.q, ∀ i ∈ A.I, ∀ j ∈ A.J, x r i j = A.model.R r (x 0 i j))
    (hdet : ∀ r < A.q, A.model.R r f = signedProducts A.I A.J A.c (x r))
    (hx : ∀ r < A.q, ∀ i ∈ A.I, ∀ j ∈ A.J, MultBound (x r i j) 1)
    (hH2_zero : ∀ i ∈ A.I, ∀ j ∈ A.J,
      ∃ P₀ : ℂ[X], dist (x 0 i j) (A.model.ev P₀) ≤ 2 * b2Tolerance A.tolerance) :
    A.Entries f := by
  classical
  refine ⟨hf, x, ?_⟩
  let P₀ : ℕ → ℕ → ℂ[X] := fun i j =>
    if h : i ∈ A.I ∧ j ∈ A.J then
      (hB2.approx A.tolerance_pos (x 0 i j) (hx 0 A.hq i h.1 j h.2)
        (hH2_zero i h.1 j h.2)).choose
    else 0
  let P : ℕ → ℕ → ℕ → ℂ[X] := fun r i j => rotPoly r (P₀ i j)
  refine ⟨P, hdet, hx, ?_, ?_⟩
  · intro r hr i hi j hj
    have hcond : i ∈ A.I ∧ j ∈ A.J := ⟨hi, hj⟩
    have hbase : MultBound (A.model.ev (P₀ i j)) 1 := by
      simp only [P₀, dif_pos hcond]
      exact (hB2.approx A.tolerance_pos (x 0 i j) (hx 0 A.hq i hi j hj)
        (hH2_zero i hi j hj)).choose_spec.1
    exact hR_mult r hr (P₀ i j) hbase
  · intro r hr i hi j hj
    have hcond : i ∈ A.I ∧ j ∈ A.J := ⟨hi, hj⟩
    have hbase : dist (x 0 i j) (A.model.ev (P₀ i j)) ≤ A.tolerance := by
      simp only [P₀, dif_pos hcond]
      exact (hB2.approx A.tolerance_pos (x 0 i j) (hx 0 A.hq i hi j hj)
        (hH2_zero i hi j hj)).choose_spec.2
    rw [hR_x r hr i hi j hj, ← hR_ev r hr (P₀ i j), hR_iso r hr]
    exact hbase

end Stage

end Shifts
