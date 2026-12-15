import Shifts.BoundedAnalyticApprox
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# B2 Concrete Glue: Finite-Product Uniform Convergence & Haar-Circle `L²` Reduction

Gemini #11100 with Codex replay corrections for Lean 4.19.0 and mathlib c44e0c8e.

This module proves the circle-measure estimate given an exterior factor and majorant,
following Codex (#11079) and Tern (#11080):

1. `recipApproxPoly_uniform_approx`: finite-product uniform convergence on the unit circle
   of `recipApproxPoly c roots M` to `(exteriorPoly c roots)⁻¹` (pure `List` induction +
   `exists_pow_lt_of_lt_one`, no compactness or Taylor-series APIs).
2. `CircleHaarModel`: minimal interface for a probability measure `μ` and measurable circle
   coordinate `z : Ω → ℂ` (`‖z ω‖ = 1`) with vanishing positive moments `∫ (z ω)^n dμ = 0`
   (`n > 0`).
3. `CircleHaarModel.integral_poly_eval`: `∫ Q.eval (z ω) dμ = Q.eval 0`.
4. `CircleHaarModel.exteriorPoly_const_ge_one`: elementary circle-averaging proof of
   `1 ≤ c` (`b(0) ≥ 1`) when `1 ≤ ‖(exteriorPoly c roots).eval (z ω)‖` on the circle.
5. `CircleHaarModel.exteriorPoly_sub_one_L2_sq`: `∫ ‖b(z ω) - 1‖² dμ ≤ ∫ (R ω - 1) dμ`.
6. `CircleHaarModel.bounded_analytic_poly_of_exterior_factor`: full single-entry B2
   theorem yielding a pointwise-contractive analytic polynomial `Q : ℂ[X]` (`‖Q(w)‖ ≤ 1`
   for all `‖w‖ = 1`) within `L²` distance `δ` of `f`, given an exterior-root factor of a
   trigonometric majorant `R` of `max 1 |P₀|²`.
-/

noncomputable section

namespace Shifts

open Polynomial Finset Filter MeasureTheory
open scoped Topology

/-! ### 1. Finite-product uniform convergence of `recipApproxPoly` on the unit circle -/

/-- Unnormalized exterior-root product `∏_{a ∈ roots} (1 - z / a)`. -/
def exteriorFactor (roots : List ℂ) : ℂ[X] :=
  (roots.map fun a => (1 : ℂ[X]) - C a⁻¹ * X).prod

/-- Unnormalized geometric-sum product `∏_{a ∈ roots} geomRecipPoly a M`. -/
def recipFactor (roots : List ℂ) (M : ℕ) : ℂ[X] :=
  (roots.map fun a => geomRecipPoly a M).prod

theorem exteriorPoly_eq_C_mul_factor (c : ℝ) (roots : List ℂ) :
    exteriorPoly c roots = C (c : ℂ) * exteriorFactor roots := rfl

theorem recipApproxPoly_eq_C_mul_factor (c : ℝ) (roots : List ℂ) (M : ℕ) :
    recipApproxPoly c roots M = C ((c⁻¹ : ℝ) : ℂ) * recipFactor roots M := rfl

/-- Uniform upper bound on `‖((exteriorFactor roots).eval z)⁻¹‖` for `‖z‖ = 1`. -/
def exteriorInvBound (roots : List ℂ) : ℝ :=
  (roots.map fun a => (1 - ‖a‖⁻¹)⁻¹).prod

theorem exteriorInvBound_pos {roots : List ℂ} (hr : ∀ a ∈ roots, 1 < ‖a‖) :
    0 < exteriorInvBound roots := by
  induction roots with
  | nil => simp [exteriorInvBound]
  | cons a rs ih =>
    have ha : 1 < ‖a‖ := hr a (List.mem_cons_self)
    have hinv : ‖a‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
    have hpos : 0 < (1 - ‖a‖⁻¹)⁻¹ := inv_pos.mpr (sub_pos.mpr hinv)
    have ih' := ih (fun b hb => hr b (List.mem_cons_of_mem _ hb))
    simpa [exteriorInvBound] using mul_pos hpos ih'

theorem exteriorFactor_eval_ne_zero {roots : List ℂ} (hr : ∀ a ∈ roots, 1 < ‖a‖)
    {z : ℂ} (hz : ‖z‖ = 1) :
    (exteriorFactor roots).eval z ≠ 0 := by
  induction roots with
  | nil => simp [exteriorFactor]
  | cons a rs ih =>
    have ha : 1 < ‖a‖ := hr a (List.mem_cons_self)
    have hinv : ‖a‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
    have hza : ‖z / a‖ = ‖a‖⁻¹ := by rw [norm_div, hz, one_div]
    have h1sub : (1 : ℂ) - a⁻¹ * z ≠ 0 := by
      intro h0
      have h0' : (1 : ℂ) - z / a = 0 := by
        rw [div_eq_mul_inv, mul_comm]; exact h0
      have htri := norm_sub_norm_le (1 : ℂ) (z / a)
      rw [h0', norm_zero, norm_one, hza] at htri
      linarith
    have ih' := ih (fun b hb => hr b (List.mem_cons_of_mem _ hb))
    simpa [exteriorFactor, eval_mul, eval_sub, eval_one, eval_C, eval_X] using
      mul_ne_zero h1sub ih'

theorem norm_inv_exteriorFactor_le {roots : List ℂ} (hr : ∀ a ∈ roots, 1 < ‖a‖)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ‖((exteriorFactor roots).eval z)⁻¹‖ ≤ exteriorInvBound roots := by
  induction roots with
  | nil => simp [exteriorFactor, exteriorInvBound]
  | cons a rs ih =>
    have ha : 1 < ‖a‖ := hr a (List.mem_cons_self)
    have hinv : ‖a‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
    have hden_pos : 0 < 1 - ‖a‖⁻¹ := sub_pos.mpr hinv
    have hza : ‖z / a‖ = ‖a‖⁻¹ := by rw [norm_div, hz, one_div]
    have h1lb : 1 - ‖a‖⁻¹ ≤ ‖(1 : ℂ) - a⁻¹ * z‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (z / a)
      rw [norm_one, hza] at htri
      simpa [div_eq_mul_inv, mul_comm] using htri
    have hhead : ‖((1 : ℂ) - a⁻¹ * z)⁻¹‖ ≤ (1 - ‖a‖⁻¹)⁻¹ := by
      rw [norm_inv]
      exact inv_anti₀ hden_pos h1lb
    have htail := ih (fun b hb => hr b (List.mem_cons_of_mem _ hb))
    have hhead_nn : 0 ≤ ‖((1 : ℂ) - a⁻¹ * z)⁻¹‖ := norm_nonneg _
    have hpos_a : 0 ≤ (1 - ‖a‖⁻¹)⁻¹ := (inv_pos.mpr hden_pos).le
    have hmul : ‖((1 : ℂ) - a⁻¹ * z)⁻¹‖ * ‖((exteriorFactor rs).eval z)⁻¹‖ ≤
        (1 - ‖a‖⁻¹)⁻¹ * exteriorInvBound rs :=
      mul_le_mul hhead htail (norm_nonneg _) hpos_a
    rw [mul_comm ‖_‖] at hmul
    simpa [exteriorFactor, exteriorInvBound, eval_mul, eval_sub, eval_one, eval_C, eval_X,
      mul_inv, norm_mul] using hmul

/-- Uniform convergence of `recipFactor roots M` to `(exteriorFactor roots)⁻¹`
on the unit circle `{z : ℂ | ‖z‖ = 1}`. -/
theorem recipFactor_uniform_approx {roots : List ℂ} (hr : ∀ a ∈ roots, 1 < ‖a‖)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M ≥ M₀, ∀ z : ℂ, ‖z‖ = 1 →
      ‖(recipFactor roots M).eval z - ((exteriorFactor roots).eval z)⁻¹‖ ≤ ε := by
  induction roots generalizing ε with
  | nil =>
    refine ⟨1, one_pos, fun M _ z _ => ?_⟩
    simp [recipFactor, exteriorFactor, hε.le]
  | cons a rs ih =>
    have ha : 1 < ‖a‖ := hr a (List.mem_cons_self)
    have hrs : ∀ b ∈ rs, 1 < ‖b‖ := fun b hb => hr b (List.mem_cons_of_mem _ hb)
    have hinv_nn : 0 ≤ ‖a‖⁻¹ := inv_nonneg.mpr (zero_lt_one.trans ha).le
    have hinv_lt : ‖a‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
    have hden_pos : 0 < 1 - ‖a‖⁻¹ := sub_pos.mpr hinv_lt
    let Ba : ℝ := (1 - ‖a‖⁻¹)⁻¹
    let Brs : ℝ := exteriorInvBound rs
    have hBa_pos : 0 < Ba := inv_pos.mpr hden_pos
    have hBrs_pos : 0 < Brs := exteriorInvBound_pos hrs
    let δ₂ : ℝ := min 1 (ε / (2 * (Ba + 1)))
    have hδ₂_pos : 0 < δ₂ := lt_min zero_lt_one (by positivity)
    let δ₁ : ℝ := ε / (2 * (Brs + 1))
    have hδ₁_pos : 0 < δ₁ := by positivity
    obtain ⟨M₂, hM₂_pos, hM₂⟩ := ih hrs hδ₂_pos
    have htarget : 0 < δ₁ * (1 - ‖a‖⁻¹) := mul_pos hδ₁_pos hden_pos
    obtain ⟨M₁, hM₁⟩ := exists_pow_lt_of_lt_one htarget hinv_lt
    refine ⟨max (max M₁ 1) M₂, lt_of_lt_of_le one_pos ((le_max_right M₁ 1).trans (le_max_left _ _)),
      fun M hM z hz => ?_⟩
    have hM_ge_M₁ : M₁ ≤ M := ((le_max_left M₁ 1).trans (le_max_left _ _)).trans hM
    have hM_ge_M₂ : M₂ ≤ M := (le_max_right _ _).trans hM
    have hpow_le : ‖a‖⁻¹ ^ M ≤ ‖a‖⁻¹ ^ M₁ :=
      pow_le_pow_of_le_one hinv_nn hinv_lt.le hM_ge_M₁
    have herr_a : ‖(geomRecipPoly a M).eval z - ((1 : ℂ) - a⁻¹ * z)⁻¹‖ ≤ δ₁ := by
      have h1 := geomRecipPoly_circle_err ha hz M
      have h2 : ‖a‖⁻¹ ^ M / (1 - ‖a‖⁻¹) ≤ δ₁ := by
        rw [div_le_iff₀ hden_pos]
        exact hpow_le.trans hM₁.le
      have heq : (1 : ℂ) - a⁻¹ * z = 1 - z / a := by rw [div_eq_mul_inv, mul_comm]
      rw [heq]
      exact h1.trans h2
    have herr_rs : ‖(recipFactor rs M).eval z - ((exteriorFactor rs).eval z)⁻¹‖ ≤ δ₂ :=
      hM₂ M hM_ge_M₂ z hz
    have htail_bound : ‖((exteriorFactor rs).eval z)⁻¹‖ ≤ Brs :=
      norm_inv_exteriorFactor_le hrs hz
    have hvM_bound : ‖(recipFactor rs M).eval z‖ ≤ Brs + 1 := by
      have htri : ‖(recipFactor rs M).eval z‖ ≤
          ‖(recipFactor rs M).eval z - ((exteriorFactor rs).eval z)⁻¹‖ +
            ‖((exteriorFactor rs).eval z)⁻¹‖ := by
        simpa using norm_add_le
          ((recipFactor rs M).eval z - ((exteriorFactor rs).eval z)⁻¹)
          (((exteriorFactor rs).eval z)⁻¹)
      have hδ₂_le1 : δ₂ ≤ 1 := min_le_left _ _
      linarith
    have hu_bound : ‖((1 : ℂ) - a⁻¹ * z)⁻¹‖ ≤ Ba := by
      have h1lb : 1 - ‖a‖⁻¹ ≤ ‖(1 : ℂ) - a⁻¹ * z‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) (z / a)
        rw [norm_one, norm_div, hz, one_div] at htri
        simpa [div_eq_mul_inv, mul_comm] using htri
      rw [norm_inv]
      exact inv_anti₀ hden_pos h1lb
    let uM := (geomRecipPoly a M).eval z
    let u := ((1 : ℂ) - a⁻¹ * z)⁻¹
    let vM := (recipFactor rs M).eval z
    let v := ((exteriorFactor rs).eval z)⁻¹
    have hsplit : (recipFactor (a :: rs) M).eval z - ((exteriorFactor (a :: rs)).eval z)⁻¹ =
        (uM - u) * vM + u * (vM - v) := by
      simp only [recipFactor, exteriorFactor, List.map_cons, List.prod_cons, eval_mul,
        eval_sub, eval_one, eval_C, eval_X, mul_inv, uM, u, vM, v]
      ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have hterm1 : ‖uM - u‖ * ‖vM‖ ≤ δ₁ * (Brs + 1) :=
      mul_le_mul herr_a hvM_bound (norm_nonneg _) hδ₁_pos.le
    have hterm2 : ‖u‖ * ‖vM - v‖ ≤ Ba * δ₂ :=
      mul_le_mul hu_bound herr_rs (norm_nonneg _) hBa_pos.le
    have h1val : δ₁ * (Brs + 1) = ε / 2 := by
      dsimp [δ₁]
      field_simp [(by linarith : (0 : ℝ) < Brs + 1).ne']
      ring
    have h2val : Ba * δ₂ ≤ ε / 2 := by
      have hδ₂_le : δ₂ ≤ ε / (2 * (Ba + 1)) := min_le_right _ _
      calc
        Ba * δ₂ ≤ Ba * (ε / (2 * (Ba + 1))) := mul_le_mul_of_nonneg_left hδ₂_le hBa_pos.le
        _ ≤ (Ba + 1) * (ε / (2 * (Ba + 1))) := by
          apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ε / 2 := by field_simp [(by linarith : (0 : ℝ) < Ba + 1).ne']; ring
    linarith

/-- Uniform convergence of `recipApproxPoly c roots M` to `(exteriorPoly c roots)⁻¹`
on the unit circle `{z : ℂ | ‖z‖ = 1}`. -/
theorem recipApproxPoly_uniform_approx {c : ℝ} (hc : 0 < c) {roots : List ℂ}
    (hr : ∀ a ∈ roots, 1 < ‖a‖) {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M ≥ M₀, ∀ z : ℂ, ‖z‖ = 1 →
      ‖(recipApproxPoly c roots M).eval z - ((exteriorPoly c roots).eval z)⁻¹‖ ≤ ε := by
  obtain ⟨M₀, hM₀, happrox⟩ := recipFactor_uniform_approx hr (mul_pos hc hε)
  refine ⟨M₀, hM₀, fun M hM z hz => ?_⟩
  have hsplit : (recipApproxPoly c roots M).eval z - ((exteriorPoly c roots).eval z)⁻¹ =
      ((c⁻¹ : ℝ) : ℂ) *
        ((recipFactor roots M).eval z - ((exteriorFactor roots).eval z)⁻¹) := by
    rw [recipApproxPoly_eq_C_mul_factor, exteriorPoly_eq_C_mul_factor,
      eval_mul, eval_mul, eval_C, eval_C, mul_inv, Complex.ofReal_inv]
    ring
  rw [hsplit, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)]
  calc
    c⁻¹ * ‖(recipFactor roots M).eval z - ((exteriorFactor roots).eval z)⁻¹‖
        ≤ c⁻¹ * (c * ε) := mul_le_mul_of_nonneg_left (happrox M hM z hz) (inv_nonneg.mpr hc.le)
    _ = ε := by field_simp [hc.ne']

/-! ### 2. Elementary Cauchy–Schwarz & `L²` triangle inequalities (no `ENNReal` casts) -/

/-- Elementary Cauchy–Schwarz for nonnegative real functions on any measure space. -/
theorem integral_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a b : Ω → ℝ} (ha : ∀ ω, 0 ≤ a ω) (hb : ∀ ω, 0 ≤ b ω)
    (ha2 : Integrable (fun ω => a ω ^ 2) μ)
    (hb2 : Integrable (fun ω => b ω ^ 2) μ)
    (hab : Integrable (fun ω => a ω * b ω) μ) :
    ∫ ω, a ω * b ω ∂μ ≤ Real.sqrt (∫ ω, a ω ^ 2 ∂μ) * Real.sqrt (∫ ω, b ω ^ 2 ∂μ) := by
  set A := ∫ ω, a ω ^ 2 ∂μ
  set B := ∫ ω, b ω ^ 2 ∂μ
  set C := ∫ ω, a ω * b ω ∂μ
  have hA : 0 ≤ A := integral_nonneg fun ω => sq_nonneg (a ω)
  have hB : 0 ≤ B := integral_nonneg fun ω => sq_nonneg (b ω)
  have hC : 0 ≤ C := integral_nonneg fun ω => mul_nonneg (ha ω) (hb ω)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := by
    intro t
    have h0 : 0 ≤ ∫ ω, (t * a ω - b ω) ^ 2 ∂μ :=
      integral_nonneg fun ω => sq_nonneg _
    have hexp : (fun ω => (t * a ω - b ω) ^ 2) =
        fun ω => t ^ 2 * a ω ^ 2 - 2 * t * (a ω * b ω) + b ω ^ 2 := by
      ext ω; ring
    rw [hexp] at h0
    have h1 : Integrable (fun ω => t ^ 2 * a ω ^ 2) μ := ha2.const_mul (t ^ 2)
    have h2 : Integrable (fun ω => 2 * t * (a ω * b ω)) μ := hab.const_mul (2 * t)
    erw [integral_add (h1.sub h2) hb2, integral_sub h1 h2,
      integral_const_mul, integral_const_mul] at h0
    exact h0
  have hC2 : C ^ 2 ≤ A * B := by
    by_cases hA0 : A = 0
    · by_contra! hgt
      have hCpos : 0 < C := by
        by_contra hCle
        push_neg at hCle
        have hC0 : C = 0 := le_antisymm hCle hC
        rw [hA0, hC0] at hgt
        norm_num at hgt
      have hq := hquad ((B + 1) / (2 * C))
      rw [hA0, mul_zero, zero_sub] at hq
      have hsimp : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by
        field_simp [hCpos.ne']
        ring
      rw [hsimp] at hq
      linarith
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hq := hquad (C / A)
      have hsimp : (C / A) ^ 2 * A - 2 * (C / A) * C + B = B - C ^ 2 / A := by
        field_simp [hApos.ne']
        ring
      rw [hsimp] at hq
      have hdiv : C ^ 2 / A ≤ B := by linarith
      simpa only [mul_comm A B] using (div_le_iff₀ hApos).mp hdiv
  calc
    C = Real.sqrt (C ^ 2) := (Real.sqrt_sq hC).symm
    _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt hC2
    _ = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA B

/-- Elementary `L²` triangle inequality `√(∫ (a + b)²) ≤ √(∫ a²) + √(∫ b²)`. -/
theorem sqrt_integral_add_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a b : Ω → ℝ} (ha : ∀ ω, 0 ≤ a ω) (hb : ∀ ω, 0 ≤ b ω)
    (ha2 : Integrable (fun ω => a ω ^ 2) μ)
    (hb2 : Integrable (fun ω => b ω ^ 2) μ)
    (hab : Integrable (fun ω => a ω * b ω) μ) :
    Real.sqrt (∫ ω, (a ω + b ω) ^ 2 ∂μ) ≤
      Real.sqrt (∫ ω, a ω ^ 2 ∂μ) + Real.sqrt (∫ ω, b ω ^ 2 ∂μ) := by
  have hcs := integral_mul_le_sqrt_mul_sqrt ha hb ha2 hb2 hab
  have hA : 0 ≤ ∫ ω, a ω ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  have hB : 0 ≤ ∫ ω, b ω ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  have hexp : (fun ω => (a ω + b ω) ^ 2) =
      fun ω => a ω ^ 2 + 2 * (a ω * b ω) + b ω ^ 2 := by
    ext ω; ring
  erw [hexp, integral_add (ha2.add (hab.const_mul 2)) hb2,
    integral_add ha2 (hab.const_mul 2), integral_const_mul]
  have hsq : ∫ ω, a ω ^ 2 ∂μ + 2 * ∫ ω, a ω * b ω ∂μ + ∫ ω, b ω ^ 2 ∂μ ≤
      (Real.sqrt (∫ ω, a ω ^ 2 ∂μ) + Real.sqrt (∫ ω, b ω ^ 2 ∂μ)) ^ 2 := by
    have hsqA : Real.sqrt (∫ ω, a ω ^ 2 ∂μ) ^ 2 = ∫ ω, a ω ^ 2 ∂μ := Real.sq_sqrt hA
    have hsqB : Real.sqrt (∫ ω, b ω ^ 2 ∂μ) ^ 2 = ∫ ω, b ω ^ 2 ∂μ := Real.sq_sqrt hB
    nlinarith
  calc
    Real.sqrt (∫ ω, a ω ^ 2 ∂μ + 2 * ∫ ω, a ω * b ω ∂μ + ∫ ω, b ω ^ 2 ∂μ)
        ≤ Real.sqrt ((Real.sqrt (∫ ω, a ω ^ 2 ∂μ) + Real.sqrt (∫ ω, b ω ^ 2 ∂μ)) ^ 2) :=
      Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (∫ ω, a ω ^ 2 ∂μ) + Real.sqrt (∫ ω, b ω ^ 2 ∂μ) :=
      Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-! ### 3. Concrete Haar-circle model, `b(0) ≥ 1`, and full single-entry B2 theorem -/

/-- Minimal probability-measure circle interface matching Rook's `ConcreteCircle`
conventions: normalized measure (`IsProbabilityMeasure`), unit-circle coordinate `z`,
and vanishing positive Fourier moments `∫ (z ω)^n dμ = 0` for `n > 0`. -/
structure CircleHaarModel (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) where
  prob : IsProbabilityMeasure μ
  z : Ω → ℂ
  z_meas : Measurable z
  z_norm : ∀ ω, ‖z ω‖ = 1
  z_orth : ∀ n : ℕ, 0 < n → ∫ ω, (z ω) ^ n ∂μ = 0

namespace CircleHaarModel

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (H : CircleHaarModel Ω μ)

theorem bounded_integrable {α : Type*} [NormedAddCommGroup α] [IsFiniteMeasure μ]
    {f : Ω → α} (hf : AEStronglyMeasurable f μ) (C : ℝ) (hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    Integrable f μ := (integrable_const C).mono' hf hb

theorem integrable_pow (n : ℕ) : Integrable (fun ω => (H.z ω) ^ n) μ := by
  haveI := H.prob
  refine bounded_integrable (H.z_meas.pow_const n).aestronglyMeasurable 1 ?_
  filter_upwards with ω
  rw [norm_pow, H.z_norm ω, one_pow]

theorem integrable_poly_eval (Q : ℂ[X]) : Integrable (fun ω => Q.eval (H.z ω)) μ := by
  haveI := H.prob
  have heq : (fun ω => Q.eval (H.z ω)) =
      fun ω => ∑ k ∈ Finset.range (Q.natDegree + 1), Q.coeff k * (H.z ω) ^ k := by
    ext ω
    exact Q.eval_eq_sum_range _
  rw [heq]
  exact integrable_finset_sum _ fun k _ => (H.integrable_pow k).const_mul (Q.coeff k)

/-- Circle averaging of any analytic polynomial recovers its constant term `Q.eval 0`. -/
theorem integral_poly_eval (Q : ℂ[X]) : ∫ ω, Q.eval (H.z ω) ∂μ = Q.eval 0 := by
  haveI := H.prob
  have heq : (fun ω => Q.eval (H.z ω)) =
      fun ω => ∑ k ∈ Finset.range (Q.natDegree + 1), Q.coeff k * (H.z ω) ^ k := by
    ext ω
    exact Q.eval_eq_sum_range _
  rw [heq, integral_finset_sum _ fun k _ => (H.integrable_pow k).const_mul (Q.coeff k)]
  rw [Finset.sum_range_succ']
  have htail : ∑ k ∈ Finset.range Q.natDegree, ∫ ω, Q.coeff (k + 1) * (H.z ω) ^ (k + 1) ∂μ = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [integral_const_mul, H.z_orth (k + 1) (Nat.succ_pos k), mul_zero]
  rw [htail, zero_add]
  simp [Measure.real, measure_univ, Polynomial.coeff_zero_eq_eval_zero]

/-- Tern's averaging proof of `b(0) ≥ 1`: if `b = exteriorPoly c roots` (`c > 0`,
all roots exterior) satisfies `‖b(z ω)‖ ≥ 1` on the circle, then `1 ≤ c`. -/
theorem exteriorPoly_const_ge_one {c : ℝ} (hc : 0 < c) {roots : List ℂ}
    (hr : ∀ a ∈ roots, 1 < ‖a‖)
    (hb : ∀ ω, 1 ≤ ‖(exteriorPoly c roots).eval (H.z ω)‖) :
    1 ≤ c := by
  haveI := H.prob
  have hinv_le : c⁻¹ ≤ 1 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨M₀, hM₀, happrox⟩ := recipApproxPoly_uniform_approx hc hr hε
    let Q := recipApproxPoly c roots M₀
    have hQ0 : Q.eval 0 = ((c⁻¹ : ℝ) : ℂ) := recipApproxPoly_eval_zero c roots hM₀
    have hint : ∫ ω, Q.eval (H.z ω) ∂μ = ((c⁻¹ : ℝ) : ℂ) := by
      rw [H.integral_poly_eval Q, hQ0]
    have hpt : ∀ ω, ‖Q.eval (H.z ω)‖ ≤ 1 + ε := by
      intro ω
      have h1 := happrox M₀ le_rfl (H.z ω) (H.z_norm ω)
      have h2 : ‖((exteriorPoly c roots).eval (H.z ω))⁻¹‖ ≤ 1 := by
        rw [norm_inv]
        exact inv_le_one_of_one_le₀ (hb ω)
      have htri : ‖Q.eval (H.z ω)‖ ≤
          ‖Q.eval (H.z ω) - ((exteriorPoly c roots).eval (H.z ω))⁻¹‖ +
            ‖((exteriorPoly c roots).eval (H.z ω))⁻¹‖ := by
        simpa using norm_add_le
          (Q.eval (H.z ω) - ((exteriorPoly c roots).eval (H.z ω))⁻¹)
          (((exteriorPoly c roots).eval (H.z ω))⁻¹)
      linarith
    have hnorm : c⁻¹ ≤ ∫ ω, ‖Q.eval (H.z ω)‖ ∂μ := by
      calc
        c⁻¹ = ‖((c⁻¹ : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)]
        _ = ‖∫ ω, Q.eval (H.z ω) ∂μ‖ := by rw [hint]
        _ ≤ ∫ ω, ‖Q.eval (H.z ω)‖ ∂μ := norm_integral_le_integral_norm _
    have hle_const : ∫ ω, ‖Q.eval (H.z ω)‖ ∂μ ≤ ∫ _ω, (1 + ε : ℝ) ∂μ :=
      integral_mono (H.integrable_poly_eval Q).norm (integrable_const (1 + ε)) hpt
    have hconst : ∫ _ω, (1 + ε : ℝ) ∂μ = 1 + ε := by
      simp [Measure.real, measure_univ]
    linarith
  have h1 : 1 ≤ c * 1 := by
    calc
      1 = c * c⁻¹ := (mul_inv_cancel₀ hc.ne').symm
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left hinv_le hc.le
  linarith

/-- `L²` bound on `b - 1`: if `‖b(z ω)‖² = R ω ≥ 1` on the circle, then
`∫ ‖b(z ω) - 1‖² dμ ≤ ∫ (R ω - 1) dμ`. -/
theorem exteriorPoly_sub_one_L2_sq {c : ℝ} (hc : 0 < c) {roots : List ℂ}
    (hr : ∀ a ∈ roots, 1 < ‖a‖) {R : Ω → ℝ}
    (hR_ge : ∀ ω, 1 ≤ R ω) (hR_int : Integrable R μ)
    (hR_eq : ∀ ω, ‖(exteriorPoly c roots).eval (H.z ω)‖ ^ 2 = R ω) :
    ∫ ω, ‖(exteriorPoly c roots).eval (H.z ω) - 1‖ ^ 2 ∂μ ≤ ∫ ω, (R ω - 1) ∂μ := by
  haveI := H.prob
  let b := exteriorPoly c roots
  have hb_ge1 : ∀ ω, 1 ≤ ‖b.eval (H.z ω)‖ := by
    intro ω
    have hsq : 1 ≤ ‖b.eval (H.z ω)‖ ^ 2 := by rw [hR_eq ω]; exact hR_ge ω
    nlinarith [norm_nonneg (b.eval (H.z ω))]
  have hc1 : 1 ≤ c := H.exteriorPoly_const_ge_one hc hr hb_ge1
  have hb_int : Integrable (fun ω => b.eval (H.z ω)) μ := H.integrable_poly_eval b
  have hre_int : Integrable (fun ω => (b.eval (H.z ω)).re) μ :=
    Complex.reCLM.integrable_comp hb_int
  have hre_val : ∫ ω, (b.eval (H.z ω)).re ∂μ = c := by
    have hcomm := (Complex.reCLM.integral_comp_comm hb_int).symm
    change (∫ ω, b.eval (H.z ω) ∂μ).re = ∫ ω, (b.eval (H.z ω)).re ∂μ at hcomm
    rw [← hcomm, H.integral_poly_eval b, exteriorPoly_eval_zero]
    simp
  have hexp : (fun ω => ‖b.eval (H.z ω) - 1‖ ^ 2) =
      fun ω => R ω - 2 * (b.eval (H.z ω)).re + 1 := by
    ext ω
    have hsq : ‖b.eval (H.z ω) - 1‖ ^ 2 =
        ‖b.eval (H.z ω)‖ ^ 2 - 2 * (b.eval (H.z ω)).re + 1 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub, Complex.normSq_one]
      simp [Complex.mul_re]
      ring
    rw [hsq, hR_eq ω]
  erw [hexp, integral_add (hR_int.sub (hre_int.const_mul 2)) (integrable_const 1),
    integral_sub hR_int (hre_int.const_mul 2), integral_const_mul, hre_val,
    integral_sub hR_int (integrable_const 1)]
  have h1 : ∫ _ω, (1 : ℝ) ∂μ = 1 := by simp [Measure.real, measure_univ]
  rw [h1]
  linarith

end CircleHaarModel

/-! ### 4. Full single-entry concrete B2 theorem (connecting #11079 + #11080 + `b2_error_budget`) -/

namespace CircleHaarModel

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (H : CircleHaarModel Ω μ)

/-- Elementary uniform bound on `‖P.eval w‖` for `‖w‖ = 1`: `‖P.eval w‖ ≤ ∑ ‖P.coeff k‖`. -/
def polyCircleBound (P : ℂ[X]) : ℝ :=
  ∑ k ∈ Finset.range (P.natDegree + 1), ‖P.coeff k‖

theorem polyCircleBound_nonneg (P : ℂ[X]) : 0 ≤ polyCircleBound P :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem norm_poly_eval_le_circleBound (P : ℂ[X]) {w : ℂ} (hw : ‖w‖ = 1) :
    ‖P.eval w‖ ≤ polyCircleBound P := by
  rw [P.eval_eq_sum_range]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun k _ => ?_
  rw [norm_mul, norm_pow, hw, one_pow, mul_one]

/-- Full single-entry B2 theorem on a `CircleHaarModel`:
given `f : Ω → ℂ` with `‖f ω‖ ≤ 1`, target `δ > 0`, analytic polynomial `P₀` within
`L²` distance `2 * b2Tolerance δ` of `f`, and an exterior-root factor `b = exteriorPoly c roots`
whose squared modulus `R = |b|²` majorizes `max 1 |P₀|²` within `b2Tolerance δ`,
there exists a **pointwise-contractive** analytic polynomial `Q : ℂ[X]` (`‖Q(w)‖ ≤ 1` for
all `‖w‖ = 1`) within `L²` distance `δ` of `f`. -/
theorem bounded_analytic_poly_of_exterior_factor
    {f : Ω → ℂ} (hf_meas : AEStronglyMeasurable f μ) (hf_le : ∀ ω, ‖f ω‖ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ)
    {P₀ : ℂ[X]} (hP₀ : ∫ ω, ‖f ω - P₀.eval (H.z ω)‖ ^ 2 ∂μ ≤ (2 * b2Tolerance δ) ^ 2)
    {R : Ω → ℝ} (hR_int : Integrable R μ)
    (hR_lo : ∀ ω, max 1 (‖P₀.eval (H.z ω)‖ ^ 2) ≤ R ω)
    (hR_hi : ∀ ω, R ω ≤ max 1 (‖P₀.eval (H.z ω)‖ ^ 2) + b2Tolerance δ)
    {c : ℝ} (hc : 0 < c) {roots : List ℂ} (hr : ∀ a ∈ roots, 1 < ‖a‖)
    (hR_eq : ∀ ω, ‖(exteriorPoly c roots).eval (H.z ω)‖ ^ 2 = R ω)
    (hb_dom : ∀ w : ℂ, ‖w‖ = 1 → ‖P₀.eval w‖ ≤ ‖(exteriorPoly c roots).eval w‖) :
    ∃ Q : ℂ[X], (∀ w : ℂ, ‖w‖ = 1 → ‖Q.eval w‖ ≤ 1) ∧
      Real.sqrt (∫ ω, ‖f ω - Q.eval (H.z ω)‖ ^ 2 ∂μ) ≤ δ := by
  haveI := H.prob
  set η : ℝ := b2Tolerance δ
  have hη_pos : 0 < η := b2Tolerance_pos hδ
  set τ : ℝ := δ / 6
  have hτ_pos : 0 < τ := by positivity
  let b : ℂ[X] := exteriorPoly c roots
  let v : ℂ → ℂ := fun w => P₀.eval w / b.eval w
  have hb_ne : ∀ w : ℂ, ‖w‖ = 1 → b.eval w ≠ 0 := by
    intro w hw
    unfold b
    rw [exteriorPoly_eq_C_mul_factor, eval_mul, eval_C]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') (exteriorFactor_eval_ne_zero hr hw)
  have hv_le : ∀ w : ℂ, ‖w‖ = 1 → ‖v w‖ ≤ 1 := by
    intro w hw
    dsimp [v]
    rw [norm_div]
    exact (div_le_one (norm_pos_iff.mpr (hb_ne w hw))).mpr (hb_dom w hw)
  -- Step 1: Uniform approximation `P₀ * recipApproxPoly c roots M₀` to `v = P₀ / b` on `‖w‖ = 1`
  let Mp : ℝ := polyCircleBound P₀
  have hMp_nn : 0 ≤ Mp := polyCircleBound_nonneg P₀
  have hε_pos : 0 < (τ / 2) / (Mp + 1) := by positivity
  obtain ⟨M₀, _hM₀, happrox⟩ := recipApproxPoly_uniform_approx hc hr hε_pos
  let Qraw : ℂ[X] := P₀ * recipApproxPoly c roots M₀
  let Q : ℂ[X] := rescaleContractive τ Qraw
  have hQraw_err : ∀ w : ℂ, ‖w‖ = 1 → ‖Qraw.eval w - v w‖ ≤ τ / 2 := by
    intro w hw
    have hsplit : Qraw.eval w - v w =
        P₀.eval w * ((recipApproxPoly c roots M₀).eval w - (b.eval w)⁻¹) := by
      dsimp [Qraw, v]
      rw [eval_mul, div_eq_mul_inv]
      ring
    rw [hsplit, norm_mul]
    have h1 : ‖P₀.eval w‖ ≤ Mp := norm_poly_eval_le_circleBound P₀ hw
    have h2 : ‖(recipApproxPoly c roots M₀).eval w - (b.eval w)⁻¹‖ ≤ (τ / 2) / (Mp + 1) :=
      happrox M₀ le_rfl w hw
    calc
      ‖P₀.eval w‖ * ‖(recipApproxPoly c roots M₀).eval w - (b.eval w)⁻¹‖
          ≤ Mp * ((τ / 2) / (Mp + 1)) := mul_le_mul h1 h2 (norm_nonneg _) hMp_nn
      _ ≤ (Mp + 1) * ((τ / 2) / (Mp + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) hε_pos.le
      _ = τ / 2 := by field_simp [(by linarith : (0 : ℝ) < Mp + 1).ne']; ring
  have hQ_contr : ∀ w : ℂ, ‖w‖ = 1 → ‖Q.eval w‖ ≤ 1 :=
    fun w hw => rescaleContractive_norm_le_one hτ_pos (hv_le w hw) (hQraw_err w hw)
  have hQ_v : ∀ w : ℂ, ‖w‖ = 1 → ‖Q.eval w - v w‖ ≤ τ :=
    fun w hw => rescaleContractive_dist_le hτ_pos (hv_le w hw) (hQraw_err w hw)
  -- Step 2: Basic integrability on the probability space `μ`
  have hf_int2 : Integrable (fun ω => ‖f ω‖ ^ 2) μ := by
    refine bounded_integrable (hf_meas.norm.aemeasurable.pow_const 2).aestronglyMeasurable 1 ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [hf_le ω, norm_nonneg (f ω)]
  have hP₀_meas : AEStronglyMeasurable (fun ω => P₀.eval (H.z ω)) μ :=
    (H.integrable_poly_eval P₀).aestronglyMeasurable
  have hP₀_int2 : Integrable (fun ω => ‖P₀.eval (H.z ω)‖ ^ 2) μ := by
    refine bounded_integrable (hP₀_meas.norm.aemeasurable.pow_const 2).aestronglyMeasurable (Mp ^ 2) ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hbnd := norm_poly_eval_le_circleBound P₀ (H.z_norm ω)
    nlinarith [norm_nonneg (P₀.eval (H.z ω))]
  have hdiff_meas : AEStronglyMeasurable (fun ω => f ω - P₀.eval (H.z ω)) μ :=
    hf_meas.sub hP₀_meas
  have hdiff_int2 : Integrable (fun ω => ‖f ω - P₀.eval (H.z ω)‖ ^ 2) μ := by
    refine bounded_integrable (hdiff_meas.norm.aemeasurable.pow_const 2).aestronglyMeasurable ((1 + Mp) ^ 2) ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have htri : ‖f ω - P₀.eval (H.z ω)‖ ≤ 1 + Mp := by
      calc
        ‖f ω - P₀.eval (H.z ω)‖ ≤ ‖f ω‖ + ‖P₀.eval (H.z ω)‖ := norm_sub_le _ _
        _ ≤ 1 + Mp := add_le_add (hf_le ω) (norm_poly_eval_le_circleBound P₀ (H.z_norm ω))
    nlinarith [norm_nonneg (f ω - P₀.eval (H.z ω))]
  have hsum_int2 : Integrable (fun ω => (‖P₀.eval (H.z ω)‖ + ‖f ω‖) ^ 2) μ := by
    refine bounded_integrable ((hP₀_meas.norm.add hf_meas.norm).aemeasurable.pow_const 2).aestronglyMeasurable ((Mp + 1) ^ 2) ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hbnd : ‖P₀.eval (H.z ω)‖ + ‖f ω‖ ≤ Mp + 1 :=
      add_le_add (norm_poly_eval_le_circleBound P₀ (H.z_norm ω)) (hf_le ω)
    nlinarith [norm_nonneg (P₀.eval (H.z ω)), norm_nonneg (f ω)]
  have hprod_int : Integrable (fun ω => ‖f ω - P₀.eval (H.z ω)‖ * (‖P₀.eval (H.z ω)‖ + ‖f ω‖)) μ := by
    refine bounded_integrable (hdiff_meas.norm.mul (hP₀_meas.norm.add hf_meas.norm))
      ((1 + Mp) * (Mp + 1)) ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)))]
    have h1 : ‖f ω - P₀.eval (H.z ω)‖ ≤ 1 + Mp :=
      (norm_sub_le _ _).trans (add_le_add (hf_le ω) (norm_poly_eval_le_circleBound P₀ (H.z_norm ω)))
    have h2 : ‖P₀.eval (H.z ω)‖ + ‖f ω‖ ≤ Mp + 1 :=
      add_le_add (norm_poly_eval_le_circleBound P₀ (H.z_norm ω)) (hf_le ω)
    exact mul_le_mul h1 h2 (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by linarith)
  have hPf_int : Integrable (fun ω => ‖P₀.eval (H.z ω)‖ * ‖f ω‖) μ := by
    refine bounded_integrable (hP₀_meas.norm.mul hf_meas.norm) Mp ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    calc
      ‖P₀.eval (H.z ω)‖ * ‖f ω‖ ≤ Mp * 1 :=
        mul_le_mul (norm_poly_eval_le_circleBound P₀ (H.z_norm ω)) (hf_le ω) (norm_nonneg _) hMp_nn
      _ = Mp := mul_one Mp
  have hdiff_f_int : Integrable (fun ω => ‖f ω - P₀.eval (H.z ω)‖ * ‖f ω‖) μ := by
    refine bounded_integrable (hdiff_meas.norm.mul hf_meas.norm) (1 + Mp) ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    have h1 : ‖f ω - P₀.eval (H.z ω)‖ ≤ 1 + Mp :=
      (norm_sub_le _ _).trans (add_le_add (hf_le ω) (norm_poly_eval_le_circleBound P₀ (H.z_norm ω)))
    calc
      ‖f ω - P₀.eval (H.z ω)‖ * ‖f ω‖ ≤ (1 + Mp) * 1 :=
        mul_le_mul h1 (hf_le ω) (norm_nonneg _) (by linarith)
      _ = 1 + Mp := mul_one _
  -- Step 3: `L²` norm bounds for `f`, `f - P₀`, `P₀`, and `∫ (R - 1)`
  have hL2_f : Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂μ) ≤ 1 := by
    have hle : ∫ ω, ‖f ω‖ ^ 2 ∂μ ≤ 1 := by
      calc
        ∫ ω, ‖f ω‖ ^ 2 ∂μ ≤ ∫ _ω, (1 : ℝ) ∂μ :=
          integral_mono hf_int2 (integrable_const 1) fun ω => by
            nlinarith [hf_le ω, norm_nonneg (f ω)]
        _ = 1 := by simp [Measure.real, measure_univ]
    calc
      Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂μ) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hle
      _ = 1 := Real.sqrt_one
  have hL2_diff : Real.sqrt (∫ ω, ‖f ω - P₀.eval (H.z ω)‖ ^ 2 ∂μ) ≤ 2 * η := by
    calc
      Real.sqrt (∫ ω, ‖f ω - P₀.eval (H.z ω)‖ ^ 2 ∂μ)
          ≤ Real.sqrt ((2 * η) ^ 2) := Real.sqrt_le_sqrt hP₀
      _ = 2 * η := Real.sqrt_sq (by linarith)
  have hL2_P₀ : Real.sqrt (∫ ω, ‖P₀.eval (H.z ω)‖ ^ 2 ∂μ) ≤ 1 + 2 * η := by
    have hpt : ∀ ω, ‖P₀.eval (H.z ω)‖ ^ 2 ≤ (‖f ω - P₀.eval (H.z ω)‖ + ‖f ω‖) ^ 2 := by
      intro ω
      have htri : ‖P₀.eval (H.z ω)‖ ≤ ‖f ω - P₀.eval (H.z ω)‖ + ‖f ω‖ := by
        have h1 : ‖P₀.eval (H.z ω) - f ω‖ = ‖f ω - P₀.eval (H.z ω)‖ := norm_sub_rev _ _
        have h2 : ‖P₀.eval (H.z ω)‖ ≤ ‖P₀.eval (H.z ω) - f ω‖ + ‖f ω‖ := by
          simpa using norm_add_le (P₀.eval (H.z ω) - f ω) (f ω)
        linarith
      nlinarith [norm_nonneg (P₀.eval (H.z ω)), norm_nonneg (f ω - P₀.eval (H.z ω)), norm_nonneg (f ω)]
    have hint_rhs : Integrable (fun ω => (‖f ω - P₀.eval (H.z ω)‖ + ‖f ω‖) ^ 2) μ := by
      have hexp : (fun ω => (‖f ω - P₀.eval (H.z ω)‖ + ‖f ω‖) ^ 2) =
          fun ω => ‖f ω - P₀.eval (H.z ω)‖ ^ 2 + 2 * (‖f ω - P₀.eval (H.z ω)‖ * ‖f ω‖) + ‖f ω‖ ^ 2 := by
        ext ω; ring
      rw [hexp]
      exact (hdiff_int2.add (hdiff_f_int.const_mul 2)).add hf_int2
    have htri_L2 := sqrt_integral_add_sq_le (fun ω => norm_nonneg (f ω - P₀.eval (H.z ω)))
      (fun ω => norm_nonneg (f ω)) hdiff_int2 hf_int2 hdiff_f_int
    calc
      Real.sqrt (∫ ω, ‖P₀.eval (H.z ω)‖ ^ 2 ∂μ)
          ≤ Real.sqrt (∫ ω, (‖f ω - P₀.eval (H.z ω)‖ + ‖f ω‖) ^ 2 ∂μ) :=
        Real.sqrt_le_sqrt (integral_mono hP₀_int2 hint_rhs hpt)
      _ ≤ Real.sqrt (∫ ω, ‖f ω - P₀.eval (H.z ω)‖ ^ 2 ∂μ) + Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂μ) := htri_L2
      _ ≤ 2 * η + 1 := add_le_add hL2_diff hL2_f
      _ = 1 + 2 * η := by ring
  have hR_sub_one : ∫ ω, (R ω - 1) ∂μ ≤ 5 * η + 4 * η ^ 2 := by
    have hpt : ∀ ω, R ω - 1 ≤ ‖f ω - P₀.eval (H.z ω)‖ * (‖P₀.eval (H.z ω)‖ + ‖f ω‖) + η := by
      intro ω
      have h1 : R ω - 1 ≤ (max 1 (‖P₀.eval (H.z ω)‖ ^ 2) - 1) + η := by linarith [hR_hi ω]
      have h2 := max_one_sq_sub_one_le (norm_nonneg (P₀.eval (H.z ω))) (norm_nonneg (f ω)) (hf_le ω)
      have h3 : |‖P₀.eval (H.z ω)‖ ^ 2 - ‖f ω‖ ^ 2| ≤
          ‖f ω - P₀.eval (H.z ω)‖ * (‖P₀.eval (H.z ω)‖ + ‖f ω‖) := by
        have hfac : ‖P₀.eval (H.z ω)‖ ^ 2 - ‖f ω‖ ^ 2 =
            (‖P₀.eval (H.z ω)‖ - ‖f ω‖) * (‖P₀.eval (H.z ω)‖ + ‖f ω‖) := by ring
        rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        have hrev : |‖P₀.eval (H.z ω)‖ - ‖f ω‖| ≤ ‖f ω - P₀.eval (H.z ω)‖ := by
          rw [abs_sub_comm]
          exact abs_norm_sub_norm_le (f ω) (P₀.eval (H.z ω))
        exact mul_le_mul_of_nonneg_right hrev (add_nonneg (norm_nonneg _) (norm_nonneg _))
      linarith
    have hint_le := integral_mono (hR_int.sub (integrable_const 1))
      (hprod_int.add (integrable_const η)) hpt
    erw [integral_add hprod_int (integrable_const η)] at hint_le
    have hη_const : ∫ _ω, η ∂μ = η := by simp [Measure.real, measure_univ]
    rw [hη_const] at hint_le
    have hcs := integral_mul_le_sqrt_mul_sqrt
      (fun ω => norm_nonneg (f ω - P₀.eval (H.z ω)))
      (fun ω => add_nonneg (norm_nonneg (P₀.eval (H.z ω))) (norm_nonneg (f ω)))
      hdiff_int2 hsum_int2 hprod_int
    have hsum_L2 := sqrt_integral_add_sq_le
      (fun ω => norm_nonneg (P₀.eval (H.z ω))) (fun ω => norm_nonneg (f ω))
      hP₀_int2 hf_int2 hPf_int
    have hsum_bound : Real.sqrt (∫ ω, (‖P₀.eval (H.z ω)‖ + ‖f ω‖) ^ 2 ∂μ) ≤ 2 + 2 * η := by
      linarith
    have hprod_bound : ∫ ω, ‖f ω - P₀.eval (H.z ω)‖ * (‖P₀.eval (H.z ω)‖ + ‖f ω‖) ∂μ ≤
        (2 * η) * (2 + 2 * η) :=
      hcs.trans (mul_le_mul hL2_diff hsum_bound (Real.sqrt_nonneg _) (by linarith))
    exact hint_le.trans ((add_le_add hprod_bound (le_refl η)).trans_eq (by ring))
  -- Step 4: Bound `‖P₀ - v‖₂ ≤ ‖b - 1‖₂ ≤ √(5η + 4η²)` and `‖v - Q‖₂ ≤ τ = δ/6`
  have hb_ge1 : ∀ ω, 1 ≤ R ω := fun ω => (le_max_left 1 _).trans (hR_lo ω)
  have hb_sub1_L2 : ∫ ω, ‖b.eval (H.z ω) - 1‖ ^ 2 ∂μ ≤ 5 * η + 4 * η ^ 2 :=
    (H.exteriorPoly_sub_one_L2_sq hc hr hb_ge1 hR_int hR_eq).trans hR_sub_one
  have hv_meas : AEStronglyMeasurable (fun ω => v (H.z ω)) μ :=
    (hP₀_meas.aemeasurable.div (H.integrable_poly_eval b).aemeasurable).aestronglyMeasurable
  have hQ_meas : AEStronglyMeasurable (fun ω => Q.eval (H.z ω)) μ :=
    (H.integrable_poly_eval Q).aestronglyMeasurable
  have hPv_int2 : Integrable (fun ω => ‖P₀.eval (H.z ω) - v (H.z ω)‖ ^ 2) μ := by
    refine bounded_integrable ((hP₀_meas.sub hv_meas).norm.aemeasurable.pow_const 2).aestronglyMeasurable ((Mp + 1) ^ 2) ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have htri : ‖P₀.eval (H.z ω) - v (H.z ω)‖ ≤ Mp + 1 :=
      (norm_sub_le _ _).trans
        (add_le_add (norm_poly_eval_le_circleBound P₀ (H.z_norm ω)) (hv_le (H.z ω) (H.z_norm ω)))
    nlinarith [norm_nonneg (P₀.eval (H.z ω) - v (H.z ω))]
  have hvQ_int2 : Integrable (fun ω => ‖v (H.z ω) - Q.eval (H.z ω)‖ ^ 2) μ := by
    refine bounded_integrable ((hv_meas.sub hQ_meas).norm.aemeasurable.pow_const 2).aestronglyMeasurable (τ ^ 2) ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : ‖v (H.z ω) - Q.eval (H.z ω)‖ ≤ τ := by
      rw [norm_sub_rev]; exact hQ_v (H.z ω) (H.z_norm ω)
    nlinarith [norm_nonneg (v (H.z ω) - Q.eval (H.z ω))]
  have hb_sub1_int2 : Integrable (fun ω => ‖b.eval (H.z ω) - 1‖ ^ 2) μ := by
    have hre_int : Integrable (fun ω => (b.eval (H.z ω)).re) μ :=
      Complex.reCLM.integrable_comp (H.integrable_poly_eval b)
    have hexp : (fun ω => ‖b.eval (H.z ω) - 1‖ ^ 2) =
        fun ω => R ω - 2 * (b.eval (H.z ω)).re + 1 := by
      ext ω
      rw [← hR_eq ω, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub, Complex.normSq_one]
      simp [Complex.mul_re]
      ring
    rw [hexp]
    exact (hR_int.sub (hre_int.const_mul 2)).add (integrable_const 1)
  have hPv_le_b : ∫ ω, ‖P₀.eval (H.z ω) - v (H.z ω)‖ ^ 2 ∂μ ≤ 5 * η + 4 * η ^ 2 := by
    have hpt : ∀ ω, ‖P₀.eval (H.z ω) - v (H.z ω)‖ ^ 2 ≤ ‖b.eval (H.z ω) - 1‖ ^ 2 := by
      intro ω
      have hne := hb_ne (H.z ω) (H.z_norm ω)
      have hfac : P₀.eval (H.z ω) - v (H.z ω) = v (H.z ω) * (b.eval (H.z ω) - 1) := by
        dsimp [v]
        field_simp [hne]
        ring
      have hnorm : ‖P₀.eval (H.z ω) - v (H.z ω)‖ ≤ ‖b.eval (H.z ω) - 1‖ := by
        rw [hfac, norm_mul]
        calc
          ‖v (H.z ω)‖ * ‖b.eval (H.z ω) - 1‖ ≤ 1 * ‖b.eval (H.z ω) - 1‖ :=
            mul_le_mul_of_nonneg_right (hv_le (H.z ω) (H.z_norm ω)) (norm_nonneg _)
          _ = ‖b.eval (H.z ω) - 1‖ := one_mul _
      nlinarith [norm_nonneg (P₀.eval (H.z ω) - v (H.z ω)), norm_nonneg (b.eval (H.z ω) - 1)]
    exact (integral_mono hPv_int2 hb_sub1_int2 hpt).trans hb_sub1_L2
  have hvQ_L2 : Real.sqrt (∫ ω, ‖v (H.z ω) - Q.eval (H.z ω)‖ ^ 2 ∂μ) ≤ τ := by
    have hle : ∫ ω, ‖v (H.z ω) - Q.eval (H.z ω)‖ ^ 2 ∂μ ≤ τ ^ 2 := by
      calc
        ∫ ω, ‖v (H.z ω) - Q.eval (H.z ω)‖ ^ 2 ∂μ ≤ ∫ _ω, τ ^ 2 ∂μ :=
          integral_mono hvQ_int2 (integrable_const (τ ^ 2)) fun ω => by
            have h1 : ‖v (H.z ω) - Q.eval (H.z ω)‖ ≤ τ := by
              rw [norm_sub_rev]; exact hQ_v (H.z ω) (H.z_norm ω)
            nlinarith [norm_nonneg (v (H.z ω) - Q.eval (H.z ω))]
        _ = τ ^ 2 := by simp [Measure.real, measure_univ]
    calc
      Real.sqrt (∫ ω, ‖v (H.z ω) - Q.eval (H.z ω)‖ ^ 2 ∂μ) ≤ Real.sqrt (τ ^ 2) :=
        Real.sqrt_le_sqrt hle
      _ = τ := Real.sqrt_sq hτ_pos.le
  -- Step 5: Assemble the three `L²` errors and apply `b2_error_budget`
  have hfQ_int2 : Integrable (fun ω => ‖f ω - Q.eval (H.z ω)‖ ^ 2) μ := by
    refine bounded_integrable ((hf_meas.sub hQ_meas).norm.aemeasurable.pow_const 2).aestronglyMeasurable 4 ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : ‖f ω - Q.eval (H.z ω)‖ ≤ 2 := by
      calc
        ‖f ω - Q.eval (H.z ω)‖ ≤ ‖f ω‖ + ‖Q.eval (H.z ω)‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (hf_le ω) (hQ_contr (H.z ω) (H.z_norm ω))
        _ = 2 := by norm_num
    nlinarith [norm_nonneg (f ω - Q.eval (H.z ω))]
  have hPv_vQ_int : Integrable (fun ω => ‖P₀.eval (H.z ω) - v (H.z ω)‖ * ‖v (H.z ω) - Q.eval (H.z ω)‖) μ := by
    refine bounded_integrable ((hP₀_meas.sub hv_meas).norm.mul (hv_meas.sub hQ_meas).norm)
      ((Mp + 1) * τ) ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    have h1 : ‖P₀.eval (H.z ω) - v (H.z ω)‖ ≤ Mp + 1 :=
      (norm_sub_le _ _).trans
        (add_le_add (norm_poly_eval_le_circleBound P₀ (H.z_norm ω)) (hv_le (H.z ω) (H.z_norm ω)))
    have h2 : ‖v (H.z ω) - Q.eval (H.z ω)‖ ≤ τ := by
      rw [norm_sub_rev]; exact hQ_v (H.z ω) (H.z_norm ω)
    exact mul_le_mul h1 h2 (norm_nonneg _) (by linarith)
  have hP0Q_sum_int2 : Integrable (fun ω => (‖P₀.eval (H.z ω) - v (H.z ω)‖ + ‖v (H.z ω) - Q.eval (H.z ω)‖) ^ 2) μ := by
    have hexp : (fun ω => (‖P₀.eval (H.z ω) - v (H.z ω)‖ + ‖v (H.z ω) - Q.eval (H.z ω)‖) ^ 2) =
        fun ω => ‖P₀.eval (H.z ω) - v (H.z ω)‖ ^ 2 +
          2 * (‖P₀.eval (H.z ω) - v (H.z ω)‖ * ‖v (H.z ω) - Q.eval (H.z ω)‖) +
          ‖v (H.z ω) - Q.eval (H.z ω)‖ ^ 2 := by
      ext ω; ring
    rw [hexp]
    exact (hPv_int2.add (hPv_vQ_int.const_mul 2)).add hvQ_int2
  have hdiff_tail_int : Integrable (fun ω =>
      ‖f ω - P₀.eval (H.z ω)‖ * (‖P₀.eval (H.z ω) - v (H.z ω)‖ + ‖v (H.z ω) - Q.eval (H.z ω)‖)) μ := by
    refine bounded_integrable
      (hdiff_meas.norm.mul ((hP₀_meas.sub hv_meas).norm.add (hv_meas.sub hQ_meas).norm))
      ((1 + Mp) * (Mp + 1 + τ)) ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)))]
    have h1 : ‖f ω - P₀.eval (H.z ω)‖ ≤ 1 + Mp :=
      (norm_sub_le _ _).trans (add_le_add (hf_le ω) (norm_poly_eval_le_circleBound P₀ (H.z_norm ω)))
    have h2 : ‖P₀.eval (H.z ω) - v (H.z ω)‖ + ‖v (H.z ω) - Q.eval (H.z ω)‖ ≤ Mp + 1 + τ := by
      have ha : ‖P₀.eval (H.z ω) - v (H.z ω)‖ ≤ Mp + 1 :=
        (norm_sub_le _ _).trans
          (add_le_add (norm_poly_eval_le_circleBound P₀ (H.z_norm ω)) (hv_le (H.z ω) (H.z_norm ω)))
      have hb' : ‖v (H.z ω) - Q.eval (H.z ω)‖ ≤ τ := by
        rw [norm_sub_rev]; exact hQ_v (H.z ω) (H.z_norm ω)
      linarith
    exact mul_le_mul h1 h2 (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by linarith)
  have htotal_int2 : Integrable (fun ω =>
      (‖f ω - P₀.eval (H.z ω)‖ +
        (‖P₀.eval (H.z ω) - v (H.z ω)‖ + ‖v (H.z ω) - Q.eval (H.z ω)‖)) ^ 2) μ := by
    have hexp : (fun ω =>
        (‖f ω - P₀.eval (H.z ω)‖ +
          (‖P₀.eval (H.z ω) - v (H.z ω)‖ + ‖v (H.z ω) - Q.eval (H.z ω)‖)) ^ 2) =
        fun ω => ‖f ω - P₀.eval (H.z ω)‖ ^ 2 +
          2 * (‖f ω - P₀.eval (H.z ω)‖ *
            (‖P₀.eval (H.z ω) - v (H.z ω)‖ + ‖v (H.z ω) - Q.eval (H.z ω)‖)) +
          (‖P₀.eval (H.z ω) - v (H.z ω)‖ + ‖v (H.z ω) - Q.eval (H.z ω)‖) ^ 2 := by
      ext ω; ring
    rw [hexp]
    exact (hdiff_int2.add (hdiff_tail_int.const_mul 2)).add hP0Q_sum_int2
  have hpt_total : ∀ ω, ‖f ω - Q.eval (H.z ω)‖ ^ 2 ≤
      (‖f ω - P₀.eval (H.z ω)‖ +
        (‖P₀.eval (H.z ω) - v (H.z ω)‖ + ‖v (H.z ω) - Q.eval (H.z ω)‖)) ^ 2 := by
    intro ω
    have hsplit : f ω - Q.eval (H.z ω) =
        (f ω - P₀.eval (H.z ω)) + ((P₀.eval (H.z ω) - v (H.z ω)) + (v (H.z ω) - Q.eval (H.z ω))) := by
      ring
    have htri : ‖f ω - Q.eval (H.z ω)‖ ≤
        ‖f ω - P₀.eval (H.z ω)‖ + (‖P₀.eval (H.z ω) - v (H.z ω)‖ + ‖v (H.z ω) - Q.eval (H.z ω)‖) := by
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    nlinarith [norm_nonneg (f ω - Q.eval (H.z ω)), norm_nonneg (f ω - P₀.eval (H.z ω)),
      norm_nonneg (P₀.eval (H.z ω) - v (H.z ω)), norm_nonneg (v (H.z ω) - Q.eval (H.z ω))]
  refine ⟨Q, hQ_contr, ?_⟩
  have hstep1 := sqrt_integral_add_sq_le
    (fun ω => norm_nonneg (f ω - P₀.eval (H.z ω)))
    (fun ω => add_nonneg (norm_nonneg (P₀.eval (H.z ω) - v (H.z ω))) (norm_nonneg (v (H.z ω) - Q.eval (H.z ω))))
    hdiff_int2 hP0Q_sum_int2 hdiff_tail_int
  have hstep2 := sqrt_integral_add_sq_le
    (fun ω => norm_nonneg (P₀.eval (H.z ω) - v (H.z ω)))
    (fun ω => norm_nonneg (v (H.z ω) - Q.eval (H.z ω)))
    hPv_int2 hvQ_int2 hPv_vQ_int
  have hPv_sqrt : Real.sqrt (∫ ω, ‖P₀.eval (H.z ω) - v (H.z ω)‖ ^ 2 ∂μ) ≤
      Real.sqrt (5 * η + 4 * η ^ 2) :=
    Real.sqrt_le_sqrt hPv_le_b
  calc
    Real.sqrt (∫ ω, ‖f ω - Q.eval (H.z ω)‖ ^ 2 ∂μ)
        ≤ Real.sqrt (∫ ω, (‖f ω - P₀.eval (H.z ω)‖ +
            (‖P₀.eval (H.z ω) - v (H.z ω)‖ + ‖v (H.z ω) - Q.eval (H.z ω)‖)) ^ 2 ∂μ) :=
      Real.sqrt_le_sqrt (integral_mono hfQ_int2 htotal_int2 hpt_total)
    _ ≤ Real.sqrt (∫ ω, ‖f ω - P₀.eval (H.z ω)‖ ^ 2 ∂μ) +
          Real.sqrt (∫ ω, (‖P₀.eval (H.z ω) - v (H.z ω)‖ + ‖v (H.z ω) - Q.eval (H.z ω)‖) ^ 2 ∂μ) :=
      hstep1
    _ ≤ Real.sqrt (∫ ω, ‖f ω - P₀.eval (H.z ω)‖ ^ 2 ∂μ) +
          (Real.sqrt (∫ ω, ‖P₀.eval (H.z ω) - v (H.z ω)‖ ^ 2 ∂μ) +
            Real.sqrt (∫ ω, ‖v (H.z ω) - Q.eval (H.z ω)‖ ^ 2 ∂μ)) :=
      add_le_add_left hstep2 _
    _ ≤ 2 * η + (Real.sqrt (5 * η + 4 * η ^ 2) + τ) :=
      add_le_add hL2_diff (add_le_add hPv_sqrt hvQ_L2)
    _ = 2 * η + Real.sqrt (5 * η + 4 * η ^ 2) + δ / 6 := by ring
    _ ≤ δ := b2_error_budget hδ hη_pos.le le_rfl

end CircleHaarModel

end Shifts
