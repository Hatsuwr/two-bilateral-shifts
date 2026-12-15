import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Fixed-degree compactness and rigidity for a finite rotation orbit

This module proves the scalar compactness step of Lemma 4. The ambient model
is the bounded functions with the L² metric. Multiplication is only assumed
continuous in a variable with fixed other factor, and the orbit factors of
the input act by isometries. Completeness and joint continuity of
multiplication in that metric are not needed.
-/

noncomputable section
open Polynomial Finset Filter Topology

namespace Shifts

/-- A divisor of a nonzero monomial over ℂ has only a single coefficient.
The proof compares the largest and smallest degrees on the two sides. -/
theorem monomial_of_dvd_monomial {P : ℂ[X]} {β : ℂ} (hβ : β ≠ 0) {N : ℕ}
    (h : P ∣ C β * X ^ N) : P = C P.leadingCoeff * X ^ P.natDegree := by
  obtain ⟨G,hPG⟩ := h
  have hne : P * G ≠ 0 := by
    rw [← hPG]
    exact mul_ne_zero (C_ne_zero.mpr hβ) (pow_ne_zero _ X_ne_zero)
  have hp := left_ne_zero_of_mul hne
  have hg := right_ne_zero_of_mul hne
  have h₁ := congrArg Polynomial.natDegree hPG
  rw [natDegree_C_mul_X_pow N β hβ, natDegree_mul hp hg] at h₁
  have h₂ := congrArg Polynomial.natTrailingDegree hPG
  rw [C_mul_X_pow_eq_monomial, natTrailingDegree_monomial hβ, natTrailingDegree_mul hp hg] at h₂
  have ht : P.natTrailingDegree = P.natDegree := by
    have := natTrailingDegree_le_natDegree G
    have := natTrailingDegree_le_natDegree P
    omega
  ext n
  rw [coeff_C_mul_X_pow]
  rcases lt_trichotomy n P.natDegree with hlt | heq | hgt
  · rw [if_neg hlt.ne, coeff_eq_zero_of_lt_natTrailingDegree (ht.symm ▸ hlt)]
  · rw [if_pos heq, heq, coeff_natDegree]
  · rw [if_neg hgt.ne', coeff_eq_zero_of_natDegree_lt hgt]

/-- If the product of all rotated copies is a nonzero monomial of degree
dq, the original polynomial is a monomial of degree d. -/
theorem orbit_polynomial_rigidity (P : ℂ[X]) {q d : ℕ} (hq : 0 < q)
    {ω β : ℂ} (hw : ω ≠ 0) (hβ : β ≠ 0)
    (horbit : (∏ i ∈ range q, P.comp (C (ω ^ i) * X)) = C β * X ^ (d * q)) :
    P = C P.leadingCoeff * X ^ d := by
  have hfactor : P ∣ C β * X ^ (d*q) := by
    rw [← horbit]
    have ha := dvd_prod_of_mem (fun i => P.comp (C (ω ^ i) * X)) (mem_range.mpr hq)
    change P.comp (C (ω ^ (0 : ℕ)) * X) ∣ _ at ha
    rw [pow_zero, map_one, one_mul, comp_X] at ha
    exact ha
  have hprod : (∏ i ∈ range q, P.comp (C (ω ^ i) * X)) ≠ 0 := by
    rw [horbit]
    exact mul_ne_zero (C_ne_zero.mpr hβ) (pow_ne_zero _ X_ne_zero)
  have hdeg := congrArg Polynomial.natDegree horbit
  rw [natDegree_prod _ _ (prod_ne_zero_iff.mp hprod), natDegree_C_mul_X_pow _ _ hβ] at hdeg
  simp only [natDegree_comp, natDegree_C_mul (pow_ne_zero _ hw), natDegree_X, mul_one,
    sum_const, card_range, smul_eq_mul, Nat.mul_comm q] at hdeg
  have hpd : P.natDegree = d := Nat.mul_right_cancel hq hdeg
  exact (monomial_of_dvd_monomial hβ hfactor).trans (by rw [hpd])

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Unit vectors approximated within a vanishing sequence of tolerances by
polynomials of bounded degree have a polynomial subsequential limit. -/
theorem polynomial_limit_subsequence (ev : ℂ[X] →ₗ[ℂ] E) {b : ℕ}
    (f : ℕ → E) (hf : ∀ n, ‖f n‖ = 1) (p : ℕ → degreeLT ℂ b)
    {u : ℕ → ℝ} (hu : StrictAnti u) (hu0 : Tendsto u atTop (𝓝 0))
    (hclose : ∀ n, dist (f n) (ev (p n)) < u n) :
    ∃ (P : degreeLT ℂ b) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (f ∘ φ) atTop (𝓝 (ev P)) := by
  let F := ev.comp (degreeLT ℂ b).subtype
  let V := LinearMap.range F
  letI : FiniteDimensional ℂ (degreeLT ℂ b) := (degreeLTEquiv ℂ b).symm.finiteDimensional
  letI : FiniteDimensional ℂ V := F.finiteDimensional_range
  letI : ProperSpace V := FiniteDimensional.proper ℂ V
  let g : ℕ → V := fun n => ⟨F (p n), LinearMap.mem_range.mpr ⟨p n, rfl⟩⟩
  have hb : ∀ n, g n ∈ Metric.closedBall (0 : V) (u 0 + 1) := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖ev (p n)‖ ≤ _
    rw [← dist_zero_right]
    refine (dist_triangle _ (f n) _).trans ?_
    rw [dist_comm, dist_zero_right, hf]
    exact add_le_add_right ((hclose n).le.trans (hu.antitone (Nat.zero_le n))) 1
  obtain ⟨x, _, φ, hφ, hl⟩ := (isCompact_closedBall (0 : V) (u 0 + 1)).tendsto_subseq hb
  obtain ⟨P,hP⟩ := LinearMap.mem_range.mp x.property
  refine ⟨P, φ, hφ, ?_⟩
  have hlim : Tendsto (fun n => ev (p (φ n))) atTop (𝓝 (ev P)) := by
    change Tendsto (fun n => (g (φ n) : E)) atTop (𝓝 (F P))
    rw [hP]
    exact (continuous_subtype_val.tendsto x).comp hl
  apply hlim.congr_dist
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun n => by rw [dist_comm]; exact (hclose (φ n)).le) (hu0.comp hφ.tendsto_atTop)

variable [CommMonoid E]

omit [NormedSpace ℂ E] in
/-- Continuity of the orbit product along unimodular inputs follows from
the triangle inequality and the isometries supplied by the input factors. -/
theorem tendsto_rotation_product (R : ℕ → E → E) (hc : ∀ i, Continuous (R i))
    (hm : ∀ v : E, Continuous (fun x : E => x * v))
    {f : ℕ → E} {x : E} (hf : Tendsto f atTop (𝓝 x)) (q : ℕ)
    (hi : ∀ n i, i < q → Isometry (fun u => R i (f n) * u)) :
    Tendsto (fun n => ∏ i ∈ range q, R i (f n)) atTop (𝓝 (∏ i ∈ range q, R i x)) := by
  induction q with
  | zero => simpa only [range_zero, prod_empty] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : E)) atTop (𝓝 1))
  | succ q ih =>
    have ht := ih (fun n i h => hi n i (Nat.lt_succ_of_lt h))
    let z := ∏ i ∈ range q, R i x
    have hz : Tendsto (fun n => R q (f n) * z) atTop (𝓝 (R q x * z)) :=
      ((hm z).tendsto _).comp (((hc q).tendsto _).comp hf)
    simp only [prod_range_succ, mul_comm _ (R q _)]
    apply hz.congr_dist
    convert (tendsto_iff_dist_tendsto_zero.mp ht) using 1
    funext n
    rw [(hi n q (Nat.lt_succ_self q)).dist_eq, dist_comm]

/-- The elementary data needed of a scalar-function space. The intended
example is bounded functions with the L² norm, rotations by powers of ω,
and ordinary evaluation of polynomials on the unit circle. -/
structure RotationModel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CommMonoid E] where
  ev : ℂ[X] →ₗ[ℂ] E
  ev_inj : Function.Injective ev
  ev_one : ev 1 = 1
  ev_mul : ∀ P Q, ev (P * Q) = ev P * ev Q
  ev_norm : ∀ n : ℕ, ‖ev (X ^ n)‖ = 1
  ω : ℂ
  ω_ne : ω ≠ 0
  R : ℕ → E → E
  cont_rot : ∀ i, Continuous (R i)
  rot_poly : ∀ i P, R i (ev P) = ev (P.comp (C (ω ^ i) * X))
  cont_mul : ∀ v : E, Continuous (fun x : E => x * v)

namespace RotationModel

variable (M : RotationModel E)

/-- The scalar parts of the determinant hypotheses: unimodularity and
the identity obtained upon multiplying around the finite orbit. -/
def OrbitData (q d : ℕ) (f : E) : Prop :=
  ‖f‖ = 1 ∧ (∀ i, i < q → Isometry (fun u => M.R i f * u)) ∧
    ∃ β : ℂ, ‖β‖ = 1 ∧
      (∏ i ∈ range q, M.R i f) = β • M.ev (X ^ (d * q))

private theorem monomial_limit {f : ℕ → E} {P : ℂ[X]} {q d : ℕ} (hq : 0 < q)
    (hf : ∀ n, M.OrbitData q d (f n)) (ht : Tendsto f atTop (𝓝 (M.ev P))) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ M.ev P = c • M.ev (X ^ d) := by
  have hnorm : ‖M.ev P‖ = 1 := by
    apply tendsto_nhds_unique ht.norm
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hf n).1.symm)
  have hlim := tendsto_rotation_product M.R M.cont_rot M.cont_mul ht q (fun n => (hf n).2.1)
  let u := fun c : ℂ => c • M.ev (X ^ (d * q))
  have hu : Continuous u := continuous_id.smul continuous_const
  have hK := ((isCompact_sphere (0 : ℂ) 1).image hu).isClosed
  have hmem : (∏ i ∈ range q, M.R i (M.ev P)) ∈ u '' Metric.sphere (0 : ℂ) 1 := by
    refine hK.mem_of_tendsto hlim (Eventually.of_forall ?_)
    intro n
    obtain ⟨β,hβ,hprod⟩ := (hf n).2.2
    exact ⟨β, by rwa [Metric.mem_sphere, dist_zero_right], hprod.symm⟩
  obtain ⟨β,hβ,hprod⟩ := hmem
  rw [Metric.mem_sphere, dist_zero_right] at hβ
  have hb : β ≠ 0 := fun he => by simp [he] at hβ
  let evₘ : ℂ[X] →* E := ⟨⟨M.ev, M.ev_one⟩, M.ev_mul⟩
  have hid : (∏ i ∈ range q, P.comp (C (M.ω ^ i) * X)) = C β * X ^ (d * q) := by
    apply M.ev_inj
    rw [C_mul', map_smul]
    change evₘ _ = u β
    rw [map_prod, hprod]
    exact prod_congr rfl (fun i _ => (M.rot_poly i P).symm)
  have hp := orbit_polynomial_rigidity P hq M.ω_ne hb hid
  have he : M.ev P = P.leadingCoeff • M.ev (X ^ d) := by
    exact (congrArg M.ev hp).trans (by rw [C_mul', map_smul])
  rw [he, norm_smul, M.ev_norm, mul_one] at hnorm
  exact ⟨P.leadingCoeff, hnorm, he⟩

/-- The fixed q,d compactness implication of Lemma 4, starting from
the combined L² bound on the two Fourier tails. -/
theorem determinant_stability {q : ℕ} (hq : 0 < q) (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ f : E, M.OrbitData q d f →
      ∀ P : degreeLT ℂ (d * q + 1), dist f (M.ev P) < ε →
      ∃ c : ℂ, ‖c‖ = 1 ∧ dist f (c • M.ev (X ^ d)) < ρ := by
  by_contra! h
  obtain ⟨u,hu,huPos,hu0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose f hf P hp hbad using fun n => h (u n) (huPos n)
  obtain ⟨p,φ,hφ,hl⟩ := polynomial_limit_subsequence M.ev f (fun n => (hf n).1) P hu hu0 hp
  obtain ⟨c,hc,hp'⟩ := M.monomial_limit hq (fun n => hf (φ n)) hl
  rw [hp'] at hl
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp hl ρ hρ).exists
  exact not_lt_of_ge (hbad (φ n) c hc) hn

end RotationModel

/-! ### Passing from the two analytic approximation errors to a finite window -/

open scoped InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CommMonoid F]

/-- The Fourier and conjugation identities used in the two-tail argument.
The symbols e_n = ev(X^n) denote the nonnegative modes. These identities
separate the scalar-function model from the approximation estimates. -/
structure FourierRules (M : RotationModel F) where
  conj : F → F
  conj_iso : Isometry conj
  mul_adjoint : ∀ x y z : F, ⟪x * y, z⟫_ℂ = ⟪x, conj y * z⟫_ℂ
  conj_inverse : ∀ y : F, Isometry (fun x => y * x) → conj y * y = 1
  rot_zero : ∀ f, M.R 0 f = f
  orth : ∀ i j : ℕ, i ≠ j → ⟪M.ev (X ^ i), M.ev (X ^ j)⟫_ℂ = 0
  phase_iso : ∀ (β : ℂ), ‖β‖ = 1 → ∀ n : ℕ,
    Isometry (fun x : F => x * (β • M.ev (X ^ n)))

namespace FourierRules

variable {M : RotationModel F} (H : FourierRules M)
include H

/-- Polynomials shifted above a frequency n are orthogonal to that frequency. -/
theorem high_inner_mode {b n : ℕ} (hn : n < b) (P : ℂ[X]) :
    ⟪M.ev (X ^ b * P), M.ev (X ^ n)⟫_ℂ = 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, inner_add_left, hp, hq, add_zero]
  | monomial k c =>
    rw [X_pow_mul_monomial, ← C_mul_X_pow_eq_monomial, C_mul', map_smul,
      inner_smul_left, H.orth _ _ (by omega), mul_zero]

theorem high_inner_low {b : ℕ} (P : ℂ[X]) (Q : ℂ[X]) (hQ : Q ∈ degreeLT ℂ b) :
    ⟪M.ev (X ^ b * P), M.ev Q⟫_ℂ = 0 := by
  have hdeg := mem_degreeLT.mp hQ
  rw [Q.as_sum_support_C_mul_X_pow, map_sum, inner_sum]
  apply sum_eq_zero
  intro n hn
  have hnb : n < b := by
    by_contra! h
    exact (mem_support_iff.mp hn) (coeff_eq_zero_of_degree_lt
      (lt_of_lt_of_le hdeg (Nat.cast_le.mpr h)))
  rw [C_mul', map_smul, inner_smul_right, H.high_inner_mode hnb, mul_zero]

/-- If f is close to an analytic polynomial P and to a reflected analytic
polynomial V, truncate P to modes 0 through N. Pythagoras bounds the
discarded part by the distance from P to V. -/
theorem truncate_bound (N : ℕ) (f : F) (P Q : ℂ[X]) (β : ℂ) :
    ∃ p : degreeLT ℂ (N+1),
      dist f (M.ev p) ≤ dist f (M.ev P) +
        dist (M.ev P) (H.conj (M.ev Q) * (β • M.ev (X ^ N))) := by
  let B : ℂ[X] := X ^ (N+1)
  let p := P %ₘ B
  let r := P /ₘ B
  let V := H.conj (M.ev Q) * (β • M.ev (X ^ N))
  have hp : p ∈ degreeLT ℂ (N+1) := by
    rw [mem_degreeLT, ← degree_X_pow (R := ℂ)]
    exact degree_modByMonic_lt P (monic_X_pow _)
  have hsplit : M.ev P = M.ev (B * r) + M.ev p := by
    rw [add_comm, ← map_add]
    exact congrArg M.ev (modByMonic_add_div P (monic_X_pow _)).symm
  have horth : ⟪M.ev (B * r), M.ev p - V⟫_ℂ = 0 := by
    unfold V B
    rw [inner_sub_right, H.high_inner_low r p hp, ← H.mul_adjoint, ← M.ev_mul, mul_assoc,
      inner_smul_right, H.high_inner_mode (Nat.lt_succ_self _), mul_zero, sub_zero]
  have hnorm : ‖M.ev (B * r)‖ ≤ ‖M.ev (B * r) + (M.ev p - V)‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), pow_two, pow_two,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]
    exact le_add_of_nonneg_right (mul_self_nonneg _)
  refine ⟨⟨p,hp⟩, (dist_triangle f (M.ev P) (M.ev p)).trans (add_le_add_left ?_ _)⟩
  change dist (M.ev P) (M.ev p) ≤ dist (M.ev P) V
  rw [dist_eq_norm, dist_eq_norm, hsplit, add_sub_cancel_right, add_sub_assoc]
  exact hnorm

omit H [InnerProductSpace ℂ F] in
private theorem isometry_product (s : Finset ℕ) (G : ℕ → F)
    (hi : ∀ i ∈ s, Isometry (fun x => G i * x)) :
    Isometry (fun x => (∏ i ∈ s, G i) * x) := by
  induction s using Finset.induction_on with
  | empty => simpa using (isometry_id : Isometry (id : F → F))
  | @insert a s ha ih =>
    rw [prod_insert ha]
    simp only [mul_assoc]
    exact (hi a (mem_insert_self _ _)).comp (ih fun i h => hi i (mem_insert_of_mem h))

/-- The remaining factors in the orbit give the upper-tail test by
isometric reflection. No approximation of the phase is needed. -/
theorem reflected_error {q d : ℕ} (hq : 0 < q) {f : F} (hf : M.OrbitData q d f)
    (Q : ℂ[X]) :
    ∃ β : ℂ, dist f (H.conj (M.ev Q) * (β • M.ev (X ^ (d*q)))) =
      dist (∏ i ∈ (range q).erase 0, M.R i f) (M.ev Q) := by
  obtain ⟨_,hiso,β,hβ,hp⟩ := hf
  let g := ∏ i ∈ (range q).erase 0, M.R i f
  have hg : Isometry (fun x => g * x) :=
    isometry_product _ _ (fun i hi => hiso i (mem_range.mp (mem_erase.mp hi).2))
  have hg_f : g * f = β • M.ev (X ^ (d*q)) := by
    have he := prod_erase_mul (range q) (fun i => M.R i f) (mem_range.mpr hq)
    change g * M.R 0 f = _ at he
    rw [H.rot_zero] at he
    exact he.trans hp
  have hid : H.conj g * (β • M.ev (X ^ (d*q))) = f := by
    rw [← hg_f, ← mul_assoc, H.conj_inverse g hg, one_mul]
  refine ⟨β, ?_⟩
  have he := ((H.phase_iso β hβ (d*q)).comp H.conj_iso).dist_eq g (M.ev Q)
  simp only [Function.comp_apply, hid] at he
  exact he

/-- Determinant stability from analytic approximation of the determinant
and of the product of the other q−1 determinants. The approximating
polynomials have no prescribed degree. -/
theorem stability_of_two_approximations {q : ℕ} (hq : 0 < q) (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ η : ℝ, 0 < η ∧ ∀ f : F, M.OrbitData q d f →
      ∀ P Q : ℂ[X], dist f (M.ev P) < η →
      dist (∏ i ∈ (range q).erase 0, M.R i f) (M.ev Q) < η →
      ∃ c : ℂ, ‖c‖ = 1 ∧ dist f (c • M.ev (X ^ d)) < ρ := by
  obtain ⟨ε,hε,hstable⟩ := M.determinant_stability hq d hρ
  refine ⟨ε/3, div_pos hε (by norm_num), ?_⟩
  intro f hf P Q hP hQ
  obtain ⟨β,hβ⟩ := H.reflected_error hq hf Q
  obtain ⟨p,hp⟩ := H.truncate_bound (d*q) f P Q β
  refine hstable f hf p (hp.trans_lt ?_)
  refine (add_le_add_left (dist_triangle _ f _) _).trans_lt ?_
  rw [dist_comm (M.ev P) f, hβ]
  linarith

end FourierRules

end Shifts
