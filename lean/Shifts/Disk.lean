import Shifts.BlaschkeBound
import Mathlib.Analysis.Normed.Ring.Units

/-! Constructing a unitary disk factor in the closed polynomial algebra.
The real parameter is selected strictly between zero and one. -/
noncomputable section
namespace Shifts
open Filter Set
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The numerator and denominator of a real disk factor have equal norms
on each vector. Both are onto, using the geometric series twice. -/
theorem disk_unitary (U : E ≃ₗᵢ[ℂ] E) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    ∃ V : E ≃ₗᵢ[ℂ] E, op V * (1 - (t : ℂ) • op U) = (t : ℂ) • (1 : E →L[ℂ] E) - op U ∧
      op V ∈ (Algebra.adjoin ℂ ({op U} : Set (E →L[ℂ] E))).topologicalClosure := by
  let A := (t : ℂ) • (1 : E →L[ℂ] E) - op U
  have hsmall (Z : E ≃ₗᵢ[ℂ] E) : ‖(t : ℂ) • op Z‖ < 1 := by
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ ht.le ?_) ht'
    intro x
    change ‖(t : ℂ) • Z x‖ ≤ t * ‖x‖
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, Z.norm_map]
  let L := fun Z => Units.oneSub _ (hsmall Z)
  have honto (Z : E ≃ₗᵢ[ℂ] E) (y : E) : ∃ x, (L Z).val x = y := by
    refine ⟨((L Z)⁻¹).val y, ?_⟩
    change ((L Z).val * ((L Z)⁻¹).val) y = y
    rw [Units.mul_inv]; rfl
  have hon : Function.Surjective A := by
    intro y
    obtain ⟨x,hx⟩ := honto U.symm (-U.symm y)
    change x - (t : ℂ) • U.symm x = -U.symm y at hx
    have hh := congrArg U hx
    rw [map_sub, map_smul, map_neg, U.apply_symm_apply, U.apply_symm_apply] at hh
    exact ⟨x, show (t : ℂ) • x - U x = y by rw [← neg_sub, hh, neg_neg]⟩
  let V : E →L[ℂ] E := A * ((L U)⁻¹).val
  have heq : V * (L U).val = A := by
    unfold V
    rw [mul_assoc, Units.inv_mul, mul_one]
  have hv (x : E) : V ((L U).val x) = A x :=
    congrArg (fun B : E →L[ℂ] E => B x) heq
  have hi : ∀ x, ‖V x‖ = ‖x‖ := by
    intro x
    obtain ⟨y,rfl⟩ := honto U x
    rw [hv]
    change ‖(t : ℂ) • y - U y‖ = ‖y - (t : ℂ) • U y‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sub_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, norm_smul, norm_smul, U.norm_map]
    ring
  let J : E →ₗᵢ[ℂ] E := ⟨V.toLinearMap, hi⟩
  have hj : Function.Surjective J := by
    intro y
    obtain ⟨x,rfl⟩ := hon y
    exact ⟨(L U).val x, hv x⟩
  refine ⟨LinearIsometryEquiv.ofSurjective J hj, heq, ?_⟩
  let B := Algebra.adjoin ℂ ({op U} : Set (E →L[ℂ] E))
  have hu : op U ∈ B := Algebra.subset_adjoin (mem_singleton _)
  have ha : A ∈ B := B.sub_mem (B.smul_mem B.one_mem _) hu
  apply B.topologicalClosure.mul_mem (B.le_topologicalClosure ha)
    (show ((L U)⁻¹).val ∈ B.topologicalClosure from ?_)
  have hs := (summable_geometric_of_norm_lt_one (hsmall U)).hasSum
  apply B.isClosed_topologicalClosure.mem_of_tendsto hs
  exact Eventually.of_forall fun s =>
    B.le_topologicalClosure (B.sum_mem fun i _ => B.pow_mem (B.smul_mem hu _) i)

theorem exists_small_blaschke {S U : E ≃ₗᵢ[ℂ] E} {e : E} {q d : ℕ} {c : ℂ}
    (he : FourierGenerator S e) (hu : ‖e‖ = 1)
    (h : ∀ x, (U ^ q) x = c • (S ^ d) x) (hd : 0 < d)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∃ V : E ≃ₗᵢ[ℂ] E,
      op V * (1 - (t : ℂ) • op U) = (t : ℂ) • (1 : E →L[ℂ] E) - op U ∧
      op V ∈ (Algebra.adjoin ℂ ({op U} : Set (E →L[ℂ] E))).topologicalClosure ∧
      multiplierSeminorm S e (op V - 1) < ε ∧
      multiplierSeminorm S e (op V.symm - 1) < ε := by
  obtain ⟨δ, hδ, hs⟩ := blaschke_small_eps he hu h hd hε
  obtain ⟨t, ht, ht'⟩ := exists_between (max_lt (show (0:ℝ) < 1 from zero_lt_one)
    (show 1-δ < 1 by linarith))
  obtain ⟨ht0, htδ⟩ := max_lt_iff.mp ht
  obtain ⟨V, hv, hm⟩ := disk_unitary U ht0 ht'
  refine ⟨t, ht0, ht', V, hv, hm, hs t ?_ V hv⟩
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_neg (sub_neg.mpr ht')]
  linarith

end Shifts
