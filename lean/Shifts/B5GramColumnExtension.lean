import Shifts.B5PointwiseProjectionColumns
import Mathlib.Analysis.NormedSpace.OperatorNorm.Completeness

noncomputable section
namespace Shifts
open Set
open scoped InnerProductSpace

/-- Projection-type Gram identities imply a contraction on the entire
complex finite span, with no separate rational approximation. -/
theorem b5_gram_column_contracts {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {ι : Type*} [DecidableEq ι] (b p : ι → F)
    (hp : ∀ i j, ⟪p i, p j⟫_ℂ = ⟪b i, p j⟫_ℂ) (c : ι →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ p c‖ ≤ ‖Finsupp.linearCombination ℂ b c‖ := by
  classical
  let u := Finsupp.linearCombination ℂ b c
  let v := Finsupp.linearCombination ℂ p c
  have hinner : ⟪v,v⟫_ℂ = ⟪u,v⟫_ℂ := by
    simp only [u, v, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, hp]
  have hv : ‖v‖ ^ 2 ≤ ‖u‖ * ‖v‖ := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hinner]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  change ‖v‖ ≤ ‖u‖
  by_contra! hlt
  have hvpos : 0 < ‖v‖ := (norm_nonneg _).trans_lt hlt
  nlinarith [mul_pos hvpos (sub_pos.mpr hlt)]

/-- Extend bounded columns on a Hilbert basis to a genuine
complex-linear contraction. This is a pointwise theorem. -/
theorem b5_columns_extend_of_bound {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] {ι : Type*}
    (b : HilbertBasis ι ℂ F) (p : ι → F)
    (hp : ∀ c : ι →₀ ℂ, ‖Finsupp.linearCombination ℂ p c‖ ≤ ‖Finsupp.linearCombination ℂ b c‖) :
    ∃ P : F →L[ℂ] F, ‖P‖ ≤ 1 ∧ ∀ j, P (b j) = p j := by
  classical
  let A := Finsupp.linearCombination ℂ b
  let B := Finsupp.linearCombination ℂ p
  let e := LinearEquiv.ofInjective A b.orthonormal.linearIndependent.finsuppLinearCombination_injective
  let L := B.comp e.symm.toLinearMap
  have hL (x : LinearMap.range A) : ‖L x‖ ≤ 1 * ‖x‖ := by
    obtain ⟨c, rfl⟩ := e.surjective x
    change ‖B (e.symm (e c))‖ ≤ 1 * ‖A c‖
    rw [e.symm_apply_apply, one_mul]
    exact hp c
  let Lc := L.mkContinuous 1 hL
  let I := (LinearMap.range A).subtypeₗᵢ.toContinuousLinearMap
  have hd : DenseRange I := by
    have h : Set.range I = (LinearMap.range A : Set F) := Subtype.range_coe
    rw [DenseRange, h, Finsupp.range_linearCombination]
    exact dense_iff_closure_eq.mpr (by
      rw [← Submodule.topologicalClosure_coe, b.dense_span]
      rfl)
  have hI : IsUniformInducing I := (LinearMap.range A).subtypeₗᵢ.isometry.isUniformInducing
  let P := Lc.extend I hd hI
  refine ⟨P, ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound P zero_le_one
    intro y
    refine hd.induction_on (p := fun w => ‖P w‖ ≤ 1 * ‖w‖) y ?_ ?_
    · exact isClosed_le (P.continuous.norm) (continuous_const.mul continuous_norm)
    · intro x
      change ‖Lc.extend I hd hI (I x)‖ ≤ 1 * ‖x‖
      rw [ContinuousLinearMap.extend_eq]
      exact hL x
  · intro j
    let d := Finsupp.single j (1 : ℂ)
    have hA : I (e d) = b j := by
      change Finsupp.linearCombination ℂ b d = b j
      simp [d, Finsupp.linearCombination_single]
    rw [← hA]
    change Lc.extend I hd hI (I (e d)) = p j
    rw [ContinuousLinearMap.extend_eq]
    change B (e.symm (e d)) = p j
    rw [e.symm_apply_apply]
    simp [B, d, Finsupp.linearCombination_single]

theorem b5_gram_columns_extend {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] {ι : Type*}
    (b : HilbertBasis ι ℂ F) (p : ι → F)
    (hp : ∀ i j, ⟪p i, p j⟫_ℂ = ⟪b i, p j⟫_ℂ) :
    ∃ P : F →L[ℂ] F, ‖P‖ ≤ 1 ∧ ∀ j, P (b j) = p j := by
  classical
  exact b5_columns_extend_of_bound b p (b5_gram_column_contracts b p hp)

end Shifts
