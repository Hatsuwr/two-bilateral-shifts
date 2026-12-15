import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Subspace

noncomputable section
namespace A3DescendantEnergy
open scoped InnerProductSpace

variable {E H ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Fintype ι]

/-- Orthogonal descendant copies give the Bessel estimate for their
adjoint restrictions; no independence or distribution is assumed. -/
theorem adjoint_energy (U : ι → E →ₗᵢ[ℂ] H)
    (hU : OrthogonalFamily ℂ (fun _ : ι => E) U) (x : H) :
    ∑ i, ‖ContinuousLinearMap.adjoint (U i).toContinuousLinearMap x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  let a (i : ι) := ContinuousLinearMap.adjoint (U i).toContinuousLinearMap x
  let z := ∑ i, U i (a i)
  have hz : ‖z‖ ^ 2 = ∑ i, ‖a i‖ ^ 2 := hU.norm_sum a Finset.univ
  have hs : ⟪z,x⟫_ℂ = ∑ i, ((‖a i‖ : ℝ) : ℂ) ^ 2 := by
    unfold z
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    change ⟪(U i).toContinuousLinearMap (a i),x⟫_ℂ = _
    rw [← ContinuousLinearMap.adjoint_inner_right]
    exact inner_self_eq_norm_sq_to_K (a i)
  have hh : ‖z‖ ^ 2 ≤ ‖z‖ * ‖x‖ := by
    have h := re_inner_le_norm (𝕜 := ℂ) z x
    rw [hs] at h
    rw [hz]
    simpa [← Complex.ofReal_pow] using h
  have hzle : ‖z‖ ≤ ‖x‖ := by
    by_cases h : ‖z‖ ≤ ‖x‖
    · exact h
    · have hlt : ‖x‖ < ‖z‖ := lt_of_not_ge h
      have hpos : 0 < ‖z‖ := (norm_nonneg x).trans_lt hlt
      nlinarith [mul_pos hpos (sub_pos.mpr hlt)]
  change (∑ i, ‖a i‖ ^ 2) ≤ ‖x‖ ^ 2
  rw [← hz]
  exact pow_le_pow_left₀ (norm_nonneg _) hzle 2

theorem adjoint_sum_eq (U : ι → E →ₗᵢ[ℂ] H)
    (hU : OrthogonalFamily ℂ (fun _ : ι => E) U) (v : ι → E) (i : ι) :
    ContinuousLinearMap.adjoint (U i).toContinuousLinearMap (∑ j, U j (v j)) = v i := by
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact hU.inner_right_fintype v i x

/-- Scaled pullbacks fix the replicated centre and the total deviation
energy is bounded by the original deviation multiplied by the scale. -/
theorem scaled_descendant_deviations (U : ι → E →ₗᵢ[ℂ] H)
    (hU : OrthogonalFamily ℂ (fun _ : ι => E) U) (c : ℂ) (hc : c ≠ 0) (x : H) (v : E) :
    (∑ i, ‖c⁻¹ • ContinuousLinearMap.adjoint (U i).toContinuousLinearMap x - v‖ ^ 2) ≤
      ‖c⁻¹‖ ^ 2 * ‖x - c • ∑ i, U i v‖ ^ 2 := by
  let center := c • ∑ i, U i v
  have he (i : ι) :
      c⁻¹ • ContinuousLinearMap.adjoint (U i).toContinuousLinearMap x - v =
        c⁻¹ • ContinuousLinearMap.adjoint (U i).toContinuousLinearMap (x-center) := by
    rw [map_sub,smul_sub]
    have hi : c⁻¹ • ContinuousLinearMap.adjoint (U i).toContinuousLinearMap center = v := by
      rw [show center = c • ∑ i, U i v from rfl, map_smul, adjoint_sum_eq U hU,
        smul_smul,inv_mul_cancel₀ hc,one_smul]
    rw [hi]
  simp_rw [he,norm_smul,mul_pow,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (adjoint_energy U hU (x-center)) (sq_nonneg _)

end A3DescendantEnergy

#print axioms A3DescendantEnergy.adjoint_energy
#print axioms A3DescendantEnergy.adjoint_sum_eq
#print axioms A3DescendantEnergy.scaled_descendant_deviations
