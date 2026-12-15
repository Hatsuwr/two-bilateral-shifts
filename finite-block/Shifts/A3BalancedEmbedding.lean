import Shifts.A3CopyGlue

noncomputable section
namespace A3DescendantEnergy
open scoped InnerProductSpace

variable {E H ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Fintype ι]

/-- The normalized diagonal of orthogonal copies is an isometric embedding,
rather than an extra assumed construction. -/
def balancedEmbed (U : ι → E →ₗᵢ[ℂ] H)
    (hU : OrthogonalFamily ℂ (fun _ : ι => E) U)
    (c : ℂ) (hc : ‖c‖ ^ 2 * (Fintype.card ι : ℝ) = 1) : E →ₗᵢ[ℂ] H where
  toLinearMap := c • ∑ i, (U i).toLinearMap
  norm_map' x := by
    have hn : ‖c • ∑ i, U i x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_smul, mul_pow, hU.norm_sum (fun _ => x) Finset.univ]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← mul_assoc, hc, one_mul]
    change ‖(c • ∑ i, (U i).toLinearMap) x‖ = ‖x‖
    rw [LinearMap.smul_apply, LinearMap.sum_apply]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hn

@[simp] theorem balancedEmbed_apply (U : ι → E →ₗᵢ[ℂ] H)
    (hU : OrthogonalFamily ℂ (fun _ : ι => E) U)
    (c : ℂ) (hc : ‖c‖ ^ 2 * (Fintype.card ι : ℝ) = 1) (x : E) :
    balancedEmbed U hU c hc x = c • ∑ i, U i x := by
  change (c • ∑ i, (U i).toLinearMap) x = _
  rw [LinearMap.smul_apply, LinearMap.sum_apply]
  rfl

theorem leaf_adjoint_balancedEmbed (U : ι → E →ₗᵢ[ℂ] H)
    (hU : OrthogonalFamily ℂ (fun _ : ι => E) U)
    (c : ℂ) (hc : ‖c‖ ^ 2 * (Fintype.card ι : ℝ) = 1) (x : E) (i : ι) :
    ContinuousLinearMap.adjoint (U i).toContinuousLinearMap (balancedEmbed U hU c hc x) = c • x := by
  rw [balancedEmbed_apply, map_smul, adjoint_sum_eq U hU]

theorem copyBlock_adjoint (U : ι → E →ₗᵢ[ℂ] H) (B : ι → E →L[ℂ] E) :
    ContinuousLinearMap.adjoint (copyBlock U B) =
      copyBlock U (fun i => ContinuousLinearMap.adjoint (B i)) := by
  unfold copyBlock
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_assoc]

theorem copyBlock_balancedEmbed_intertwines (U : ι → E →ₗᵢ[ℂ] H)
    (hU : OrthogonalFamily ℂ (fun _ : ι => E) U)
    (c : ℂ) (hc : ‖c‖ ^ 2 * (Fintype.card ι : ℝ) = 1)
    (B : E →L[ℂ] E) (x : E) :
    copyBlock U (fun _ => B) (balancedEmbed U hU c hc x) = balancedEmbed U hU c hc (B x) := by
  rw [copyBlock_apply]
  simp only [leaf_adjoint_balancedEmbed U hU c hc, map_smul]
  rw [balancedEmbed_apply, Finset.smul_sum]

theorem copyBlock_balancedEmbed_adjoint_intertwines (U : ι → E →ₗᵢ[ℂ] H)
    (hU : OrthogonalFamily ℂ (fun _ : ι => E) U)
    (c : ℂ) (hc : ‖c‖ ^ 2 * (Fintype.card ι : ℝ) = 1)
    (B : E →L[ℂ] E) (x : E) :
    ContinuousLinearMap.adjoint (copyBlock U (fun _ => B)) (balancedEmbed U hU c hc x) =
      balancedEmbed U hU c hc (ContinuousLinearMap.adjoint B x) := by
  rw [copyBlock_adjoint]
  exact copyBlock_balancedEmbed_intertwines U hU c hc _ x

def balancedScalar (ι : Type*) [Fintype ι] : ℂ :=
  ((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℝ)

/-- Standard scalar for balanced copies, including the two-primary-copy stage. -/
theorem balancedScalar_norm [Nonempty ι] :
    ‖balancedScalar ι‖ ^ 2 * (Fintype.card ι : ℝ) = 1 := by
  have hN : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold balancedScalar
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    inv_pow, Real.sq_sqrt hN.le, inv_mul_cancel₀ hN.ne']

theorem balancedScalar_inverse_norm :
    ‖(balancedScalar ι)⁻¹‖ ^ 2 = (Fintype.card ι : ℝ) := by
  unfold balancedScalar
  rw [← Complex.ofReal_inv, inv_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]

theorem leaf_adjoint_canonical_balanced_norm [Nonempty ι]
    (U : ι → E →ₗᵢ[ℂ] H) (hU : OrthogonalFamily ℂ (fun _ : ι => E) U) (x : E) (i : ι) :
    ‖ContinuousLinearMap.adjoint (U i).toContinuousLinearMap
        (balancedEmbed U hU (balancedScalar ι) balancedScalar_norm x)‖ =
      ‖x‖ / Real.sqrt (Fintype.card ι : ℝ) := by
  rw [leaf_adjoint_balancedEmbed, norm_smul, balancedScalar, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), div_eq_mul_inv, mul_comm]

end A3DescendantEnergy

#print axioms A3DescendantEnergy.balancedEmbed
#print axioms A3DescendantEnergy.leaf_adjoint_balancedEmbed
#print axioms A3DescendantEnergy.copyBlock_adjoint
#print axioms A3DescendantEnergy.copyBlock_balancedEmbed_intertwines
#print axioms A3DescendantEnergy.copyBlock_balancedEmbed_adjoint_intertwines

#print axioms A3DescendantEnergy.balancedScalar_norm
#print axioms A3DescendantEnergy.balancedScalar_inverse_norm
#print axioms A3DescendantEnergy.leaf_adjoint_canonical_balanced_norm
