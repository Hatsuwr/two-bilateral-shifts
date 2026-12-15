import Shifts.B6OrbitCoordinates

noncomputable section
namespace Shifts
open Set MeasureTheory
open scoped InnerProductSpace

variable {Ω F I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Embed a scalar function into the direction of one fixed fibre vector. -/
def b6_tensorVector (v : F) (f : Lp ℂ 2 μ) : Lp F 2 μ :=
  (ContinuousLinearMap.toSpanSingleton ℂ v).compLp f

theorem b6_inner_tensorVector (v : F) (f : Lp ℂ 2 μ) (g : Lp F 2 μ) :
    ⟪b6_tensorVector v f, g⟫_ℂ = ⟪f, (innerSL ℂ v).compLp g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(ContinuousLinearMap.toSpanSingleton ℂ v).coeFn_compLp f,
    (innerSL ℂ v).coeFn_compLp g] with x hf hg
  change (b6_tensorVector v f) x = (f x) • v at hf
  rw [hf, hg, inner_smul_left, innerSL_apply, RCLike.inner_apply']

theorem b6_tensorVector_coord (v w : F) (f : Lp ℂ 2 μ) :
    (innerSL ℂ v).compLp (b6_tensorVector w f) = ⟪v,w⟫_ℂ • f := by
  apply Lp.ext
  filter_upwards [(ContinuousLinearMap.toSpanSingleton ℂ w).coeFn_compLp f,
    (innerSL ℂ v).coeFn_compLp (b6_tensorVector w f), Lp.coeFn_smul ⟪v,w⟫_ℂ f]
    with x hf hg hs
  change (b6_tensorVector w f) x = (f x) • w at hf
  rw [hg, hf, hs, innerSL_apply, inner_smul_right]
  exact mul_comm _ _

/-- Countable tensor basis of vector-valued L², with totality proved by
countably many scalar coordinate tests, not Fubini across a discrete factor. -/
def b6_vectorL2_basis [CompleteSpace F] [Countable J]
    (a : HilbertBasis I ℂ (Lp ℂ 2 μ)) (b : HilbertBasis J ℂ F) :
    HilbertBasis (I × J) ℂ (Lp F 2 μ) := by
  classical
  let v (p : I × J) := b6_tensorVector (b p.2) (a p.1)
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    rintro ⟨i,j⟩ ⟨k,l⟩
    change ⟪b6_tensorVector (b j) (a i), b6_tensorVector (b l) (a k)⟫_ℂ =
      if (i,j) = (k,l) then 1 else 0
    rw [b6_inner_tensorVector, b6_tensorVector_coord, inner_smul_right,
      (orthonormal_iff_ite.mp b.orthonormal), (orthonormal_iff_ite.mp a.orthonormal)]
    by_cases h₁ : i = k <;> by_cases h₂ : j = l <;> simp [h₁,h₂]
  refine HilbertBasis.mkOfOrthogonalEqBot hv ?_
  rw [eq_bot_iff]
  intro g hg
  have hzero (j : J) : (innerSL ℂ (b j)).compLp g = (0 : Lp ℂ 2 μ) := by
    apply a.repr.injective
    ext i
    rw [map_zero, lp.coeFn_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply]
    rw [← b6_inner_tensorVector]
    exact hg _ (Submodule.subset_span (mem_range_self (i,j)))
  have hAE (j : J) : ∀ᵐ x ∂μ, ⟪b j, g x⟫_ℂ = 0 := by
    filter_upwards [(innerSL ℂ (b j)).coeFn_compLp g, Lp.coeFn_zero ℂ 2 μ] with x hx h0
    rw [hzero, h0, innerSL_apply] at hx
    exact hx.symm
  rw [Submodule.mem_bot]
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr hAE, Lp.coeFn_zero F 2 μ] with x hx h0
  rw [h0]
  apply b.repr.injective
  ext j
  change b.repr (g x) j = b.repr 0 j
  rw [map_zero, lp.coeFn_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply, hx]

theorem b6_vectorL2_basis_apply [CompleteSpace F] [Countable J]
    (a : HilbertBasis I ℂ (Lp ℂ 2 μ)) (b : HilbertBasis J ℂ F) (i : I) (j : J) :
    b6_vectorL2_basis a b (i,j) = b6_tensorVector (b j) (a i) := by
  unfold b6_vectorL2_basis
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]

end Shifts
