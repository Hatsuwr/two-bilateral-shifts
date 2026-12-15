import Mathlib.Analysis.NormedSpace.OperatorNorm.Completeness
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Basic

noncomputable section
namespace Shifts.A2DenseExtension
open scoped InnerProductSpace

variable {H K : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private theorem denseRange_subtypeL (D : Submodule ℂ H) (hD : Dense (D : Set H)) :
    DenseRange D.subtypeL := by
  simpa [DenseRange, Subtype.range_coe] using hD

private theorem subtypeL_uniform (D : Submodule ℂ H) :
    IsUniformInducing D.subtypeL :=
  (show Isometry D.subtypeL from fun _ _ => rfl).isUniformInducing

private theorem close_over_dense (D : Submodule ℂ H) (hD : Dense (D : Set H))
    {s : Set H} (hs : IsClosed s) (h : (D : Set H) ⊆ s) (y : H) : y ∈ s :=
  closure_minimal h hs (hD y)

/-- Bounded continuous linear extension of a linear map `A₀ : D →ₗ[ℂ] H` from a dense
submodule `D ≤ H` to all of `H`. -/
def denseExtend (D : Submodule ℂ H) (hD : Dense (D : Set H))
    (A₀ : D →ₗ[ℂ] H) (M : ℝ) (hbound : ∀ x : D, ‖A₀ x‖ ≤ M * ‖x‖) :
    H →L[ℂ] H :=
  (A₀.mkContinuous M hbound).extend D.subtypeL
    (denseRange_subtypeL D hD) (subtypeL_uniform D)

theorem denseExtend_apply (D : Submodule ℂ H) (hD : Dense (D : Set H))
    (A₀ : D →ₗ[ℂ] H) (M : ℝ) (hbound : ∀ x : D, ‖A₀ x‖ ≤ M * ‖x‖) (x : D) :
    denseExtend D hD A₀ M hbound x = A₀ x := by
  simpa [denseExtend] using
    ContinuousLinearMap.extend_eq (A₀.mkContinuous M hbound) D.subtypeL
      (denseRange_subtypeL D hD) (subtypeL_uniform D) x

theorem denseExtend_opNorm_le (D : Submodule ℂ H) (hD : Dense (D : Set H))
    (A₀ : D →ₗ[ℂ] H) (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ x : D, ‖A₀ x‖ ≤ M * ‖x‖) :
    ‖denseExtend D hD A₀ M hbound‖ ≤ M := by
  let A := denseExtend D hD A₀ M hbound
  apply ContinuousLinearMap.opNorm_le_bound A hM
  intro y
  have hclosed : IsClosed {z : H | ‖A z‖ ≤ M * ‖z‖} :=
    isClosed_le A.continuous.norm (continuous_const.mul continuous_norm)
  refine close_over_dense D hD hclosed ?_ y
  intro z hz
  change ‖A z‖ ≤ M * ‖z‖
  rw [show A z = A₀ ⟨z, hz⟩ from denseExtend_apply D hD A₀ M hbound ⟨z, hz⟩]
  exact hbound ⟨z, hz⟩

theorem eq_of_eqOn_dense (D : Submodule ℂ H) (hD : Dense (D : Set H))
    {A₁ A₂ : H →L[ℂ] H} (heq : ∀ x : D, A₁ x = A₂ x) :
    A₁ = A₂ := by
  ext y
  exact close_over_dense D hD (isClosed_eq A₁.continuous A₂.continuous)
    (fun z hz => heq ⟨z, hz⟩) y

theorem denseExtend_unique (D : Submodule ℂ H) (hD : Dense (D : Set H))
    (A₀ : D →ₗ[ℂ] H) (M : ℝ) (hbound : ∀ x : D, ‖A₀ x‖ ≤ M * ‖x‖)
    {A' : H →L[ℂ] H} (hA' : ∀ x : D, A' x = A₀ x) :
    A' = denseExtend D hD A₀ M hbound :=
  eq_of_eqOn_dense D hD fun x =>
    (hA' x).trans (denseExtend_apply D hD A₀ M hbound x).symm

/-- Forward stage intertwining for the dense extension when `J k ∈ D`. -/
theorem denseExtend_intertwines_of_mem (D : Submodule ℂ H) (hD : Dense (D : Set H))
    (A₀ : D →ₗ[ℂ] H) (M : ℝ) (hbound : ∀ x : D, ‖A₀ x‖ ≤ M * ‖x‖)
    (J : K →ₗᵢ[ℂ] H) (B : K →L[ℂ] K) (k : K)
    (hJk : J k ∈ D) (hA₀ : A₀ ⟨J k, hJk⟩ = J (B k)) :
    denseExtend D hD A₀ M hbound (J k) = J (B k) := by
  rw [show denseExtend D hD A₀ M hbound (J k) = A₀ ⟨J k, hJk⟩ from
    denseExtend_apply D hD A₀ M hbound ⟨J k, hJk⟩, hA₀]

/-- Adjoint intertwining on all of `H` from the stage pairing identity on a dense
submodule `D`. -/
theorem adjoint_intertwines_of_dense_pairing (D : Submodule ℂ H) (hD : Dense (D : Set H))
    (A : H →L[ℂ] H) (J : K →ₗᵢ[ℂ] H) (B : K →L[ℂ] K) (k : K)
    (hpair : ∀ x : D, ⟪J k, A x⟫_ℂ = ⟪J (B.adjoint k), (x : H)⟫_ℂ) :
    A.adjoint (J k) = J (B.adjoint k) := by
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left]
  have hclosed : IsClosed {z : H | ⟪J k, A z⟫_ℂ = ⟪J (B.adjoint k), z⟫_ℂ} :=
    isClosed_eq (continuous_const.inner A.continuous) (continuous_const.inner continuous_id)
  exact close_over_dense D hD hclosed (fun z hz => hpair ⟨z, hz⟩) y

/-- Adjoint intertwining stated directly in terms of `A₀` on `D`. -/
theorem denseExtend_adjoint_intertwines (D : Submodule ℂ H) (hD : Dense (D : Set H))
    (A₀ : D →ₗ[ℂ] H) (M : ℝ) (hbound : ∀ x : D, ‖A₀ x‖ ≤ M * ‖x‖)
    (J : K →ₗᵢ[ℂ] H) (B : K →L[ℂ] K) (k : K)
    (hpair₀ : ∀ x : D, ⟪J k, A₀ x⟫_ℂ = ⟪J (B.adjoint k), (x : H)⟫_ℂ) :
    (denseExtend D hD A₀ M hbound).adjoint (J k) = J (B.adjoint k) :=
  adjoint_intertwines_of_dense_pairing D hD (denseExtend D hD A₀ M hbound) J B k fun x => by
    rw [denseExtend_apply D hD A₀ M hbound x]
    exact hpair₀ x

/-- Bundled reducing-subspace bridge on `H` from dense stage data `A₀` on `D`. -/
theorem denseExtend_reducing_bridge (D : Submodule ℂ H) (hD : Dense (D : Set H))
    (A₀ : D →ₗ[ℂ] H) (M : ℝ) (hbound : ∀ x : D, ‖A₀ x‖ ≤ M * ‖x‖)
    (J : K →ₗᵢ[ℂ] H) (B : K →L[ℂ] K)
    (hJmem : ∀ k : K, J k ∈ D)
    (hforward : ∀ k : K, A₀ ⟨J k, hJmem k⟩ = J (B k))
    (hpair₀ : ∀ (k : K) (x : D), ⟪J k, A₀ x⟫_ℂ = ⟪J (B.adjoint k), (x : H)⟫_ℂ) :
    (∀ k : K, denseExtend D hD A₀ M hbound (J k) = J (B k)) ∧
    (∀ k : K, (denseExtend D hD A₀ M hbound).adjoint (J k) = J (B.adjoint k)) :=
  ⟨fun k => denseExtend_intertwines_of_mem D hD A₀ M hbound J B k (hJmem k) (hforward k),
   fun k => denseExtend_adjoint_intertwines D hD A₀ M hbound J B k (hpair₀ k)⟩

end Shifts.A2DenseExtension

#print axioms Shifts.A2DenseExtension.denseExtend_apply
#print axioms Shifts.A2DenseExtension.denseExtend_opNorm_le
#print axioms Shifts.A2DenseExtension.eq_of_eqOn_dense
#print axioms Shifts.A2DenseExtension.denseExtend_unique
#print axioms Shifts.A2DenseExtension.denseExtend_intertwines_of_mem
#print axioms Shifts.A2DenseExtension.adjoint_intertwines_of_dense_pairing
#print axioms Shifts.A2DenseExtension.denseExtend_adjoint_intertwines
#print axioms Shifts.A2DenseExtension.denseExtend_reducing_bridge
