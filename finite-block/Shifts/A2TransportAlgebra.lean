import Shifts.A2NonUnitalEventuallyRestricted

noncomputable section
set_option maxHeartbeats 2200000
namespace Shifts.A2TransportAlgebra

variable {K H : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Conjugating bounded operators by the exact isometric coordinates
preserves nonunital algebra operations and operator norm. -/
def conj (e : K ≃ₗᵢ[ℂ] H) : (K →L[ℂ] K) →ₙₐ[ℂ] (H →L[ℂ] H) where
  toFun A := e.toLinearIsometry.toContinuousLinearMap.comp
    (A.comp e.symm.toLinearIsometry.toContinuousLinearMap)
  map_zero' := by ext x; simp
  map_add' A B := by ext x; simp
  map_mul' A B := by
    apply ContinuousLinearMap.ext
    intro x
    change e (A (B (e.symm x))) = e (A (e.symm (e (B (e.symm x)))))
    rw [LinearIsometryEquiv.symm_apply_apply]
  map_smul' c A := by ext x; simp

@[simp] theorem conj_apply (e : K ≃ₗᵢ[ℂ] H) (A : K →L[ℂ] K) (x : K) :
    conj e A (e x) = e (A x) := by
  change e (A (e.symm (e x))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

theorem conj_norm (e : K ≃ₗᵢ[ℂ] H) (A : K →L[ℂ] K) : ‖conj e A‖ = ‖A‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A)
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    simpa only [conj_apply,e.norm_map] using A.le_opNorm x
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (conj e A))
    intro x
    simpa only [conj_apply,e.norm_map] using (conj e A).le_opNorm (e x)

theorem conj_injective (e : K ≃ₗᵢ[ℂ] H) : Function.Injective (conj e) := by
  intro A B h
  apply ContinuousLinearMap.ext
  intro x
  apply e.injective
  simpa only [conj_apply] using DFunLike.congr_fun h (e x)

/-- A linear isometric embedding is an onto isometry after restricting
its codomain to its range. -/
def ontoRange (j : K →ₗᵢ[ℂ] H) : K ≃ₗᵢ[ℂ] LinearMap.range j.toLinearMap :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := j.toLinearMap.codRestrict _ (fun x => ⟨x,rfl⟩)
      norm_map' := j.norm_map }
    (by rintro ⟨y,x,rfl⟩; exact ⟨x,rfl⟩)

@[simp] theorem ontoRange_coe (j : K →ₗᵢ[ℂ] H) (x : K) : (ontoRange j x : H) = j x := rfl

end Shifts.A2TransportAlgebra

#print axioms Shifts.A2TransportAlgebra.conj
#print axioms Shifts.A2TransportAlgebra.conj_norm
#print axioms Shifts.A2TransportAlgebra.conj_injective
#print axioms Shifts.A2TransportAlgebra.ontoRange
