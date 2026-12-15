import Shifts.UnitaryAlgebra
import Shifts.Density

/-! Preservation of the strong-density assertion when the inverse is adjoined. -/

noncomputable section
namespace Shifts.Transport
open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {J : E ≃ₗᵢ[ℂ] F} {S T : E ≃ₗᵢ[ℂ] E} {U V : F ≃ₗᵢ[ℂ] F}

def pull (J : E ≃ₗᵢ[ℂ] F) (B : Subalgebra ℂ (F →L[ℂ] F)) :
    Subalgebra ℂ (E →L[ℂ] E) where
  carrier := {A | push J A ∈ B}
  zero_mem' := by change push J 0 ∈ B; rw [map_zero]; exact B.zero_mem
  one_mem' := by
    have h : push J 1 = 1 := by
      ext y
      obtain ⟨x, rfl⟩ := J.surjective y
      rw [at_image]
      rfl
    change push J 1 ∈ B
    rw [h]
    exact B.one_mem
  algebraMap_mem' a := by
    have h : push J (algebraMap ℂ (E →L[ℂ] E) a) = algebraMap ℂ (F →L[ℂ] F) a := by
      ext y
      obtain ⟨x, rfl⟩ := J.surjective y
      rw [at_image, ContinuousLinearMap.algebraMap_apply, map_smul,
        ContinuousLinearMap.algebraMap_apply]
    change push J _ ∈ B
    rw [h]
    exact B.algebraMap_mem a
  add_mem' := by
    intro A C ha hc
    change push J (A+C) ∈ B
    rw [map_add]
    exact B.add_mem ha hc
  mul_mem' := by
    intro A C ha hc
    have h : push J (A * C) = push J A * push J C := by
      ext y
      obtain ⟨x, rfl⟩ := J.surjective y
      rw [at_image, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply,
        at_image, at_image]
    change push J (A*C) ∈ B
    rw [h]
    exact B.mul_mem ha hc

theorem dense [CompleteSpace E] [CompleteSpace F]
    (hs : ∀ x, J (S x) = U (J x)) (ht : ∀ x, J (T x) = V (J x))
    (h : ∀ A : Subalgebra ℂ (E →L[ℂ] E), op S ∈ A → op T ∈ A →
      ContinuousLinearMap.adjoint (op S) ∈ A → sotClosure (A : Set (E →L[ℂ] E)) = univ)
    (B : Subalgebra ℂ (F →L[ℂ] F)) (hu : op U ∈ B) (hv : op V ∈ B)
    (hi : ContinuousLinearMap.adjoint (op U) ∈ B) : sotClosure (B : Set (F →L[ℂ] F)) = univ := by
  have h1 : op S ∈ pull J B := by
    change push J (op S) ∈ B
    rwa [push_op hs]
  have h2 : op T ∈ pull J B := by
    change push J (op T) ∈ B
    rwa [push_op ht]
  have h3 : ContinuousLinearMap.adjoint (op S) ∈ pull J B := by
    rw [adjoint_op] at hi ⊢
    change push J (op S.symm) ∈ B
    rwa [push_op (inverse hs)]
  have hall := h (pull J B) h1 h2 h3
  rw [← wot_eq_sot] at hall ⊢
  have hm : MapsTo (push J) (pull J B : Set (E →L[ℂ] E)) (B : Set (F →L[ℂ] F)) := fun _ ha => ha
  apply Set.eq_univ_of_forall
  intro D
  obtain ⟨A, rfl⟩ := (push J).surjective D
  exact weak hm (show A ∈ wotClosure (pull J B : Set (E →L[ℂ] E)) by rw [hall]; exact mem_univ _)

end Shifts.Transport
