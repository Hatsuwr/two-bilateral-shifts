import Shifts.UnitaryDescent
import Shifts.B3Witness

/-! Conjugating the forward algebra and its actual weak operator closure. -/

noncomputable section
namespace Shifts.Transport
open Set
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {J : E ≃ₗᵢ[ℂ] F} {S T : E ≃ₗᵢ[ℂ] E} {U V : F ≃ₗᵢ[ℂ] F} {n : ℕ}

def push (J : E ≃ₗᵢ[ℂ] F) : (E →L[ℂ] E) ≃L[ℂ] (F →L[ℂ] F) :=
  J.toContinuousLinearEquiv.arrowCongr J.toContinuousLinearEquiv

theorem at_image (J : E ≃ₗᵢ[ℂ] F) (A : E →L[ℂ] E) (x : E) :
    push J A (J x) = J (A x) := by
  change J (A (J.symm (J x))) = _
  rw [J.symm_apply_apply]

theorem push_op (hs : ∀ x, J (S x) = U (J x)) : push J (op S) = op U := by
  ext y
  obtain ⟨x, rfl⟩ := J.surjective y
  rw [at_image]
  exact hs x

theorem isometry_push (J : E ≃ₗᵢ[ℂ] F) : Isometry (push J) := by
  apply Isometry.of_dist_eq
  intro A B
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro y
    obtain ⟨x, rfl⟩ := J.surjective y
    rw [at_image, J.norm_map, J.norm_map]
    exact ContinuousLinearMap.le_opNorm _ _
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    simpa only [at_image, J.norm_map] using (push J (A-B)).le_opNorm (J x)

theorem algebra (hs : ∀ x, J (S x) = U (J x)) (ht : ∀ x, J (T x) = V (J x)) :
    MapsTo (push J) (pairAlg S T : Set _) (pairAlg U V : Set _) := by
  intro A hA
  change push J A ∈ pairAlg U V
  change A ∈ Algebra.adjoin ℂ ({op S, op T} : Set _) at hA
  induction hA using Algebra.adjoin_induction with
  | mem A h =>
    apply Algebra.subset_adjoin
    rcases mem_insert_iff.mp h with rfl | h
    · rw [push_op hs]
      exact mem_insert _ _
    · rw [mem_singleton_iff.mp h, push_op ht]
      exact mem_insert_of_mem _ (mem_singleton _)
  | algebraMap a =>
    have he : push J (algebraMap ℂ (E →L[ℂ] E) a) = algebraMap ℂ (F →L[ℂ] F) a := by
      ext y
      obtain ⟨x, rfl⟩ := J.surjective y
      rw [at_image, ContinuousLinearMap.algebraMap_apply, map_smul,
        ContinuousLinearMap.algebraMap_apply]
    rw [he]
    exact (pairAlg U V).algebraMap_mem a
  | add A B _ _ ha hb =>
    rw [map_add]
    exact (pairAlg U V).add_mem ha hb
  | mul A B _ _ ha hb =>
    have he : push J (A * B) = push J A * push J B := by
      ext y
      obtain ⟨x, rfl⟩ := J.surjective y
      rw [at_image, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply,
        at_image, at_image]
    rw [he]
    exact (pairAlg U V).mul_mem ha hb

theorem weak {A : Set (E →L[ℂ] E)} {B : Set (F →L[ℂ] F)} (h : MapsTo (push J) A B) :
    MapsTo (push J) (wotClosure A) (wotClosure B) := by
  let f : (E × E → ℂ) → (F × F → ℂ) := fun c z => c (J.symm z.1, J.symm z.2)
  have hf : Continuous f := continuous_pi fun _ => continuous_apply _
  have he (C : E →L[ℂ] E) : f (coeff C) = coeff (push J C) := by
    funext z
    change ⟪C (J.symm z.1), J.symm z.2⟫_ℂ = ⟪J (C (J.symm z.1)), z.2⟫_ℂ
    rw [J.inner_map_eq_flip]
  have hm : MapsTo f (coeff '' A) (coeff '' B) := by
    rintro _ ⟨C,hC,rfl⟩
    exact ⟨push J C, h hC, (he C).symm⟩
  intro C hC
  change coeff (push J C) ∈ closure (coeff '' B)
  rw [← he]
  exact hm.closure hf hC

theorem weak_image (hs : ∀ x, J (S x) = U (J x)) (ht : ∀ x, J (T x) = V (J x)) :
    push J '' wotClosure (pairAlg S T : Set _) = wotClosure (pairAlg U V : Set _) := by
  refine subset_antisymm (weak (algebra hs ht)).image_subset ?_
  intro C hC
  refine ⟨push J.symm C, weak (algebra (reverse hs) (reverse ht)) hC, ?_⟩
  ext y
  change J (J.symm (C (J (J.symm y)))) = C y
  rw [J.apply_symm_apply, J.apply_symm_apply]

theorem independent (J : E ≃ₗᵢ[ℂ] F) {x : Fin n → E} (hx : LinearIndependent ℂ x) :
    LinearIndependent ℂ (fun i => J (x i)) :=
  hx.map' J.toLinearEquiv.toLinearMap (LinearMap.ker_eq_bot.mpr J.injective)

theorem transitive {A : Set (E →L[ℂ] E)} {B : Set (F →L[ℂ] F)}
    (h : MapsTo (push J) A B) (ha : TransitiveAt A n) : TransitiveAt B n := by
  intro x hx y
  let f : (Fin n → E) → (Fin n → F) := fun z i => J (z i)
  have hf : Continuous f := continuous_pi fun i => J.continuous.comp (continuous_apply i)
  have hm : MapsTo f (orbit A fun i => J.symm (x i)) (orbit B x) := by
    rintro _ ⟨C, hC, rfl⟩
    exact ⟨push J C, h hC, rfl⟩
  have he : f (fun i => J.symm (y i)) = y := funext fun i => J.apply_symm_apply _
  rw [← he]
  exact hm.closure hf (ha _ (independent J.symm hx) _)

end Shifts.Transport
