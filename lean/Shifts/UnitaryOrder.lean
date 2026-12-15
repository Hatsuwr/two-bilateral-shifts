import Shifts.UnitaryAlgebra

/-! The sharp interpolation threshold and the common tuple survive conjugation. -/

noncomputable section
namespace Shifts.Transport
open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {J : E ≃ₗᵢ[ℂ] F} {S T : E ≃ₗᵢ[ℂ] E} {U V : F ≃ₗᵢ[ℂ] F} {n : ℕ}

theorem error (hs : ∀ x, J (S x) = U (J x)) (x : Fin n → E) (A : E →L[ℂ] E) :
    (∑ i, ‖push J A (J (x i)) - U.symm (J (x i))‖^2) =
    ∑ i, ‖A (x i) - S.symm (x i)‖^2 := by
  simp only [at_image, ← inverse hs, ← map_sub, J.norm_map]

theorem distance (hs : ∀ x, J (S x) = U (J x)) (A : Set (E →L[ℂ] E)) :
    Metric.infDist (op U.symm) (push J '' A) = Metric.infDist (op S.symm) A := by
  rw [← push_op (inverse hs), Metric.infDist_image (isometry_push J)]

theorem order [CompleteSpace E] [CompleteSpace F]
    (hs : ∀ x, J (S x) = U (J x)) (ht : ∀ x, J (T x) = V (J x))
    (h : ExactOrder S T n) : ExactOrder U V n := by
  obtain ⟨ha, hb, ⟨x, hx, hn, hl⟩, hd⟩ := h
  refine ⟨transitive (algebra hs ht) ha,
    fun hp => hb (transitive (weak (algebra (reverse hs) (reverse ht))) hp),
    ⟨fun i => J (x i), independent J hx, by simpa only [J.norm_map] using hn, ?_⟩, ?_⟩
  · rw [← weak_image hs ht, Set.image_image]
    simpa only [Function.comp_def, error hs] using hl
  · rw [← weak_image hs ht, distance hs]
    exact hd

theorem word (hs : ∀ x, J (S x) = U (J x)) (ht : ∀ x, J (T x) = V (J x))
    {W : F ≃ₗᵢ[ℂ] F} (hw : W ∈ B3.words U V) :
    ∃ R ∈ B3.words S T, ∀ x, J (R x) = W (J x) := by
  change W ∈ Subsemigroup.closure ({U,V} : Set _) at hw
  induction hw using Subsemigroup.closure_induction with
  | mem W h =>
    rcases mem_insert_iff.mp h with rfl | h
    · exact ⟨S, B3.first_mem S T, hs⟩
    · rw [mem_singleton_iff.mp h]
      exact ⟨T, B3.second_mem S T, ht⟩
  | mul A B _ _ ha hb =>
    obtain ⟨C, hc, hC⟩ := ha
    obtain ⟨D, hd, hD⟩ := hb
    refine ⟨C * D, (B3.words S T).mul_mem hc hd, fun x => ?_⟩
    change J (C (D x)) = A (B (J x))
    rw [hC, hD]

theorem common (hs : ∀ x, J (S x) = U (J x)) (ht : ∀ x, J (T x) = V (J x))
    (h : B3.CommonWitness S T n) : B3.CommonWitness U V n := by
  obtain ⟨x, hx, hn, ha⟩ := h
  refine ⟨fun i => J (x i), independent J hx, by simpa only [J.norm_map] using hn, ?_⟩
  intro W hw
  obtain ⟨R, hr, hR⟩ := word hs ht hw
  obtain ⟨hd, he⟩ := ha R hr
  rw [← weak_image hs ht, distance hR]
  refine ⟨hd, ?_⟩
  rintro _ ⟨A, hA, rfl⟩
  rw [error hR]
  simpa only [at_image, J.norm_map] using he A hA

end Shifts.Transport
