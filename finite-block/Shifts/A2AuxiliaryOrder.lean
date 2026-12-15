import Shifts.A2RestrictedShrink

noncomputable section
namespace Shifts.A2AuxiliaryOrder
open Shifts.A2InvariantFamily

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem restrictOp_mul (D : Submodule ℂ H) (A B : H →L[ℂ] H)
    (hA : ∀ x ∈ D, A x ∈ D) (hB : ∀ x ∈ D, B x ∈ D)
    (hAB : ∀ x ∈ D, (A*B) x ∈ D) :
    restrictOp D (A*B) hAB = restrictOp D A hA * restrictOp D B hB := by
  ext x
  rfl

theorem adjoint_mul_reverse {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (A B : K →L[ℂ] K) : (A*B).adjoint = B.adjoint * A.adjoint :=
  ContinuousLinearMap.adjoint_comp A B

omit [CompleteSpace H] in
theorem conjugated_mul (U Ui A B : H →L[ℂ] H) (hi : Ui * U = 1) :
    U * (A * B) * Ui = (U * A * Ui) * (U * B * Ui) := by
  calc
    U * (A * B) * Ui = U * A * (Ui * U) * B * Ui := by rw [hi]; simp [mul_assoc]
    _ = (U * A * Ui) * (U * B * Ui) := by simp only [mul_assoc]

variable {r : ℕ}

def minusAux (D : Submodule ℂ (Tuples r H)) (U Ui : D →L[ℂ] D)
    (A : H →L[ℂ] H) (hA : ∀ x ∈ D, tupleAction r A x ∈ D) : D →L[ℂ] D :=
  U * restrictOp D (tupleAction r A) hA * Ui

def plusAux (E : Submodule ℂ (Tuples r H)) [CompleteSpace E] (V Vi : E →L[ℂ] E)
    (A : H →L[ℂ] H) (hA : ∀ x ∈ E, tupleAction r A.adjoint x ∈ E) : E →L[ℂ] E :=
  (V * restrictOp E (tupleAction r A.adjoint) hA * Vi).adjoint

/-- Even with a dependent invariance proof, the minus auxiliary lift
preserves multiplication exactly. -/
theorem minusAux_mul
    (D : Submodule ℂ (Tuples r H)) (U Ui : D →L[ℂ] D) (hi : Ui * U = 1)
    (A B : H →L[ℂ] H)
    (hA : ∀ x ∈ D, tupleAction r A x ∈ D) (hB : ∀ x ∈ D, tupleAction r B x ∈ D)
    (hAB : ∀ x ∈ D, tupleAction r (A*B) x ∈ D) :
    minusAux D U Ui (A*B) hAB = minusAux D U Ui A hA * minusAux D U Ui B hB := by
  have he : restrictOp D (tupleAction r (A*B)) hAB =
      restrictOp D (tupleAction r A) hA * restrictOp D (tupleAction r B) hB := by
    ext x i
    rfl
  unfold minusAux
  rw [he]
  exact conjugated_mul U Ui _ _ hi

/-- Taking the adjoint both before restriction and after similarity restores
the original multiplication order on the plus side. -/
theorem plusAux_mul
    (E : Submodule ℂ (Tuples r H)) [CompleteSpace E]
    (V Vi : E →L[ℂ] E) (hi : Vi * V = 1)
    (A B : H →L[ℂ] H)
    (hA : ∀ x ∈ E, tupleAction r A.adjoint x ∈ E)
    (hB : ∀ x ∈ E, tupleAction r B.adjoint x ∈ E)
    (hAB : ∀ x ∈ E, tupleAction r (A*B).adjoint x ∈ E) :
    plusAux E V Vi (A*B) hAB = plusAux E V Vi A hA * plusAux E V Vi B hB := by
  have he : restrictOp E (tupleAction r (A*B).adjoint) hAB =
      restrictOp E (tupleAction r B.adjoint) hB * restrictOp E (tupleAction r A.adjoint) hA := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    apply (WithLp.equiv 2 (Fin r → H)).injective
    funext i
    change (A*B).adjoint ((x : Tuples r H) i) = B.adjoint (A.adjoint ((x : Tuples r H) i))
    rw [adjoint_mul_reverse]
    rfl
  unfold plusAux
  rw [he, conjugated_mul V Vi _ _ hi, adjoint_mul_reverse]

end Shifts.A2AuxiliaryOrder

#print axioms Shifts.A2AuxiliaryOrder.minusAux_mul
#print axioms Shifts.A2AuxiliaryOrder.plusAux_mul
