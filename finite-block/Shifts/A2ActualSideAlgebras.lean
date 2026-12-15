import Shifts.A2ActualMixedProduct
import Shifts.A2SuccessorAlgebra

noncomputable section
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false
namespace Shifts.A2ActualSideAlgebras
open A2ActualDiagonal A2InvariantFamily A2AuxiliaryOrder A2InstalledDiagonal
  A2ActualMixedProduct A2SuccessorAlgebra
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {r : ℕ}

abbrev Preserves (D : Submodule ℂ (Tuples r H)) (A : H →L[ℂ] H) :=
  ∀ x ∈ D, tupleAction r A x ∈ D

private theorem restrict_add (D : Submodule ℂ (Tuples r H)) (A B : H →L[ℂ] H)
    (hA : Preserves D A) (hB : Preserves D B) (hAB : Preserves D (A+B)) :
    restrictOp D (tupleAction r (A+B)) hAB =
      restrictOp D (tupleAction r A) hA + restrictOp D (tupleAction r B) hB := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  apply (WithLp.equiv 2 _).injective
  funext i
  rfl

private theorem restrict_smul (D : Submodule ℂ (Tuples r H)) (c : ℂ) (A : H →L[ℂ] H)
    (hA : Preserves D A) (hcA : Preserves D (c • A)) :
    restrictOp D (tupleAction r (c • A)) hcA =
      c • restrictOp D (tupleAction r A) hA := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  apply (WithLp.equiv 2 _).injective
  funext i
  rfl

private theorem restrict_zero (D : Submodule ℂ (Tuples r H)) (h0 : Preserves D 0) :
    restrictOp D (tupleAction r 0) h0 = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  apply (WithLp.equiv 2 _).injective
  funext i
  rfl

private theorem diag_left_add {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    (A B : H →L[ℂ] H) (X Y : D →L[ℂ] D) :
    diagPair (A+B) (tupleAction r (X+Y)) =
      diagPair A (tupleAction r X) + diagPair B (tupleAction r Y) := by
  apply ContinuousLinearMap.ext
  intro x
  apply (WithLp.equiv 2 _).injective
  rfl

private theorem diag_left_smul {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    (c : ℂ) (A : H →L[ℂ] H) (X : D →L[ℂ] D) :
    diagPair (c • A) (tupleAction r (c • X)) =
      c • diagPair A (tupleAction r X) := by
  apply ContinuousLinearMap.ext
  intro x
  apply (WithLp.equiv 2 _).injective
  rfl

private theorem diag_left_zero {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] :
    diagPair (0 : H →L[ℂ] H) (tupleAction r (0 : D →L[ℂ] D)) = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  apply (WithLp.equiv 2 _).injective
  rfl

def minusHom (S : NonUnitalSubalgebra ℂ (H →L[ℂ] H)) (D : Submodule ℂ (Tuples r H))
    (U Ui : D →L[ℂ] D) (hU : Ui*U = 1)
    (inv : ∀ A ∈ S, Preserves D A) :
    S →ₙₐ[ℂ] (Side H D r →L[ℂ] Side H D r) where
  toFun A := minusSide D U Ui (A : H →L[ℂ] H) (inv A A.property)
  map_zero' := by
    change minusSide D U Ui 0 (inv 0 S.zero_mem) = 0
    unfold minusSide minusAux
    rw [restrict_zero, mul_zero, zero_mul]
    exact diag_left_zero
  map_add' A B := by
    change minusSide D U Ui ((A : H →L[ℂ] H)+(B : H →L[ℂ] H)) _ = _ 
    unfold minusSide minusAux
    rw [restrict_add D A B (inv A A.property) (inv B B.property), mul_add, add_mul]
    exact diag_left_add (A : H →L[ℂ] H) (B : H →L[ℂ] H) _ _
  map_smul' c A := by
    change minusSide D U Ui (c • (A : H →L[ℂ] H)) _ = c • _
    unfold minusSide minusAux
    rw [restrict_smul D c A (inv A A.property)]
    have h (T : D →L[ℂ] D) : U * (c • T) * Ui = c • (U * T * Ui) := by
      apply ContinuousLinearMap.ext
      intro x
      simp [ContinuousLinearMap.mul_apply, map_smul]
    rw [h]
    exact diag_left_smul c (A : H →L[ℂ] H) _
  map_mul' A B := (minusSide_mul_actual D U Ui hU A B
    (inv A A.property) (inv B B.property) (inv _ (S.mul_mem A.property B.property))).symm

def plusHom (S : NonUnitalSubalgebra ℂ (H →L[ℂ] H)) (E : Submodule ℂ (Tuples r H))
    [CompleteSpace E] (V Vi : E →L[ℂ] E) (hV : Vi*V = 1)
    (inv : ∀ A ∈ S, Preserves E A.adjoint) :
    S →ₙₐ[ℂ] (Side H E r →L[ℂ] Side H E r) where
  toFun A := plusSide E V Vi (A : H →L[ℂ] H) (inv A A.property)
  map_zero' := by
    change plusSide E V Vi 0 _ = 0
    unfold plusSide plusAux
    simp only [map_zero]
    rw [restrict_zero, mul_zero, zero_mul, map_zero]
    exact diag_left_zero
  map_add' A B := by
    change plusSide E V Vi ((A : H →L[ℂ] H)+(B : H →L[ℂ] H)) _ = _
    unfold plusSide plusAux
    simp only [map_add]
    rw [restrict_add E _ _ (inv A A.property) (inv B B.property), mul_add, add_mul, map_add]
    exact diag_left_add (A : H →L[ℂ] H) (B : H →L[ℂ] H) _ _
  map_smul' c A := by
    change plusSide E V Vi (c • (A : H →L[ℂ] H)) _ = c • _
    unfold plusSide plusAux
    simp only [map_smulₛₗ]
    rw [restrict_smul E _ _ (inv A A.property)]
    have h (T : E →L[ℂ] E) : V * ((starRingEnd ℂ c) • T) * Vi = (starRingEnd ℂ c) • (V * T * Vi) := by
      apply ContinuousLinearMap.ext
      intro x
      simp [ContinuousLinearMap.mul_apply, map_smul]
    rw [h, map_smulₛₗ]
    simp only [starRingEnd_apply, star_star]
    exact diag_left_smul c (A : H →L[ℂ] H) _
  map_mul' A B := (plusSide_mul_actual E V Vi hV A B
    (inv A A.property) (inv B B.property) (inv _ (S.mul_mem A.property B.property))).symm

#print axioms minusHom
#print axioms plusHom
end Shifts.A2ActualSideAlgebras
