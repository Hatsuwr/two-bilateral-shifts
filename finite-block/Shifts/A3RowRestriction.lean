import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section
namespace Shifts
open scoped InnerProductSpace Matrix

variable {m n k : ℕ}

def a3RowRestrictLin (P : Fin m → Fin n) :
    EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin m) where
  toFun x := (WithLp.equiv 2 (Fin m → ℂ)).symm (fun i => x (P i))
  map_add' x y := by ext i; rfl
  map_smul' a x := by ext i; rfl

def a3RowRestrict (P : Fin m → Fin n) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m) :=
  (a3RowRestrictLin P).toContinuousLinearMap

@[simp] theorem a3RowRestrict_apply (P : Fin m → Fin n)
    (x : EuclideanSpace ℂ (Fin n)) (i : Fin m) : (a3RowRestrict P x) i = x (P i) := rfl

theorem a3RowRestrict_single (P : Fin m → Fin n) (hP : Function.Injective P) (i : Fin m) :
    a3RowRestrict P (EuclideanSpace.single (P i) (1 : ℂ)) = EuclideanSpace.single i 1 := by
  ext j
  simp only [a3RowRestrict_apply, EuclideanSpace.single_apply, hP.eq_iff]

theorem a3RowRestrict_adjoint_single (P : Fin m → Fin n) (i : Fin m) :
    ContinuousLinearMap.adjoint (a3RowRestrict P) (EuclideanSpace.single i (1 : ℂ)) =
      EuclideanSpace.single (P i) 1 := by
  apply ext_inner_right ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [EuclideanSpace.inner_single_left, map_one, one_mul, a3RowRestrict_apply]

theorem a3RowRestrict_adjoint_rightInverse (P : Fin m → Fin n)
    (hP : Function.Injective P) (x : EuclideanSpace ℂ (Fin m)) :
    a3RowRestrict P (ContinuousLinearMap.adjoint (a3RowRestrict P) x) = x := by
  ext i
  rw [a3RowRestrict_apply]
  calc
    _ = ⟪EuclideanSpace.single (P i) (1 : ℂ),
      ContinuousLinearMap.adjoint (a3RowRestrict P) x⟫_ℂ := by
        simp only [EuclideanSpace.inner_single_left, map_one, one_mul]
    _ = ⟪a3RowRestrict P (EuclideanSpace.single (P i) (1 : ℂ)), x⟫_ℂ :=
      ContinuousLinearMap.adjoint_inner_right _ _ _
    _ = _ := by rw [a3RowRestrict_single P hP]; simp only [EuclideanSpace.inner_single_left,
      map_one, one_mul]

/-- The adjoint of coordinate selection is the canonical isometric insertion. -/
def a3RowInsert (P : Fin m → Fin n) (hP : Function.Injective P) :
    EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) :=
  (ContinuousLinearMap.adjoint (a3RowRestrict P)).toLinearMap.isometryOfInner (fun x y => by
    change ⟪ContinuousLinearMap.adjoint (a3RowRestrict P) x,
      ContinuousLinearMap.adjoint (a3RowRestrict P) y⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_left, a3RowRestrict_adjoint_rightInverse P hP])

theorem a3RowInsert_adjoint (P : Fin m → Fin n) (hP : Function.Injective P) :
    ContinuousLinearMap.adjoint (a3RowInsert P hP).toContinuousLinearMap = a3RowRestrict P := by
  change ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint (a3RowRestrict P)) = _
  rw [ContinuousLinearMap.adjoint_adjoint]

theorem a3RowRestrict_toEuclideanLin (P : Fin m → Fin n)
    (X : Matrix (Fin n) (Fin k) ℂ) (z : EuclideanSpace ℂ (Fin k)) :
    a3RowRestrict P (Matrix.toEuclideanLin X z) =
      Matrix.toEuclideanLin (X.submatrix P id) z := by
  ext i
  rw [a3RowRestrict_apply]
  rfl

end Shifts

#print axioms Shifts.a3RowRestrict_single
#print axioms Shifts.a3RowRestrict_adjoint_single
#print axioms Shifts.a3RowRestrict_adjoint_rightInverse
#print axioms Shifts.a3RowInsert
#print axioms Shifts.a3RowInsert_adjoint
#print axioms Shifts.a3RowRestrict_toEuclideanLin
