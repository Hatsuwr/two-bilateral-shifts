import Shifts.A3RowRestriction
import Shifts.A3FrameCoordinates

noncomputable section
namespace Shifts
open scoped InnerProductSpace Matrix
open A3MatrixEnergy

variable {m n k : ℕ}

theorem a3RowRestrict_norm_le (P : Fin m → Fin n) (hP : Function.Injective P)
    (z : EuclideanSpace ℂ (Fin n)) : ‖a3RowRestrict P z‖ ≤ ‖z‖ := by
  have hJ : ‖(a3RowInsert P hP).toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
      change ‖a3RowInsert P hP u‖ ≤ _
      rw [LinearIsometry.norm_map, one_mul]
  have hR : ‖a3RowRestrict P‖ ≤ 1 := by
    rw [← a3RowInsert_adjoint P hP, LinearIsometryEquiv.norm_map]
    exact hJ
  exact ((a3RowRestrict P).le_opNorm z).trans
    ((mul_le_mul_of_nonneg_right hR (norm_nonneg _)).trans_eq (one_mul _))

theorem a3_good_leaf_canonical_bounds
    (X Z : Matrix (Fin n) (Fin k) ℂ) (P : Fin m → Fin n) (hP : Function.Injective P)
    (href_hi : ∀ z : EuclideanSpace ℂ (Fin k), ‖Matrix.toEuclideanLin Z z‖ ≤ ‖z‖)
    (href_lo : ∀ z : EuclideanSpace ℂ (Fin k),
      (11/16 : ℝ) * ‖z‖ ≤ ‖a3RowRestrict P (Matrix.toEuclideanLin Z z)‖)
    (herr : (∑ j, ‖(WithLp.equiv 2 (Fin n → ℂ)).symm (fun i => X i j) -
      (WithLp.equiv 2 (Fin n → ℂ)).symm (fun i => Z i j)‖ ^ 2) ≤ 1/256) :
    Upper X (17/16) ∧ Lower (X.submatrix P id) (5/8) :=
  good_leaf_coordinate_bounds X Z P (a3RowRestrict P) (a3RowRestrict_norm_le P hP)
    (fun z => (a3RowRestrict_toEuclideanLin P X z).symm) href_hi href_lo herr

end Shifts

#print axioms Shifts.a3RowRestrict_norm_le
#print axioms Shifts.a3_good_leaf_canonical_bounds
