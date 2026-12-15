import Mathlib.Data.Matrix.ConjTranspose
import Mathlib.Data.Complex.Basic

noncomputable section
namespace Shifts

/-- In an actual coordinate cut, the rectangular cross compression is exactly
the product of the two selected frame row submatrices. -/
theorem a3_coordinate_cross_compression {n k h l m : ℕ}
    (P : Fin l → Fin n) (Q : Fin m → Fin n)
    (X : Matrix (Fin n) (Fin k) ℂ) (Y : Matrix (Fin n) (Fin h) ℂ)
    (C : Matrix (Fin h) (Fin k) ℂ) :
    ((Y * C) * X.conjTranspose).submatrix P Q =
      ((Y.submatrix P id) * C) * (X.submatrix Q id).conjTranspose := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, id_eq]

end Shifts

#print axioms Shifts.a3_coordinate_cross_compression
