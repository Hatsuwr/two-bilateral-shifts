import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Tactic.Ring

noncomputable section
namespace Shifts
open scoped InnerProductSpace Matrix

variable {m l k h : ℕ}

private theorem a3_sum4_swap {I J A B : Type*}
    [Fintype I] [Fintype J] [Fintype A] [Fintype B] (f : I → J → A → B → ℂ) :
    (∑ i, ∑ j, ∑ a, ∑ b, f i j a b) = ∑ b, ∑ a, ∑ i, ∑ j, f i j a b := by
  calc
    _ = ∑ i, ∑ j, ∑ b, ∑ a, f i j a b := by
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ i, ∑ b, ∑ j, ∑ a, f i j a b := by
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ b, ∑ i, ∑ j, ∑ a, f i j a b := Finset.sum_comm
    _ = ∑ b, ∑ i, ∑ a, ∑ j, f i j a b := by
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := by
      exact Finset.sum_congr rfl fun b _ => Finset.sum_comm

/-- The conjugation is essential with Mathlib's conjugate-linear first slot.
The real parts of the two conventions agree. -/
theorem a3_weighted_matrix_pair_eq_star_trace
    (D : Matrix (Fin m) (Fin l) ℂ) (X : Matrix (Fin l) (Fin k) ℂ)
    (Y : Matrix (Fin m) (Fin h) ℂ) (W : Matrix (Fin h) (Fin k) ℂ) :
    (∑ j, ∑ l', W l' j * ∑ i, star ((D * X) i j) * Y i l') =
      star (Matrix.trace ((((Y * W) * X.conjTranspose).conjTranspose) * D)) := by
  let F (j : Fin k) (l' : Fin h) (i : Fin m) (q : Fin l) :=
    W l' j * star (D i q) * star (X q j) * Y i l'
  calc
    _ = ∑ j, ∑ l', ∑ i, ∑ q, F j l' i q := by
      simp only [Matrix.mul_apply, star_sum, star_mul]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro l' hl
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro q hq
      dsimp only [F]
      ring
    _ = ∑ q, ∑ i, ∑ j, ∑ l', F j l' i q := a3_sum4_swap F
    _ = _ := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        star_sum, star_mul, star_star]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q hq
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro l' hl
      dsimp only [F]
      ring

end Shifts

#print axioms Shifts.a3_weighted_matrix_pair_eq_star_trace
