import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.ConjTranspose
import Mathlib.Analysis.Complex.Basic

open scoped Matrix ComplexConjugate

namespace Shifts

/-- The determinant-one block supplied by a scalar spectral factor. -/
def phaseTwoByTwo (p q : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![p, -conj q; q, conj p]

theorem phaseTwoByTwo_det (p q : ℂ) (h : p * conj p + q * conj q = 1) :
    (phaseTwoByTwo p q).det = 1 := by
  rw [phaseTwoByTwo, Matrix.det_fin_two_of]
  linear_combination h

theorem phaseTwoByTwo_star_mul (p q : ℂ) (h : p * conj p + q * conj q = 1) :
    (phaseTwoByTwo p q)ᴴ * phaseTwoByTwo p q = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, phaseTwoByTwo,
      Matrix.one_apply, Complex.star_def] <;>
    first | (linear_combination h) | ring

theorem phaseTwoByTwo_mul_star (p q : ℂ) (h : p * conj p + q * conj q = 1) :
    phaseTwoByTwo p q * (phaseTwoByTwo p q)ᴴ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, phaseTwoByTwo,
      Matrix.one_apply, Complex.star_def] <;>
    first | (linear_combination h) | ring


theorem phaseTwoByTwo_defect_norm (p q : ℂ) (h : p * conj p + q * conj q = 1) :
    ‖q‖ ^ 2 = 1 - ‖p‖ ^ 2 := by
  rw [Complex.mul_conj', Complex.mul_conj'] at h
  have hr := congrArg Complex.re h
  simp only [Complex.add_re, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at hr
  linarith

/-- Squared Hilbert–Schmidt error relative to diag(z, conjugate z). -/
theorem phaseTwoByTwo_error (p q z : ℂ) :
    ∑ i : Fin 2, ∑ j : Fin 2, ‖phaseTwoByTwo p q i j - phaseTwoByTwo z 0 i j‖ ^ 2 =
      2 * (‖p - z‖ ^ 2 + ‖q‖ ^ 2) := by
  simp [Fin.sum_univ_two, phaseTwoByTwo, ← map_sub]
  ring

end Shifts
