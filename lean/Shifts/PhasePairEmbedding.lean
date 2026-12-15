import Shifts.PhaseTwoByTwo
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Trace

noncomputable section
open Matrix
open scoped Matrix ComplexConjugate

namespace Shifts

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def phasePairEmbed (e : Fin 2 ⊕ κ ≃ ι) (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix ι ι ℂ :=
  Matrix.reindex e e (Matrix.fromBlocks A 0 0 1)

theorem phasePairEmbed_det (e : Fin 2 ⊕ κ ≃ ι) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (phasePairEmbed e A).det = A.det := by
  simp [phasePairEmbed, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]

theorem phasePairEmbed_mul (e : Fin 2 ⊕ κ ≃ ι) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    phasePairEmbed e (A * B) = phasePairEmbed e A * phasePairEmbed e B := by
  change Matrix.reindexAlgEquiv ℂ ℂ e (Matrix.fromBlocks (A * B) 0 0 1) =
    Matrix.reindexAlgEquiv ℂ ℂ e (Matrix.fromBlocks A 0 0 1) *
    Matrix.reindexAlgEquiv ℂ ℂ e (Matrix.fromBlocks B 0 0 1)
  rw [← map_mul, Matrix.fromBlocks_multiply]
  simp

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in theorem phasePairEmbed_star (e : Fin 2 ⊕ κ ≃ ι) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (phasePairEmbed e A)ᴴ = phasePairEmbed e Aᴴ := by
  have h := Matrix.fromBlocks_conjTranspose A (0 : Matrix (Fin 2) κ ℂ)
    (0 : Matrix κ (Fin 2) ℂ) (1 : Matrix κ κ ℂ)
  have hh : (Matrix.fromBlocks A 0 0 (1 : Matrix κ κ ℂ))ᴴ =
      Matrix.fromBlocks Aᴴ 0 0 1 := by simpa using h
  rw [phasePairEmbed, phasePairEmbed, ← hh]
  rfl

theorem phasePairEmbed_one (e : Fin 2 ⊕ κ ≃ ι) :
    phasePairEmbed e 1 = 1 := by
  change Matrix.reindexAlgEquiv ℂ ℂ e (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 1) = 1
  rw [Matrix.fromBlocks_one, map_one]

theorem phasePairEmbed_unitary (e : Fin 2 ⊕ κ ≃ ι) (p q : ℂ)
    (h : p * conj p + q * conj q = 1) :
    let A := phasePairEmbed e (phaseTwoByTwo p q)
    Aᴴ * A = 1 ∧ A * Aᴴ = 1 ∧ A.det = 1 := by
  dsimp only
  rw [phasePairEmbed_star, ← phasePairEmbed_mul, ← phasePairEmbed_mul, phasePairEmbed_det,
    phaseTwoByTwo_star_mul p q h, phaseTwoByTwo_mul_star p q h, phasePairEmbed_one,
    phaseTwoByTwo_det p q h]
  simp

def phaseHS2 {n m : Type*} [Fintype n] [Fintype m] (A : Matrix n m ℂ) : ℝ :=
  ∑ i, ∑ j, ‖A i j‖ ^ 2

theorem phaseHS2_reindex {n m n' m' : Type*} [Fintype n] [Fintype m] [Fintype n']
    [Fintype m'] (e : n ≃ n') (f : m ≃ m') (A : Matrix n m ℂ) :
    phaseHS2 (Matrix.reindex e f A) = phaseHS2 A := by
  unfold phaseHS2
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  calc
    _ = ∑ i : n', ∑ j : m, ‖A (e.symm i) j‖ ^ 2 := by
      exact Finset.sum_congr rfl (fun i _ => Equiv.sum_comp f.symm (fun j => ‖A (e.symm i) j‖ ^ 2))
    _ = _ := Equiv.sum_comp e.symm (fun i => ∑ j, ‖A i j‖ ^ 2)

theorem phasePairEmbed_HS2_difference (e : Fin 2 ⊕ κ ≃ ι)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    phaseHS2 (phasePairEmbed e A - phasePairEmbed e B) = phaseHS2 (A - B) := by
  change phaseHS2 (Matrix.reindexAlgEquiv ℂ ℂ e (Matrix.fromBlocks A 0 0 1) -
    Matrix.reindexAlgEquiv ℂ ℂ e (Matrix.fromBlocks B 0 0 1)) = _
  rw [← map_sub]
  change phaseHS2 (Matrix.reindex e e (Matrix.fromBlocks A 0 0 1 -
    Matrix.fromBlocks B 0 0 1)) = _
  rw [phaseHS2_reindex]
  simp [phaseHS2, Fintype.sum_sum_type]


theorem phaseHS2_trace {n m : Type*} [Fintype n] [Fintype m] (A : Matrix n m ℂ) :
    phaseHS2 A = (Matrix.trace (Aᴴ * A)).re := by
  unfold phaseHS2 Matrix.trace
  simp only [Matrix.diag_apply, Complex.re_sum, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem phaseHS2_unitary_left (U A : Matrix ι ι ℂ) (h : Uᴴ * U = 1) :
    phaseHS2 (U * A) = phaseHS2 A := by
  simp only [phaseHS2_trace, Matrix.conjTranspose_mul]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U A, h, Matrix.one_mul]

theorem phaseHS2_unitary_right (U A : Matrix ι ι ℂ) (h : U * Uᴴ = 1) :
    phaseHS2 (A * U) = phaseHS2 A := by
  simp only [phaseHS2_trace, Matrix.conjTranspose_mul]
  rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle _ A U,
    ← Matrix.mul_assoc, h, Matrix.one_mul]

end Shifts
