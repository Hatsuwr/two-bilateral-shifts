import Shifts.PhasePairEmbedding
import Mathlib.Analysis.Matrix

noncomputable section

open Matrix
open scoped Matrix

namespace Shifts

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def phaseHSNorm (A : Matrix ι ι ℂ) : ℝ := Real.sqrt (phaseHS2 A)

local instance : NormedAddCommGroup (Matrix ι ι ℂ) := Matrix.frobeniusNormedAddCommGroup

omit [DecidableEq ι] in theorem phaseHSNorm_eq_norm (A : Matrix ι ι ℂ) : phaseHSNorm A = ‖A‖ := by
  rw [phaseHSNorm, Real.sqrt_eq_rpow]
  simpa only [phaseHS2, Real.rpow_two] using (Matrix.frobenius_norm_def A).symm

omit [DecidableEq ι] in theorem phaseHSNorm_add_le (A B : Matrix ι ι ℂ) :
    phaseHSNorm (A+B) ≤ phaseHSNorm A + phaseHSNorm B := by
  simp only [phaseHSNorm_eq_norm]
  exact norm_add_le A B

theorem phaseHSNorm_left (U A : Matrix ι ι ℂ) (h : Uᴴ * U = 1) :
    phaseHSNorm (U*A) = phaseHSNorm A :=
  congrArg Real.sqrt (phaseHS2_unitary_left U A h)

theorem phaseHSNorm_right (U A : Matrix ι ι ℂ) (h : U * Uᴴ = 1) :
    phaseHSNorm (A*U) = phaseHSNorm A :=
  congrArg Real.sqrt (phaseHS2_unitary_right U A h)

theorem phaseHSNorm_mul_sub_le (A B P Q : Matrix ι ι ℂ)
    (hA : Aᴴ * A = 1) (hQ : Q * Qᴴ = 1) :
    phaseHSNorm (A*P - B*Q) ≤ phaseHSNorm (P-Q) + phaseHSNorm (A-B) := by
  have h : A*P - B*Q = A*(P-Q) + (A-B)*Q := by
    rw [mul_sub, sub_mul]
    abel
  rw [h]
  exact (phaseHSNorm_add_le _ _).trans_eq (by rw [phaseHSNorm_left A _ hA,
    phaseHSNorm_right Q _ hQ])

def PhaseDetOneUnitary (A : Matrix ι ι ℂ) : Prop :=
  Aᴴ * A = 1 ∧ A * Aᴴ = 1 ∧ A.det = 1

theorem phaseUnitary_prod (l : List (Matrix ι ι ℂ)) (h : ∀ A ∈ l, PhaseDetOneUnitary A) :
    PhaseDetOneUnitary l.prod := by
  induction l with
  | nil => simp [PhaseDetOneUnitary]
  | cons A l ih =>
    obtain ⟨hAL, hAR, hAd⟩ := h A (by simp)
    obtain ⟨hPL, hPR, hPd⟩ := ih (fun B hB => h B (List.mem_cons_of_mem _ hB))
    change PhaseDetOneUnitary (A * l.prod)
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ A,
        hAL, Matrix.one_mul, hPL]
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc l.prod,
        hPR, Matrix.one_mul, hAR]
    · rw [Matrix.det_mul, hAd, hPd, one_mul]

theorem phaseUnitary_product_error (l : List (Matrix ι ι ℂ × Matrix ι ι ℂ))
    (h : ∀ a ∈ l, PhaseDetOneUnitary a.1 ∧ PhaseDetOneUnitary a.2) :
    phaseHSNorm ((l.map Prod.fst).prod - (l.map Prod.snd).prod) ≤
      (l.map (fun a => phaseHSNorm (a.1 - a.2))).sum := by
  induction l with
  | nil => simp [phaseHSNorm_eq_norm]
  | cons a l ih =>
    have ha := h a (by simp)
    have hl (b) (hb : b ∈ l) := h b (List.mem_cons_of_mem _ hb)
    have hQ : PhaseDetOneUnitary (l.map Prod.snd).prod :=
      phaseUnitary_prod _ (fun B hB => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hB
        exact (hl x hx).2)
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact (phaseHSNorm_mul_sub_le _ _ _ _ ha.1.1 hQ.2.1).trans
      (by rw [add_comm]; exact add_le_add_left (ih hl) _)

end Shifts
