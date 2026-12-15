import Shifts.PhaseLaurentApprox
import Shifts.PhaseStarFactors

noncomputable section

open Matrix
open scoped Matrix ComplexConjugate

namespace Shifts

abbrev PhaseLaurent := ↥(fourierSubalgebra (T := (1 : ℝ)))

def phaseLaurentEval (x : UnitAddCircle) : PhaseLaurent →+* ℂ :=
  (ContinuousMap.evalAlgHom ℂ ℂ x).toRingHom.comp
    (fourierSubalgebra (T := (1 : ℝ))).subtype.toRingHom

@[simp] theorem phaseLaurentEval_star (x : UnitAddCircle) (p : PhaseLaurent) :
    phaseLaurentEval x (star p) = conj (phaseLaurentEval x p) := rfl

def phaseLaurentTwo (p q : PhaseLaurent) : Matrix (Fin 2) (Fin 2) PhaseLaurent :=
  !![p, -star q; q, star p]

variable {ι κ : Type*} [DecidableEq κ] [Fintype ι] [DecidableEq ι]

def phaseLaurentPair (e : Fin 2 ⊕ κ ≃ ι) (p q : PhaseLaurent) : Matrix ι ι PhaseLaurent :=
  Matrix.reindex e e (Matrix.fromBlocks (phaseLaurentTwo p q) 0 0 1)

theorem phaseLaurentPair_eval [Fintype κ] (e : Fin 2 ⊕ κ ≃ ι) (p q : PhaseLaurent)
    (x : UnitAddCircle) :
    (phaseLaurentEval x).mapMatrix (phaseLaurentPair e p q) =
      phasePairEmbed e (phaseTwoByTwo (phaseLaurentEval x p) (phaseLaurentEval x q)) := by
  ext i j
  obtain ⟨a, rfl⟩ := e.surjective i
  obtain ⟨b, rfl⟩ := e.surjective j
  change phaseLaurentEval x ((phaseLaurentPair e p q) (e a) (e b)) =
    phasePairEmbed e (phaseTwoByTwo (phaseLaurentEval x p) (phaseLaurentEval x q)) (e a) (e b)
  simp only [phaseLaurentPair, phasePairEmbed, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply]
  rcases a with i | i <;> rcases b with j | j
  · fin_cases i <;> fin_cases j <;> simp [phaseLaurentTwo, phaseTwoByTwo, map_neg]
    exact map_neg (phaseLaurentEval x) (star q)
  · simp
  · simp
  · simp [Matrix.one_apply]

/-- The pointwise star product is the evaluation of a Laurent matrix, not just
a separately defined measurable matrix at each circle point. -/
def phaseLaurentStarProduct (p q : PhaseLaurent) : Matrix (Option ι) (Option ι) PhaseLaurent :=
  ((Finset.univ : Finset ι).toList.map (fun i => phaseLaurentPair (phaseStarEquiv i) p q)).prod

theorem phaseLaurentStarProduct_eval (p q : PhaseLaurent) (x : UnitAddCircle) :
    (phaseLaurentEval x).mapMatrix (phaseLaurentStarProduct (ι := ι) p q) =
      phaseStarProduct (ι := ι) (phaseLaurentEval x p) (phaseLaurentEval x q) := by
  unfold phaseLaurentStarProduct phaseStarProduct
  rw [map_list_prod]
  simp only [List.map_map, Function.comp_def, phaseLaurentPair_eval]

end Shifts
