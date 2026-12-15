import Shifts.PhaseConcreteFrame
import Shifts.PhaseMatrixHermitian

noncomputable section
namespace Shifts
open MeasureTheory Matrix Filter
open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
attribute [local irreducible] concreteFrameFactors

def phaseActualFrame (x : UnitAddCircle) : PhaseFrameMatrix ι :=
  (concreteFrameFactors (ι := ι)).limit x

theorem phaseActualFrame_entry_meas (i j : Option ι) :
    AEStronglyMeasurable (fun x => phaseActualFrame x i j) circleHaar := by
  have h := (concreteFrameFactors (ι := ι)).limit_aemeasurable (fun n => (1/2 : ℝ)^n)
    (fun _ => by positivity) (summable_geometric_of_lt_one (by norm_num) (by norm_num)) (fun _ => le_rfl)
  exact ((measurable_pi_apply j).comp_aemeasurable
    ((measurable_pi_apply i).comp_aemeasurable h)).aestronglyMeasurable

theorem phaseActualFrame_left (x : UnitAddCircle) :
    (phaseActualFrame (ι := ι) x)ᴴ * phaseActualFrame x = 1 :=
  ((concreteFrameFactors (ι := ι)).limit_unitary x).1

theorem phaseActualFrame_right (x : UnitAddCircle) :
    phaseActualFrame (ι := ι) x * (phaseActualFrame x)ᴴ = 1 :=
  ((concreteFrameFactors (ι := ι)).limit_unitary x).2.1

attribute [local irreducible] phaseActualFrame

def phaseActualAdj (x : UnitAddCircle) : PhaseFrameMatrix ι :=
  (phaseActualFrame x)ᴴ

theorem phaseActualAdj_entry_meas (i j : Option ι) :
    AEStronglyMeasurable (fun x => phaseActualAdj x i j) circleHaar :=
  Complex.continuous_conj.comp_aestronglyMeasurable (phaseActualFrame_entry_meas j i)

theorem phaseActualAdj_left (x : UnitAddCircle) :
    (phaseActualAdj (ι := ι) x)ᴴ * phaseActualAdj x = 1 := by
  unfold phaseActualAdj
  rw [Matrix.conjTranspose_conjTranspose]
  exact phaseActualFrame_right x

def phaseActualFrameHilbert : PhaseHilbertFamily (Option ι) ≃ₗᵢ[ℂ] PhaseHilbertFamily (Option ι) :=
  phaseMatrixUnitary phaseActualFrame phaseActualAdj
    phaseActualFrame_entry_meas phaseActualAdj_entry_meas
    phaseActualFrame_left phaseActualAdj_left phaseActualFrame_right phaseActualFrame_left

theorem phaseActualFrameHilbert_ae (f : PhaseHilbertFamily (Option ι)) (i : Option ι) :
    phaseActualFrameHilbert f i =ᵐ[circleHaar]
      fun x => (phaseActualFrame x).mulVec (fun j => f j x) i :=
  phaseMatrixUnitary_ae phaseActualFrame phaseActualAdj
    phaseActualFrame_entry_meas phaseActualAdj_entry_meas
    phaseActualFrame_left phaseActualAdj_left phaseActualFrame_right phaseActualFrame_left f i

end Shifts
