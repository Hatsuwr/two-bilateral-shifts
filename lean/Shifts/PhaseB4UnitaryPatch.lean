import Shifts.PhaseB4EntriesAtZero

noncomputable section
namespace Shifts
open MeasureTheory Matrix Filter
open scoped Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

def phaseUnitaryPatch (A : UnitAddCircle → Matrix I I ℂ) (x : UnitAddCircle) : Matrix I I ℂ :=
  if (A x)ᴴ * A x = 1 then A x else 1

theorem phaseUnitaryPatch_left (A : UnitAddCircle → Matrix I I ℂ) (x : UnitAddCircle) :
    (phaseUnitaryPatch A x)ᴴ * phaseUnitaryPatch A x = 1 := by
  unfold phaseUnitaryPatch
  split <;> simp_all

theorem phaseUnitaryPatch_right (A : UnitAddCircle → Matrix I I ℂ) (x : UnitAddCircle) :
    phaseUnitaryPatch A x * (phaseUnitaryPatch A x)ᴴ = 1 :=
  Matrix.mul_eq_one_comm.1 (phaseUnitaryPatch_left A x)

theorem phaseUnitaryPatch_ae (A : UnitAddCircle → Matrix I I ℂ)
    (hA : ∀ᵐ x ∂circleHaar, (A x)ᴴ * A x = 1) :
    phaseUnitaryPatch A =ᵐ[circleHaar] A :=
  hA.mono fun x hx => if_pos hx

theorem phaseUnitaryPatch_entry_meas (A : UnitAddCircle → Matrix I I ℂ)
    (hA : ∀ᵐ x ∂circleHaar, (A x)ᴴ * A x = 1)
    (hm : ∀ i j, AEStronglyMeasurable (fun x => A x i j) circleHaar) (i j : I) :
    AEStronglyMeasurable (fun x => phaseUnitaryPatch A x i j) circleHaar :=
  (hm i j).congr ((phaseUnitaryPatch_ae A hA).symm.mono fun x hx => congrArg (fun B => B i j) hx)

theorem phaseUnitaryPatch_adj_meas (A : UnitAddCircle → Matrix I I ℂ)
    (hA : ∀ᵐ x ∂circleHaar, (A x)ᴴ * A x = 1)
    (hm : ∀ i j, AEStronglyMeasurable (fun x => A x i j) circleHaar) (i j : I) :
    AEStronglyMeasurable (fun x => (phaseUnitaryPatch A x)ᴴ i j) circleHaar :=
  Complex.continuous_conj.comp_aestronglyMeasurable (phaseUnitaryPatch_entry_meas A hA hm j i)

theorem phaseUnitaryPatch_cocycle_ae (A : UnitAddCircle → Matrix I I ℂ)
    (hA : ∀ᵐ x ∂circleHaar, (A x)ᴴ * A x = 1)
    (a : UnitAddCircle) (w : UnitAddCircle → ℂ) :
    phaseFrameCocycle (phaseUnitaryPatch A) a w =ᵐ[circleHaar] phaseFrameCocycle A a w := by
  have h := phaseUnitaryPatch_ae A hA
  filter_upwards [h, (haarRotate_preserves a).quasiMeasurePreserving.tendsto_ae h] with x hx hy
  unfold phaseFrameCocycle
  rw [hx, hy]

end Shifts
