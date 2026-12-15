import Shifts.PhaseActualTarget
import Shifts.HardyRotation

noncomputable section
namespace Shifts
open MeasureTheory Filter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Fourier prefix used by recovery shifts only the monomial exponent;
the scalar step cocycle and rotation are unchanged. -/
theorem phaseActualTarget_shifted_ae (d j : ℕ) (f : PhaseL2) :
    (phaseTargetS ^ d) (phaseActualTarget (ι := ι) j f) =ᵐ[circleHaar] fun x =>
      (circleCoord x ^ (d + ((phaseActualRawData (ι := ι) j).m + 1)) *
        PhaseFrameFactors.stageRatio (ι := ι) j x) * f (haarRotate (phaseActualAngle ι j) x) := by
  have hT := concretePhaseStageUnitary_ae (phaseFrameRank ι) (concretePhaseRoot (phaseFrameRank ι))
    (concretePhaseRoot_pow (Nat.succ_ne_zero _)) j ((phaseActualRawData (ι := ι) j).m + 1) f
  filter_upwards [circleFourierUnitary_natPow_ae d (phaseActualTarget (ι := ι) j f), hT]
    with x hS hU
  rw [hS]
  rw [show phaseActualTarget (ι := ι) j f x = _ from hU, pow_add]
  unfold PhaseFrameFactors.stageRatio
  ring

end Shifts
