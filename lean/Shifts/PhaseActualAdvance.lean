import Shifts.PhaseActualConjugacy
import Shifts.PhaseLevelTransport
import Shifts.PhaseHilbertShift

noncomputable section
namespace Shifts
open MeasureTheory
open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
attribute [local irreducible] phaseActualFrameHilbert phaseActualRaw phaseActualFrame

theorem phaseActualAnalytic_advances (k : ℕ) (l : ℤ) (f : PhaseActualHilbert ι)
    (hf : f ∈ phaseHilbertHardy l) :
    phaseActualAnalytic k f ∈ phaseHilbertHardy (l+1) := by
  refine (mem_phaseHilbertHardy _ _).2 fun i => ?_
  unfold phaseActualAnalytic
  exact phasePolynomialFamily_advances (phaseActualRawData (ι := ι) k).P
    (phaseActualAngle ι k) (phaseActualRawData (ι := ι) k).h0 l
    (WithLp.linearEquiv 2 ℂ (PhaseL2Family (Option ι)) f)
    ((mem_phaseHilbertHardy _ _).1 hf) i

def phaseActualLevel (l : ℤ) : Submodule ℂ (PhaseActualHilbert ι) :=
  phaseTransportLevel (phaseActualFrameHilbert (ι := ι)) l

theorem phaseActualLevel_raise (k : ℕ) (l : ℤ) (f : PhaseActualHilbert ι)
    (hf : f ∈ phaseActualLevel l) :
    phaseHilbertAmp (phaseActualRaw (ι := ι) k) f ∈ phaseActualLevel (l+1) :=
  phaseTransportLevel_advance (phaseActualFrameHilbert (ι := ι))
    (phaseHilbertAmp (phaseActualRaw (ι := ι) k)) (phaseActualAnalytic (ι := ι) k)
    (phaseActualRaw_conjugacy (ι := ι) k) (phaseActualAnalytic_advances (ι := ι) k) l f hf

theorem phaseActualLevel_shift (l : ℤ) (f : PhaseActualHilbert ι) (hf : f ∈ phaseActualLevel l) :
    phaseHilbertShift f ∈ phaseActualLevel (l+1) :=
  phaseTransportLevel_advance (phaseActualFrameHilbert (ι := ι))
    phaseHilbertShift phaseHilbertShift
    (phaseHilbertShift_commutes (phaseActualFrame (ι := ι)) (phaseActualFrameHilbert (ι := ι))
      (phaseActualFrameHilbert_ae (ι := ι))) phaseHilbertShift_advances l f hf

end Shifts
