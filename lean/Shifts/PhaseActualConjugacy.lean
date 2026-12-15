import Shifts.PhaseActualRaw
import Shifts.PhaseHilbertHardy

noncomputable section
namespace Shifts
open MeasureTheory Matrix Filter
open scoped Matrix InnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev PhaseActualHilbert (ι : Type*) := PhaseHilbertFamily (Option ι)
attribute [local irreducible] phaseActualFrameHilbert phaseActualFrame phaseActualWeight phaseActualRaw

def phaseHilbertAmp {I : Type*} [Fintype I] (U : PhaseL2 ≃ₗᵢ[ℂ] PhaseL2) :
    PhaseHilbertFamily I ≃ₗᵢ[ℂ] PhaseHilbertFamily I :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun _ => U)

theorem phaseHilbertAmp_apply {I : Type*} [Fintype I] (U : PhaseL2 ≃ₗᵢ[ℂ] PhaseL2)
    (f : PhaseHilbertFamily I) (i : I) : phaseHilbertAmp U f i = U (f i) := rfl

def phaseActualAnalytic (k : ℕ) (f : PhaseActualHilbert ι) : PhaseActualHilbert ι :=
  (WithLp.linearEquiv 2 ℂ (PhaseL2Family (Option ι))).symm
    (phasePolynomialFamily (phaseActualRawData (ι := ι) k).P (phaseActualAngle ι k) f)

set_option maxHeartbeats 40000 in
theorem phaseActualRaw_conjugacy (k : ℕ) (f : PhaseActualHilbert ι) :
    phaseHilbertAmp (phaseActualRaw (ι := ι) k) (phaseActualFrameHilbert f) =
      phaseActualFrameHilbert (phaseActualAnalytic k f) := by
  let J := WithLp.linearEquiv 2 ℂ (PhaseL2Family (Option ι))
  let F (v : PhaseL2Family (Option ι)) : PhaseL2Family (Option ι) := J (phaseActualFrameHilbert (J.symm v))
  have hF (v : PhaseL2Family (Option ι)) (i : Option ι) :
      F v i =ᵐ[circleHaar] fun x => (phaseActualFrame x).mulVec (fun j => v j x) i :=
    phaseActualFrameHilbert_ae (J.symm v) i
  have h := phaseHardy_conjugacy phaseActualFrame (phaseActualAngle ι k)
    (phaseActualWeight (ι := ι) k) (phaseActualRawData (ι := ι) k).P F
    (phaseActualRaw (ι := ι) k) hF (phaseActualRaw_ae k) (phaseActualRaw_cocycle k) (J f)
  exact J.injective h
end Shifts
