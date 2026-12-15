import Shifts.PhaseFrameHilbert
import Shifts.PhaseHardyGeneric
import Shifts.PhaseFrameLaurent

noncomputable section
namespace Shifts
open MeasureTheory Matrix Filter Polynomial
open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
attribute [local irreducible] concreteFrameFactors PhaseFrameFactors.stageTarget

structure PhaseActualRawData (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) where
  m : ℕ
  P : Matrix (Option ι) (Option ι) ℂ[X]
  hm : 0 < m
  h0 : ∀ i j, (P i j).coeff 0 = 0
  he : ∀ x, phasePolynomialMatrix P x = circleCoord x ^ m •
    (concreteFrameFactors (ι := ι)).stageTarget k x

theorem phaseActualRawData_exists (k : ℕ) : Nonempty (PhaseActualRawData ι k) := by
  let F := concreteFrameFactors (ι := ι)
  obtain ⟨m, P, hm, h0, he⟩ := phaseLaurentMatrix_positive_shift (F.cocycleLaurent k)
  refine ⟨⟨m, P, hm, h0, fun x => ?_⟩⟩
  have h : phasePolynomialMatrix P x = circleCoord x ^ m •
      (phaseLaurentEval x).mapMatrix (F.cocycleLaurent k) := by
    ext i j
    exact he x i j
  unfold PhaseFrameFactors.stageTarget
  exact h.trans (congrArg (fun B : PhaseFrameMatrix ι => circleCoord x ^ m • B)
    (F.cocycleLaurent_eval k x))

opaque phaseActualRawData (k : ℕ) : PhaseActualRawData ι k :=
  Classical.choice (phaseActualRawData_exists k)

def phaseActualRaw (k : ℕ) : PhaseL2 ≃ₗᵢ[ℂ] PhaseL2 :=
  concretePhaseStageUnitary (phaseFrameRank ι) (concretePhaseRoot (phaseFrameRank ι))
    (concretePhaseRoot_pow (Nat.succ_ne_zero _)) k (phaseActualRawData (ι := ι) k).m

abbrev phaseActualAngle (ι : Type*) [Fintype ι] (k : ℕ) : UnitAddCircle :=
  phaseStageAngle (phaseFrameRank ι) k

def phaseActualWeight (k : ℕ) (x : UnitAddCircle) : ℂ :=
  circleCoord x ^ (phaseActualRawData (ι := ι) k).m * PhaseFrameFactors.stageRatio (ι := ι) k x

theorem phaseActualRaw_ae (k : ℕ) (f : PhaseL2) :
    phaseActualRaw (ι := ι) k f =ᵐ[circleHaar] fun x =>
      phaseActualWeight (ι := ι) k x * f (haarRotate (phaseActualAngle ι k) x) := by
  unfold phaseActualRaw phaseActualWeight PhaseFrameFactors.stageRatio
  exact concretePhaseStageUnitary_ae _ _ _ _ _ f

theorem phaseActualRaw_cocycle (k : ℕ) :
    ∀ᵐ x ∂circleHaar,
      phaseActualFrame x * phasePolynomialMatrix (phaseActualRawData (ι := ι) k).P x =
        phaseActualWeight (ι := ι) k x • phaseActualFrame (haarRotate (phaseActualAngle ι k) x) := by
  filter_upwards [concreteFrame_cocycle (ι := ι) k] with x hx
  rw [(phaseActualRawData (ι := ι) k).he x]
  exact phasePointwise_cocycle_left _ _ _ _ _ (phaseActualFrame_right x) hx

end Shifts
