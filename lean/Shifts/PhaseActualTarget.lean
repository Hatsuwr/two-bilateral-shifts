import Shifts.PhaseActualRawOrder

noncomputable section
namespace Shifts
open MeasureTheory Filter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev phaseTargetS : PhaseL2 ≃ₗᵢ[ℂ] PhaseL2 := circleFourierUnitary (p := 2)

def phaseActualTarget (k : ℕ) : PhaseL2 ≃ₗᵢ[ℂ] PhaseL2 :=
  concretePhaseStageUnitary (phaseFrameRank ι) (concretePhaseRoot (phaseFrameRank ι))
    (concretePhaseRoot_pow (Nat.succ_ne_zero _)) k ((phaseActualRawData (ι := ι) k).m + 1)

theorem phaseActualTarget_eq (k : ℕ) :
    phaseActualTarget (ι := ι) k = phaseTargetS * phaseActualRaw (ι := ι) k := by
  apply LinearIsometryEquiv.ext
  intro f
  apply Lp.ext
  have hT := concretePhaseStageUnitary_ae (phaseFrameRank ι) (concretePhaseRoot (phaseFrameRank ι))
    (concretePhaseRoot_pow (Nat.succ_ne_zero _)) k ((phaseActualRawData (ι := ι) k).m + 1) f
  filter_upwards [hT, circleFourierUnitary_ae (phaseActualRaw (ι := ι) k f),
    phaseActualRaw_ae (ι := ι) k f] with x ht hs hu
  change phaseActualTarget (ι := ι) k f x = phaseTargetS (phaseActualRaw (ι := ι) k f) x
  rw [show phaseActualTarget (ι := ι) k f x = _ from ht, hs, hu]
  unfold phaseActualWeight PhaseFrameFactors.stageRatio
  rw [pow_succ']
  ring

private def phaseTargetEndHom : (PhaseL2 ≃ₗᵢ[ℂ] PhaseL2) →* Module.End ℂ PhaseL2 where
  toFun U := U.toLinearIsometry.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl

theorem phaseActualTarget_period (k : ℕ) :
    ∃ (d : ℕ) (c : ℂ), c ≠ 0 ∧ ∀ f : PhaseL2,
      (phaseActualTarget (ι := ι) k ^ phasePeriod (phaseFrameRank ι) k) f =
        c • (phaseTargetS ^ d) f := by
  let r := phaseFrameRank ι
  let q := phasePeriod r k
  let m := (phaseActualRawData (ι := ι) k).m + 1
  let c := phaseStageScalar r k ^ (m * (q * (q - 1) / 2))
  have hc : ‖c‖ = 1 := by simp [c, phaseStageScalar, norm_pow, circleCoord_norm]
  refine ⟨m*q, c, norm_pos_iff.1 (by rw [hc]; norm_num), ?_⟩
  intro f
  have h := concretePhaseStageUnitary_period_linear r (concretePhaseRoot r)
    (concretePhaseRoot_pow (Nat.succ_ne_zero _)) k m
  change phaseTargetEndHom (phaseActualTarget (ι := ι) k) ^ q =
    c • (phaseTargetEndHom phaseTargetS ^ (m*q)) at h
  rw [← map_pow, ← map_pow] at h
  exact congrArg (fun A : Module.End ℂ PhaseL2 => A f) h

end Shifts
