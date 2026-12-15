import Shifts.PhaseActualRaw

noncomputable section
namespace Shifts

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def phaseStageScalar (r k : ℕ) : ℂ := circleCoord (phaseStageAngle r k)

theorem phaseStageScalar_order (r k : ℕ) :
    orderOf (phaseStageScalar r k) = phasePeriod r k := by
  unfold phaseStageScalar phaseStageAngle
  rw [fourier_one]
  exact concretePhaseRoot_complex_order (phasePeriod_pos r k).ne'

private def phaseUnitaryEndHom : (PhaseL2 ≃ₗᵢ[ℂ] PhaseL2) →* Module.End ℂ PhaseL2 where
  toFun U := U.toLinearIsometry.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl

theorem phaseActualRaw_covariance (k : ℕ) (f : PhaseL2) :
    phaseActualRaw (ι := ι) k (circleFourierUnitary (p := 2) f) =
      phaseStageScalar (phaseFrameRank ι) k •
        circleFourierUnitary (p := 2) (phaseActualRaw (ι := ι) k f) :=
  by
    unfold phaseActualRaw concretePhaseStageUnitary rationalWeightedHaarUnitary
    exact haarWeightedRotationUnitary_covariance _
      (rationalWeight_measurable _ _ (phaseProductExtension_measurable _ _ _ _))
      (rationalWeight_norm _ _ (phaseProductExtension_norm _ _ _ _)) f

theorem phaseActualRaw_positive_period (k : ℕ) :
    ∃ (d : ℕ) (c : ℂ), 0 < d ∧ ‖c‖ = 1 ∧ ∀ f : PhaseL2,
      (phaseActualRaw (ι := ι) k ^ phasePeriod (phaseFrameRank ι) k) f =
        c • (circleFourierUnitary (p := 2) ^ d) f := by
  let r := phaseFrameRank ι
  let q := phasePeriod r k
  let m := (phaseActualRawData (ι := ι) k).m
  let c := phaseStageScalar r k ^ (m * (q * (q - 1) / 2))
  refine ⟨m*q, c, Nat.mul_pos (phaseActualRawData (ι := ι) k).hm (phasePeriod_pos r k), ?_, ?_⟩
  · simp [c, phaseStageScalar, norm_pow, circleCoord_norm]
  · intro f
    have h := concretePhaseStageUnitary_period_linear r (concretePhaseRoot r)
      (concretePhaseRoot_pow (Nat.succ_ne_zero _)) k m
    have hU : phaseActualRaw (ι := ι) k = concretePhaseStageUnitary r (concretePhaseRoot r)
      (concretePhaseRoot_pow (Nat.succ_ne_zero _)) k m := by unfold phaseActualRaw; rfl
    change phaseUnitaryEndHom (concretePhaseStageUnitary r (concretePhaseRoot r)
      (concretePhaseRoot_pow (Nat.succ_ne_zero _)) k m) ^ q =
      c • (phaseUnitaryEndHom (circleFourierUnitary (p := 2)) ^ (m*q)) at h
    rw [← map_pow, ← map_pow] at h
    rw [hU]
    exact congrArg (fun A : Module.End ℂ PhaseL2 => A f) h

end Shifts
