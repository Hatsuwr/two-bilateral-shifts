import Shifts.PhaseActualTarget
import Shifts.PhaseZpowCovariance
import Shifts.Threshold

noncomputable section
namespace Shifts

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
attribute [local irreducible] phaseActualRaw phaseActualTarget

theorem phasePeriod_ge_three {r : ℕ} (hr : 0 < r) (j : ℕ) :
    3 ≤ phasePeriod r j := by
  have hs := phaseScale_pos r j
  have hp : 1 ≤ r * phaseScale r j := Nat.mul_pos hr hs
  unfold phasePeriod
  rw [Nat.mul_assoc]
  omega

theorem phaseScale_ge_index {r : ℕ} (hr : 0 < r) (j : ℕ) :
    j + 1 ≤ phaseScale r j := by
  induction j with
  | zero => simp [phaseScale]
  | succ j ih =>
    rw [phaseScale_succ]
    have hh := Nat.mul_le_mul_right (phaseScale r j) (phasePeriod_ge_three hr j)
    omega

theorem phaseStageScalar_separates {r : ℕ} (hr : 0 < r) (k : ℤ) (hk : k ≠ 0) :
    ∃ j, phaseStageScalar r j ^ k ≠ 1 := by
  refine ⟨k.natAbs, fun h => ?_⟩
  let w := phaseStageScalar r k.natAbs
  have hp : w ^ k.natAbs = 1 := by
    change w ^ k = 1 at h
    rcases Int.eq_nat_or_neg k with ⟨a, ha | ha⟩
    · rw [ha] at h ⊢
      simpa only [Int.natAbs_natCast, zpow_natCast] using h
    · rw [ha] at h ⊢
      simpa only [Int.natAbs_neg, Int.natAbs_natCast, zpow_neg, zpow_natCast, inv_eq_one] using h
  have hd : phasePeriod r k.natAbs ∣ k.natAbs := by
    rw [← phaseStageScalar_order]
    exact orderOf_dvd_iff_pow_eq_one.2 hp
  have hh := Nat.le_of_dvd (Int.natAbs_pos.2 hk) hd
  have hsmall := phaseScale_ge_index hr k.natAbs
  have hr2 : 1 ≤ 2*r := by omega
  have hlarge := Nat.mul_le_mul_right (phaseScale r k.natAbs) hr2
  unfold phasePeriod at hh
  omega

theorem phaseStageScalar_norm (r j : ℕ) : ‖phaseStageScalar r j‖ = 1 :=
  circleCoord_norm _

theorem phaseActualTarget_covariance (j : ℕ) (k : ℤ) (f : PhaseL2) :
    phaseActualTarget (ι := ι) j ((phaseTargetS ^ k) f) =
      phaseStageScalar (phaseFrameRank ι) j ^ k • (phaseTargetS ^ k) (phaseActualTarget (ι := ι) j f) := by
  let S := phaseTargetS
  let U := phaseActualRaw (ι := ι) j
  let w := phaseStageScalar (phaseFrameRank ι) j
  have hw : w ≠ 0 := norm_pos_iff.1 (by rw [phaseStageScalar_norm]; norm_num)
  have hc := phase_zpow_covariance S U hw (phaseActualRaw_covariance (ι := ι) j) k f
  rw [phaseActualTarget_eq]
  change S (U ((S ^ k) f)) = w ^ k • (S ^ k) (S (U f))
  rw [hc, map_smul]
  exact congrArg (fun e : PhaseL2 ≃ₗᵢ[ℂ] PhaseL2 => w^k • e (U f)) (Commute.self_zpow S k).eq

def phaseActualRotations : Rotations phaseTargetS where
  U := phaseActualTarget (ι := ι)
  a j k := phaseStageScalar (phaseFrameRank ι) j ^ k
  unit j k := by rw [norm_zpow, phaseStageScalar_norm, one_zpow]
  separate k hk := phaseStageScalar_separates (Nat.succ_pos _) k hk
  covariance := phaseActualTarget_covariance (ι := ι)
  period j := by
    let q := phasePeriod (phaseFrameRank ι) j
    obtain ⟨d, c, hc, h⟩ := phaseActualTarget_period (ι := ι) j
    refine ⟨q - 1, d, c, hc, ?_⟩
    rw [Nat.sub_add_cancel (phasePeriod_pos (phaseFrameRank ι) j)]
    exact h

end Shifts
