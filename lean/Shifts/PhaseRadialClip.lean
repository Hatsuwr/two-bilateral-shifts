import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Basic

noncomputable section

namespace Shifts

/-- Radial clipping onto the closed disk, used before uniform approximation. -/
def phaseRadialClip (z : ℂ) : ℂ := (max 1 ‖z‖)⁻¹ • z

theorem phaseRadialClip_continuous : Continuous phaseRadialClip := by
  unfold phaseRadialClip
  exact ((continuous_const.max continuous_norm).inv₀ (fun z =>
    ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left (1 : ℝ) ‖z‖)))).smul continuous_id

theorem phaseRadialClip_norm_le (z : ℂ) : ‖phaseRadialClip z‖ ≤ 1 := by
  have hp : 0 < max (1 : ℝ) ‖z‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [phaseRadialClip, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hp.le),
    inv_mul_eq_div, div_le_one hp]
  exact le_max_right _ _

theorem phaseRadialClip_eq_of_norm_le {z : ℂ} (h : ‖z‖ ≤ 1) : phaseRadialClip z = z := by
  rw [phaseRadialClip, max_eq_left h, inv_one, one_smul]

theorem phaseRadialClip_sub_self {z : ℂ} (h : 1 ≤ ‖z‖) :
    ‖phaseRadialClip z - z‖ = ‖z‖ - 1 := by
  have hp : 0 < ‖z‖ := zero_lt_one.trans_le h
  have hi : ‖z‖⁻¹ ≤ 1 := (inv_le_one₀ hp).2 h
  rw [phaseRadialClip, max_eq_right h]
  calc
    _ = ‖(‖z‖⁻¹ - (1 : ℝ)) • z‖ := by rw [sub_smul, one_smul]
    _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hi),
      neg_sub, sub_mul, one_mul, inv_mul_cancel₀ hp.ne']

theorem phaseRadialClip_error (z w : ℂ) (hw : ‖w‖ ≤ 1) :
    ‖phaseRadialClip z - w‖ ≤ 2 * ‖z-w‖ := by
  by_cases hz : ‖z‖ ≤ 1
  · rw [phaseRadialClip_eq_of_norm_le hz]
    linarith [norm_nonneg (z-w)]
  · have h : ‖phaseRadialClip z - w‖ ≤ ‖phaseRadialClip z - z‖ + ‖z - w‖ := by
      calc
        _ = ‖(phaseRadialClip z-z) + (z-w)‖ := by rw [sub_add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
    rw [phaseRadialClip_sub_self (le_of_not_ge hz)] at h
    have hv := norm_sub_norm_le z w
    linarith

end Shifts
