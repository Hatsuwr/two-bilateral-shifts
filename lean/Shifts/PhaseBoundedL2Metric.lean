import Shifts.PhaseBoundedL2
import Shifts.Determinant

noncomputable section
namespace Shifts.PhaseBoundedL2
open MeasureTheory Filter
open scoped ENNReal

theorem exists_ae_bound (f : PhaseBoundedL2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂circleHaar, ‖f.1 x‖ ≤ C := by
  have h := f.bounded.eLpNorm_lt_top
  rw [eLpNorm_exponent_top] at h
  let C := (eLpNormEssSup (f.1 : UnitAddCircle → ℂ) circleHaar).toNNReal
  refine ⟨C, NNReal.coe_nonneg _, ?_⟩
  filter_upwards [coe_nnnorm_ae_le_eLpNormEssSup (f.1 : UnitAddCircle → ℂ) circleHaar] with x hx
  have hx' : (‖f.1 x‖₊ : ℝ≥0∞) ≤ (C : ℝ≥0∞) := by
    simpa only [C, ENNReal.coe_toNNReal h.ne] using hx
  exact_mod_cast (ENNReal.coe_le_coe.1 hx')

theorem mul_sub_eq (f g h : PhaseBoundedL2) : f * (g-h) = f*g - f*h := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [mul_ae f (g-h), mul_ae f g, mul_ae f h, Lp.coeFn_sub g.1 h.1,
    Lp.coeFn_sub (f*g).1 (f*h).1] with x hl hg hh hgh hr
  change (f * (g-h)).1 x = ((f*g).1 - (f*h).1) x
  rw [hl, hr, Pi.sub_apply, hg, hh]
  change f.1 x * (g.1 - h.1) x = _
  rw [hgh, Pi.sub_apply, mul_sub]

theorem multBound_of_ae_le (f : PhaseBoundedL2) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ᵐ x ∂circleHaar, ‖f.1 x‖ ≤ C) : FourierRules.MultBound f C := by
  intro g h
  rw [dist_eq_norm, dist_eq_norm, ← mul_sub_eq]
  change ‖(f*(g-h)).1‖ ≤ C * ‖(g-h).1‖
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [mul_ae f (g-h), hf] with x hx hb
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

theorem continuous_mul_const (g : PhaseBoundedL2) : Continuous (fun f : PhaseBoundedL2 => f*g) := by
  obtain ⟨C, hC, h⟩ := exists_ae_bound g
  have hb := multBound_of_ae_le g hC h
  have hl : LipschitzWith ⟨C, hC⟩ (fun f : PhaseBoundedL2 => f*g) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simpa [mul_comm x g, mul_comm y g] using hb x y
  exact hl.continuous

end Shifts.PhaseBoundedL2
