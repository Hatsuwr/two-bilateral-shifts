import Shifts.PhaseBoundedL2Metric
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

noncomputable section
namespace Shifts.PhaseBoundedL2
open MeasureTheory Filter Set
open scoped ENNReal

private theorem mul_zero' (f : PhaseBoundedL2) : f * 0 = 0 := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [mul_ae f 0, Lp.coeFn_zero ℂ 2 circleHaar] with x hm h0
  change (f*0).1 x = (0 : PhaseL2) x
  change (f*0).1 x = f.1 x * (0 : PhaseL2) x at hm
  rw [hm, h0, Pi.zero_apply, mul_zero]

private def indicatorOne {s : Set UnitAddCircle} (hs : MeasurableSet s) : PhaseBoundedL2 :=
  ⟨indicatorConstLp 2 hs (measure_ne_top circleHaar _) (1 : ℂ),
    ((memLp_top_const (1 : ℂ)).indicator hs).ae_eq indicatorConstLp_coeFn.symm⟩

private theorem indicatorOne_ae {s : Set UnitAddCircle} (hs : MeasurableSet s) :
    (indicatorOne hs).1 =ᵐ[circleHaar] s.indicator (fun _ => (1 : ℂ)) :=
  indicatorConstLp_coeFn (hs := hs) (hμs := measure_ne_top circleHaar s)

theorem ae_le_one_of_multBound (f : PhaseBoundedL2) (hf : FourierRules.MultBound f 1) :
    ∀ᵐ x ∂circleHaar, ‖f.1 x‖ ≤ 1 := by
  let hm := (Lp.memLp f.1).1
  let g := hm.mk (f.1 : UnitAddCircle → ℂ)
  have hfg : (f.1 : UnitAddCircle → ℂ) =ᵐ[circleHaar] g := hm.ae_eq_mk
  let s := {x | 1 < ‖g x‖}
  have hs : MeasurableSet s := measurableSet_lt measurable_const hm.stronglyMeasurable_mk.measurable.norm
  let u := indicatorOne hs
  have hnorm : ‖f*u‖ ≤ ‖u‖ := by
    have h := hf u 0
    simpa only [mul_zero' f, dist_zero_right, one_mul] using h
  have hu : (u.1 : UnitAddCircle → ℂ) =ᵐ[circleHaar] s.indicator (fun _ => (1 : ℂ)) :=
    indicatorOne_ae hs
  have hle : (fun x => ‖u.1 x‖^2) ≤ᵐ[circleHaar] (fun x => ‖(f*u).1 x‖^2) := by
    filter_upwards [hu, hfg, mul_ae f u] with x hx hgx hp
    change ‖u.1 x‖^2 ≤ ‖(f*u).1 x‖^2
    by_cases hxs : x ∈ s
    · have hgt : 1 < ‖g x‖ := hxs
      rw [hp, hgx, hx, Set.indicator_of_mem hxs, mul_one, norm_one]
      exact pow_le_pow_left₀ (by norm_num) hgt.le _
    · rw [hp, hx, Set.indicator_of_not_mem hxs, mul_zero]
  have hi (v : PhaseL2) : Integrable (fun x => ‖v x‖^2) circleHaar :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp v).1).1 (Lp.memLp v)
  have hEq : (∫ x, ‖u.1 x‖^2 ∂circleHaar) = ∫ x, ‖(f*u).1 x‖^2 ∂circleHaar := by
    apply le_antisymm (integral_mono_ae (hi _) (hi _) hle)
    rw [← phaseL2_norm_sq_integral, ← phaseL2_norm_sq_integral]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm _
  have he := (integral_eq_iff_of_ae_le (hi u.1) (hi (f*u).1) hle).1 hEq
  filter_upwards [hu, hfg, mul_ae f u, he] with x hx hgx hp hsq
  rw [hgx]
  by_contra! hgt
  have hmem : x ∈ s := hgt
  change ‖u.1 x‖^2 = ‖(f*u).1 x‖^2 at hsq
  rw [hp, hgx, hx, Set.indicator_of_mem hmem, mul_one, norm_one] at hsq
  nlinarith [norm_nonneg (g x)]

end Shifts.PhaseBoundedL2
