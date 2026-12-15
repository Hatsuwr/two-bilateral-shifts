import Shifts.PhaseLaurentSpectralFactor
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
namespace Shifts
open MeasureTheory
open Polynomial
open scoped InnerProductSpace ComplexConjugate

local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

theorem phaseCircleHaar_pow_integral (n : ℕ) (hn : 0 < n) :
    (∫ x, circleCoord x ^ n ∂circleHaar) = 0 := by
  have hn' : (0 : ℤ) ≠ (n : ℤ) := by omega
  have h := (orthonormal_fourier (T := (1 : ℝ))).2 hn'
  change ⟪fourierLp 2 0, fourierLp 2 (n : ℤ)⟫_ℂ = 0 at h
  rw [show ⟪fourierLp 2 0, fourierLp 2 (n : ℤ)⟫_ℂ =
      ∫ x, fourier (T := (1 : ℝ)) (n : ℤ) x * conj (fourier (T := (1 : ℝ)) 0 x) ∂circleHaar
    from ContinuousMap.inner_toLp circleHaar (fourier 0) (fourier (n : ℤ))] at h
  refine (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)).trans h
  rw [fourier_zero, map_one, mul_one, phaseFourier_zpow (n : ℤ) x, zpow_natCast]

theorem phaseL2_norm_sq_integral (f : PhaseL2) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂circleHaar := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), MeasureTheory.L2.inner_def]
  rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) f f)]
  congr 1
  funext x
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) (f x)).symm

def phaseAnalyticEvalContinuous (P : ℂ[X]) : C(UnitAddCircle, ℂ) :=
  ⟨fun x => P.eval (circleCoord x), P.continuous.comp circleCoord.continuous⟩

def phaseAnalyticEvalLp (P : ℂ[X]) : PhaseL2 :=
  phaseContinuousToL2 (phaseAnalyticEvalContinuous P)

theorem phaseAnalyticEvalLp_ae (P : ℂ[X]) : phaseAnalyticEvalLp P =ᵐ[circleHaar]
    fun x => P.eval (circleCoord x) :=
  ContinuousMap.coeFn_toLp circleHaar (phaseAnalyticEvalContinuous P)

theorem phaseL2_dist_eval_integral (f : PhaseL2) (P : ℂ[X]) :
    dist f (phaseAnalyticEvalLp P) =
      Real.sqrt (∫ x, ‖f x - P.eval (circleCoord x)‖^2 ∂circleHaar) := by
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (f - phaseAnalyticEvalLp P)),
    phaseL2_norm_sq_integral]
  congr 1
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub f (phaseAnalyticEvalLp P), phaseAnalyticEvalLp_ae P] with x h hP
  rw [h, Pi.sub_apply, hP]

theorem phaseL2_clip_ae (f : PhaseL2) (hf : ∀ᵐ x ∂circleHaar, ‖f x‖ ≤ 1) :
    (fun x => phaseRadialClip (f x)) =ᵐ[circleHaar] f :=
  hf.mono fun _ hx => phaseRadialClip_eq_of_norm_le hx


theorem phaseL2_clip_aestronglyMeasurable (f : PhaseL2) :
    AEStronglyMeasurable (fun x => phaseRadialClip (f x)) circleHaar :=
  phaseRadialClip_continuous.comp_aestronglyMeasurable (Lp.memLp f).1

theorem phaseL2_clip_eval_sq (f : PhaseL2) (hf : ∀ᵐ x ∂circleHaar, ‖f x‖ ≤ 1)
    (P : ℂ[X]) :
    (∫ x, ‖phaseRadialClip (f x) - P.eval (circleCoord x)‖ ^ 2 ∂circleHaar) =
      (dist f (phaseAnalyticEvalLp P))^2 := by
  rw [dist_eq_norm, phaseL2_norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [phaseL2_clip_ae f hf, Lp.coeFn_sub f (phaseAnalyticEvalLp P),
    phaseAnalyticEvalLp_ae P] with x hclip h hx
  rw [hclip, h, Pi.sub_apply, hx]

end Shifts
