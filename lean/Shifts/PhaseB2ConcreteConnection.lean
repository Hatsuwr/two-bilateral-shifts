import Shifts.PhaseB2HaarAssembly
import Shifts.BoundedAnalyticConcrete

noncomputable section
namespace Shifts
open MeasureTheory Polynomial

def phaseGeminiHaar : CircleHaarModel UnitAddCircle circleHaar where
  prob := inferInstance
  z := circleCoord
  z_meas := circleCoord.continuous.measurable
  z_norm := circleCoord_norm
  z_orth := phaseCircleHaar_pow_integral

theorem phaseGeminiHaar_kernel (δ : ℝ) : PhaseB2HaarKernel δ (b2Tolerance δ) := by
  intro f hfm hfn hδ P hP R hR hlow hhigh c hc roots hr b he hdom
  exact phaseGeminiHaar.bounded_analytic_poly_of_exterior_factor hfm hfn hδ
    hP hR hlow hhigh hc hr he hdom

theorem phaseB2_actual_scalar (δ : ℝ) (hδ : 0 < δ)
    (f : PhaseL2) (hf : ∀ᵐ x ∂circleHaar, ‖f x‖ ≤ 1)
    (P : ℂ[X]) (hP : dist f (phaseAnalyticEvalLp P) ≤ 2 * b2Tolerance δ) :
    ∃ Q : ℂ[X], (∀ z : ℂ, ‖z‖ = 1 → ‖Q.eval z‖ ≤ 1) ∧
      (∀ᵐ x ∂circleHaar, ‖phaseAnalyticEvalLp Q x‖ ≤ 1) ∧
      dist f (phaseAnalyticEvalLp Q) ≤ δ :=
  phaseB2_approx_from_kernel hδ (b2Tolerance_pos hδ) (phaseGeminiHaar_kernel δ) f hf P hP

end Shifts
