import Shifts.PhaseBoundedL2Rotation
import Shifts.PhaseBoundedL2MultBound
import Shifts.PhaseB2ConcreteConnection

noncomputable section
namespace Shifts.PhaseBoundedL2
open MeasureTheory

/-- The pure scalar B2 contract on the actual bounded part of L². -/
def scalarBoundedApprox (a : UnitAddCircle) : ScalarBoundedApprox (circleModel a) where
  approx := by
    intro δ hδ f hf hnear
    obtain ⟨P, hP⟩ := hnear
    have hD : dist f.1 (phaseAnalyticEvalLp P) ≤ 2 * b2Tolerance δ := hP
    obtain ⟨Q, _, hQ, hdist⟩ := phaseB2_actual_scalar δ hδ f.1 (ae_le_one_of_multBound f hf) P hD
    refine ⟨Q, multBound_of_ae_le (evalBounded Q) (by norm_num) hQ, hdist⟩

end Shifts.PhaseBoundedL2
