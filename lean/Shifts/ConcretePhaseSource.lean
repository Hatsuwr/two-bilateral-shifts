import Shifts.Analytic
import Shifts.ConcreteStepPhase

noncomputable section
open Filter
open scoped ENNReal

namespace Shifts

private theorem mass_mono_delta {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {d e : ℝ≥0∞} {f : Ω → ℂ} {c : ℂ}
    (h : d ≤ e) (hm : Phase.Mass μ e f c) : Phase.Mass μ d f c := by
  obtain ⟨A, hA, he, hc⟩ := hm
  exact ⟨A, hA, h.trans he, hc⟩

/-- Supplies the actual B1 source to the existing determinant test interface.
The subsequent determinant/frame hypotheses are not asserted here. -/
def concretePhaseSource {r : ℕ} (hr : 2 ≤ r) : PhaseSource circleHaar r where
  C := concretePhaseRatio r (concretePhaseRoot r) (concretePhaseRoot_pow (by omega))
  ξ := concretePhaseRoot r
  δ := ENNReal.ofReal (3 / 10)
  horder := concretePhaseRoot_complex_order (by omega)
  hδ := ENNReal.ofReal_pos.mpr (by norm_num)
  hc k := (concretePhaseRatio_measurable r (concretePhaseRoot r) _ k).aestronglyMeasurable
  hn k := Eventually.of_forall (concretePhaseRatio_norm r (concretePhaseRoot r) _ k)
  hm := Eventually.of_forall fun k => by
    obtain ⟨_, h1, hξ⟩ := concretePhaseSequence_two_masses hr k
    exact ⟨mass_mono_delta (ENNReal.ofReal_le_ofReal (by norm_num)) h1, hξ⟩

end Shifts
