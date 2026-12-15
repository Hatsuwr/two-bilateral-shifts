import Shifts.PhaseBoundedL2FrameInputs
import Shifts.PhaseRecoveredBoundary

noncomputable section
namespace Shifts
open MeasureTheory Filter Set
open scoped Topology

def phaseFrameStage (n s k : ℕ) : Stage PhaseBoundedL2 :=
  PhaseBoundedL2.determinantStage s (phasePeriod (n+1) k)
    (((phaseConcreteB3Model n).modulus k + (phaseActualRawData (ι := Fin n) k).m)*s)
    (phaseActualAngle (Fin n) k) (1 / ((k:ℝ) + 1))
    (phasePeriod_pos (n+1) k) (by positivity)

theorem phaseFrameStage_radius (n s : ℕ) :
    Tendsto (fun k => (phaseFrameStage n s k).ρ) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- Given only the actual wandering-frame implication, discharge the
remaining construction parameters on the concrete circle. -/
theorem phaseConcrete_of_frameBridge {n : ℕ} (hn : 0 < n)
    (bridge : ∀ ε : ℕ → ℝ, (∀ k, 0 < ε k) → Tendsto ε atTop (𝓝 0) →
      (∀ s : ℕ, ∀ C : ℝ, ∀ᶠ k in atTop,
        C * ε k ≤ b2Tolerance (phaseFrameStage n s k).tolerance) →
      FrameBridge phaseCircleS phaseConcreteFourierZero (phaseActualRotations (ι := Fin n))
        (phaseConcreteB3Model n).modulus ε (concretePhaseSource (r := n+1) (by omega)) (phaseFrameStage n)) :
    ∃ T : PhaseL2 ≃ₗᵢ[ℂ] PhaseL2, ExactOrder phaseCircleS T n ∧ B3.CommonWitness phaseCircleS T n ∧
      InfiniteShift (ampShift T (n+1)) ∧
      ∀ B : Subalgebra ℂ (PhaseL2 →L[ℂ] PhaseL2), op phaseCircleS ∈ B → op T ∈ B →
        ContinuousLinearMap.adjoint (op phaseCircleS) ∈ B →
          sotClosure (B : Set (PhaseL2 →L[ℂ] PhaseL2)) = univ := by
  apply phaseConcrete_exists_scheduled hn (phaseFrameStage n) (fun s _ _ => phaseFrameStage_radius n s)
    b2Tolerance (fun _ => b2Tolerance_pos) (fun _ _ => 0)
  intro ε hpos hlim hcost
  apply bridge ε hpos hlim
  intro s C
  simpa only [abs_zero, zero_add, mul_one] using hcost s C

end Shifts
