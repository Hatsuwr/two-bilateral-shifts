import Shifts.PhaseB3Model
import Shifts.PhaseActualRotations
import Shifts.ConcretePhaseSource
import Shifts.B3Finish

noncomputable section
namespace Shifts
open MeasureTheory Filter Set
open scoped Topology

def phaseConcreteB3Model (n : ℕ) :
    B3.Model phaseCircleS (phaseActualRotations (ι := Fin n)) (n+1) :=
  phaseB3Model n (phaseActualRotations (ι := Fin n)) (phaseActualTarget_eq (ι := Fin n))

abbrev phaseConcreteFourierZero : PhaseL2 := fourierLp 2 0

/-- The scheduled theorem with the circle model, raw filtration, actual target
rotations, normalized Fourier generator and phase source instantiated. The
last frame/approximation bridge and its stage data remain hypotheses. -/
theorem phaseConcrete_exists_scheduled {n : ℕ} (hn : 0 < n)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CommMonoid F]
    (A : ℕ → ℕ → Stage F)
    (hρ : ∀ s, 0 < s → s ≤ n → Tendsto (fun k => (A s k).ρ) atTop (𝓝 0))
    (η : ℝ → ℝ) (hη : ∀ x, 0 < x → 0 < η x) (cost : ℕ → ℕ → ℝ)
    (bridge : ∀ ε : ℕ → ℝ, (∀ k, 0 < ε k) → Tendsto ε atTop (𝓝 0) →
      (∀ s : ℕ, ∀ C : ℝ, ∀ᶠ k in atTop,
        C * ε k * (|cost s k|+1) ≤ η (A s k).tolerance) →
      FrameBridge phaseCircleS phaseConcreteFourierZero (phaseActualRotations (ι := Fin n))
        (phaseConcreteB3Model n).modulus ε (concretePhaseSource (r := n+1) (by omega)) A) :
    ∃ T : PhaseL2 ≃ₗᵢ[ℂ] PhaseL2, ExactOrder phaseCircleS T n ∧ B3.CommonWitness phaseCircleS T n ∧
      InfiniteShift (ampShift T (n+1)) ∧
      ∀ B : Subalgebra ℂ (PhaseL2 →L[ℂ] PhaseL2), op phaseCircleS ∈ B → op T ∈ B →
        ContinuousLinearMap.adjoint (op phaseCircleS) ∈ B →
          sotClosure (B : Set (PhaseL2 →L[ℂ] PhaseL2)) = univ :=
  B3.exists_scheduled (phaseConcreteB3Model n) circleFourierUnitary_generator
    circleFourierUnitary_generator_norm (concretePhaseSource (by omega)) A hρ η hη cost bridge

end Shifts
