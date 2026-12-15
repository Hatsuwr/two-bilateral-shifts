import Shifts.PhaseB4SquareFrameAdapter

noncomputable section
namespace Shifts
open Set

/-- The concrete ambient Hilbert space is separable and infinite-dimensional,
and its first shift has a one-dimensional bilateral wandering space. -/
theorem phaseB6_ambient :
    TopologicalSpace.SeparableSpace PhaseL2 ∧ ¬ FiniteDimensional ℂ PhaseL2 ∧
    ∃ K : Submodule ℂ PhaseL2, Wold.IsBilateralWith phaseCircleS K ∧
      Module.finrank ℂ K = 1 :=
  ⟨circleFourierUnitary_generator.separable,
    circleFourierUnitary_generator.infinite circleFourierUnitary_generator_norm,
    circleFourierUnitary_generator.simple circleFourierUnitary_generator_norm⟩

/-- Remaining B5 interface. The implication is used on the same T that
has the recovered algebra and witness, not on a separately chosen shift. -/
def PhaseB5Descent (n : ℕ) : Prop :=
  ∀ T : PhaseL2 ≃ₗᵢ[ℂ] PhaseL2, InfiniteShift (ampShift T (n+1)) → InfiniteShift T

theorem phaseB6_of_interfaces {n : ℕ} (hn : 0 < n)
    (hFrame : PhaseB4SquareFrameExistence n) (hDescent : PhaseB5Descent n) :
    SimpleShift phaseCircleS ∧
    ∃ T : PhaseL2 ≃ₗᵢ[ℂ] PhaseL2,
      InfiniteShift T ∧ ExactOrder phaseCircleS T n ∧ B3.CommonWitness phaseCircleS T n ∧
      ∀ B : Subalgebra ℂ (PhaseL2 →L[ℂ] PhaseL2), op phaseCircleS ∈ B → op T ∈ B →
        ContinuousLinearMap.adjoint (op phaseCircleS) ∈ B →
          sotClosure (B : Set (PhaseL2 →L[ℂ] PhaseL2)) = univ := by
  refine ⟨⟨phaseConcreteFourierZero, circleFourierUnitary_generator_norm,
    circleFourierUnitary_generator⟩, ?_⟩
  obtain ⟨T, hexact, hwitness, hamp, hdense⟩ := phaseConcrete_of_squareFrameExistence hn hFrame
  exact ⟨T, hDescent T hamp, hexact, hwitness, hdense⟩

end Shifts
