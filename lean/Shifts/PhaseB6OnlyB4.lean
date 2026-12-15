import Shifts.B5StreamingFrame

noncomputable section
namespace Shifts
open Set

/-- Track B now has a single explicit remaining assumption: the actual
square-frame theorem. The same unamplified T supplies all conclusions. -/
theorem phaseB6_countable_of_squareFrame {n : ℕ} (hn : 0 < n)
    (hFrame : PhaseB4SquareFrameExistence n) :
    (∃ K : Submodule ℂ PhaseL2, Wold.IsBilateralWith phaseCircleS K ∧ Module.finrank ℂ K = 1) ∧
    ∃ T : PhaseL2 ≃ₗᵢ[ℂ] PhaseL2,
      (∃ K : Submodule ℂ PhaseL2, Wold.IsBilateralWith T K ∧ Nonempty (HilbertBasis ℕ ℂ K)) ∧
      (∃ B : HilbertBasis (ℤ × ℕ) ℂ PhaseL2, ∀ i j, T (B (i,j)) = B (i+1,j)) ∧
      ExactOrder phaseCircleS T n ∧ B3.CommonWitness phaseCircleS T n ∧
      ∀ B : Subalgebra ℂ (PhaseL2 →L[ℂ] PhaseL2), op phaseCircleS ∈ B → op T ∈ B →
        ContinuousLinearMap.adjoint (op phaseCircleS) ∈ B →
        sotClosure (B : Set (PhaseL2 →L[ℂ] PhaseL2)) = univ :=
  phaseB6_countable_of_interfaces hn hFrame (phaseB5Descent_unconditional n)

end Shifts
