import Shifts.B6CountableHilbertBasis
import Shifts.PhaseB6Interface
import Shifts.B6BilateralOrbitBasis

noncomputable section
namespace Shifts
open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [TopologicalSpace.SeparableSpace E]

/-- Countably infinite multiplicity, expressed by a natural-number-indexed
Hilbert basis of the actual wandering subspace. This is not B5 descent. -/
theorem InfiniteShift.exists_nat_hilbertBasis {T : E ≃ₗᵢ[ℂ] E} (h : InfiniteShift T) :
    ∃ K : Submodule ℂ E, Wold.IsBilateralWith T K ∧ Nonempty (HilbertBasis ℕ ℂ K) := by
  obtain ⟨K, hK, hKinf⟩ := h
  exact ⟨K, hK, b6_nat_hilbertBasis_of_closed K hK.1 hKinf⟩

/-- Expanded B6 witness, retaining countably infinite multiplicity on the
same unamplified T as the forward-algebra and backward-witness conclusions. -/
theorem phaseB6_countable_of_interfaces {n : ℕ} (hn : 0 < n)
    (hFrame : PhaseB4SquareFrameExistence n) (hDescent : PhaseB5Descent n) :
    (∃ K : Submodule ℂ PhaseL2, Wold.IsBilateralWith phaseCircleS K ∧ Module.finrank ℂ K = 1) ∧
    ∃ T : PhaseL2 ≃ₗᵢ[ℂ] PhaseL2,
      (∃ K : Submodule ℂ PhaseL2, Wold.IsBilateralWith T K ∧ Nonempty (HilbertBasis ℕ ℂ K)) ∧
      (∃ B : HilbertBasis (ℤ × ℕ) ℂ PhaseL2, ∀ i j, T (B (i,j)) = B (i+1,j)) ∧
      ExactOrder phaseCircleS T n ∧ B3.CommonWitness phaseCircleS T n ∧
      ∀ B : Subalgebra ℂ (PhaseL2 →L[ℂ] PhaseL2), op phaseCircleS ∈ B → op T ∈ B →
        ContinuousLinearMap.adjoint (op phaseCircleS) ∈ B →
          sotClosure (B : Set (PhaseL2 →L[ℂ] PhaseL2)) = univ := by
  letI : TopologicalSpace.SeparableSpace PhaseL2 := phaseB6_ambient.1
  obtain ⟨_, T, hT, horder, hwitness, hdense⟩ := phaseB6_of_interfaces hn hFrame hDescent
  obtain ⟨K, hK, ⟨b⟩⟩ := hT.exists_nat_hilbertBasis
  exact ⟨phaseB6_ambient.2.2, T, ⟨K, hK, ⟨b⟩⟩, b6_bilateral_orbit_basis hK b,
    horder, hwitness, hdense⟩

end Shifts
