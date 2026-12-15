import Shifts.GeneralTheorem
import Shifts.SimpleModel

/-! Theorem 1 in the manuscript, with the adjoint and both distances explicit. -/

noncomputable section
namespace Shifts

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Fix any multiplicity-one bilateral shift S. The same T has countably
infinite multiplicity and realizes both the approximation and its obstruction. -/
theorem two_bilateral_shifts (S : H ≃ₗᵢ[ℂ] H)
    (hS : ∃ K : Submodule ℂ H, Wold.IsBilateralWith S K ∧ Module.finrank ℂ K = 1)
    {n : ℕ} (hn : 0 < n) :
    ∃ T : H ≃ₗᵢ[ℂ] H,
      (∃ K : Submodule ℂ H, Wold.IsBilateralWith T K ∧ Nonempty (HilbertBasis ℕ ℂ K)) ∧
      (∃ b : HilbertBasis (ℤ × ℕ) ℂ H, ∀ i j, T (b (i,j)) = b (i+1,j)) ∧
      let A := (pairAlg S T : Set (H →L[ℂ] H))
      let W := wotClosure A
      TransitiveAt A n ∧ ¬ TransitiveAt W (n+1) ∧
      (∃ x : Fin (n+1) → H, LinearIndependent ℂ x ∧ (∑ i, ‖x i‖^2) = 1 ∧
        IsLeast ((fun B : H →L[ℂ] H =>
          ∑ i, ‖B (x i) - ContinuousLinearMap.adjoint (op S) (x i)‖^2) '' W) 1) ∧
      Metric.infDist (ContinuousLinearMap.adjoint (op S)) W = 1 := by
  obtain ⟨_, T, _, hk, hb, he, _⟩ := prescribed_shift S ((simpleShift_iff_rank_one S).mpr hS) hn
  refine ⟨T, hk, hb, ?_⟩
  rw [adjoint_op]
  exact he

/-- The existence conclusion on a concrete nontrivial space, with no
hypotheses concerning the space or the construction. -/
theorem weaklyClosed_separation_unconditional {n : ℕ} (hn : 0 < n) :
    TopologicalSpace.SeparableSpace PhaseL2 ∧ ¬ FiniteDimensional ℂ PhaseL2 ∧
    ∃ A : Subalgebra ℂ (PhaseL2 →L[ℂ] PhaseL2),
      wotClosure (A : Set (PhaseL2 →L[ℂ] PhaseL2)) = (A : Set (PhaseL2 →L[ℂ] PhaseL2)) ∧
      TransitiveAt (A : Set (PhaseL2 →L[ℂ] PhaseL2)) n ∧
      ¬ TransitiveAt (A : Set (PhaseL2 →L[ℂ] PhaseL2)) (n+1) := by
  letI : TopologicalSpace.SeparableSpace PhaseL2 := phaseB6_ambient.1
  exact ⟨phaseB6_ambient.1, phaseB6_ambient.2.1, weaklyClosed_separation phaseB6_ambient.2.1 hn⟩

end Shifts
