import Shifts.PhaseB6Unconditional
import Shifts.SeparableDescent
import Shifts.UnitaryOrder
import Shifts.UnitaryDensity

/-! # Two bilateral shifts separate all positive finite orders

The first shift can be prescribed. The descent lemma applies to an arbitrary
unitary on a separable complex Hilbert space and any positive finite amplification.
The weakly closed algebra result is a corollary of the same construction.
-/

noncomputable section
namespace Shifts
open Set
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Descend infinite multiplicity from a finite diagonal sum to the original unitary. -/
theorem multiplicity_descent [TopologicalSpace.SeparableSpace H]
    {r : ℕ} (hr : 0 < r) (T : H ≃ₗᵢ[ℂ] H)
    (h : InfiniteShift (ampShift T r)) : InfiniteShift T := by
  letI : TopologicalSpace.SeparableSpace PhaseL2 := phaseB6_ambient.1
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  exact Transport.descent phaseB6_ambient.2.1 (phaseB5Descent_unconditional n) T h

/-- The prescribed first shift and the single unamplified second shift realize
all conclusions. The basis displays countably many bilateral orbits. -/
theorem prescribed_shift (S : H ≃ₗᵢ[ℂ] H) (hS : SimpleShift S) {n : ℕ} (hn : 0 < n) :
    (∃ K : Submodule ℂ H, Wold.IsBilateralWith S K ∧ Module.finrank ℂ K = 1) ∧
    ∃ T : H ≃ₗᵢ[ℂ] H, InfiniteShift T ∧
      (∃ K : Submodule ℂ H, Wold.IsBilateralWith T K ∧ Nonempty (HilbertBasis ℕ ℂ K)) ∧
      (∃ B : HilbertBasis (ℤ × ℕ) ℂ H, ∀ i j, T (B (i,j)) = B (i+1,j)) ∧
      ExactOrder S T n ∧ B3.CommonWitness S T n ∧
      ∀ B : Subalgebra ℂ (H →L[ℂ] H), op S ∈ B → op T ∈ B →
        ContinuousLinearMap.adjoint (op S) ∈ B →
          sotClosure (B : Set (H →L[ℂ] H)) = univ := by
  have hFrame := phaseB4_squareFrame_of_tuple (phaseB4TupleConstantRange_of_finite_coeffBase n)
  obtain ⟨h0, V, hv, he, hw, hd⟩ :=
    phaseB6_of_interfaces hn hFrame (phaseB5Descent_unconditional n)
  obtain ⟨J, hj⟩ := Transport.simple h0 hS
  obtain ⟨e, hu, hg⟩ := hS
  letI : TopologicalSpace.SeparableSpace H := hg.separable
  have ht := Transport.intertwines J V
  have hi := Transport.infinite ht hv
  obtain ⟨K, hk, ⟨b⟩⟩ := hi.exists_nat_hilbertBasis
  exact ⟨hg.simple hu, Transport.move J V, hi, ⟨K, hk, ⟨b⟩⟩,
    b6_bilateral_orbit_basis hk b, Transport.order hj ht he,
    Transport.common hj ht hw, Transport.dense hj ht hd⟩

/-- The original target from Models.lean, with no extra assumptions. -/
theorem shiftSeparation (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] : ShiftSeparation E := by
  intro S hs n hn
  obtain ⟨_, T, ht, _, _, he, _⟩ := prescribed_shift S hs hn
  exact ⟨T, ht, he⟩

/-- On every separable infinite-dimensional complex Hilbert space one can
fix the first shift once for all orders. -/
theorem exists_simple_shift [TopologicalSpace.SeparableSpace H]
    (hi : ¬ FiniteDimensional ℂ H) : ∃ S : H ≃ₗᵢ[ℂ] H, SimpleShift S := by
  letI : TopologicalSpace.SeparableSpace PhaseL2 := phaseB6_ambient.1
  obtain ⟨a⟩ := Transport.coordinates phaseB6_ambient.2.1
  obtain ⟨b⟩ := Transport.coordinates hi
  let J := a.trans b.symm
  let S := Transport.move J phaseCircleS
  have hj := Transport.intertwines J phaseCircleS
  refine ⟨S, J phaseConcreteFourierZero, ?_, ?_⟩
  · rw [J.norm_map, circleFourierUnitary_generator_norm]
  · intro y
    obtain ⟨x, rfl⟩ := J.surjective y
    have ht := (circleFourierUnitary_generator x).map J J.continuous
    change HasSum (fun k : ℤ => ⟪(Transport.move J phaseCircleS ^ k) (J phaseConcreteFourierZero),
      J x⟫_ℂ • (Transport.move J phaseCircleS ^ k) (J phaseConcreteFourierZero)) (J x)
    simpa only [Function.comp_def, map_smul, ← Transport.powers hj, J.inner_map_map] using ht

theorem exists_shift_pair [TopologicalSpace.SeparableSpace H] (hi : ¬ FiniteDimensional ℂ H) :
    ∃ S : H ≃ₗᵢ[ℂ] H, SimpleShift S ∧ ∀ n : ℕ, 0 < n →
      ∃ T : H ≃ₗᵢ[ℂ] H, InfiniteShift T ∧ ExactOrder S T n ∧ B3.CommonWitness S T n := by
  obtain ⟨S, hs⟩ := exists_simple_shift hi
  refine ⟨S, hs, fun n hn => ?_⟩
  obtain ⟨_, T, ht, _, _, he, hw, _⟩ := prescribed_shift S hs hn
  exact ⟨T, ht, he, hw⟩

/-- The WOT-closed existence assertion follows from the two-shift theorem,
independently of the separate finite-block construction. -/
theorem weaklyClosed_separation [TopologicalSpace.SeparableSpace H]
    (hi : ¬ FiniteDimensional ℂ H) {n : ℕ} (hn : 0 < n) :
    ∃ A : Subalgebra ℂ (H →L[ℂ] H),
      wotClosure (A : Set (H →L[ℂ] H)) = (A : Set (H →L[ℂ] H)) ∧
      TransitiveAt (A : Set (H →L[ℂ] H)) n ∧
      ¬ TransitiveAt (A : Set (H →L[ℂ] H)) (n+1) := by
  obtain ⟨S, _, hp⟩ := exists_shift_pair hi
  obtain ⟨T, _, he, _⟩ := hp n hn
  exact ⟨wotAlgebra (pairAlg S T), wotClosure_idem (pairAlg S T : Set (H →L[ℂ] H)),
    he.consequences.1, he.consequences.2.1⟩

end Shifts
