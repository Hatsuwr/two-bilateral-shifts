import Shifts.PhaseB6CountableEndpoint

noncomputable section
namespace Shifts

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Exact coordinate form of the forward shift in an orbit Hilbert basis. -/
theorem b6_orbit_repr_shift
    {T : E ≃ₗᵢ[ℂ] E} (B : HilbertBasis (ℤ × ℕ) ℂ E)
    (hB : ∀ i j, T (B (i,j)) = B (i+1,j)) (x : E) (i : ℤ) (j : ℕ) :
    B.repr (T x) (i,j) = B.repr x (i-1,j) := by
  have hprev : T (B (i-1,j)) = B (i,j) := by
    simpa using hB (i-1) j
  rw [B.repr_apply_apply, B.repr_apply_apply, ← hprev, T.inner_map_map]

/-- On the amplified space used by B5, a countably infinite bilateral
orbit basis already exists before passage to the circle model. -/
theorem phaseB5_amp_orbit_coordinates {T : PhaseL2 ≃ₗᵢ[ℂ] PhaseL2} {r : ℕ}
    (h : InfiniteShift (ampShift T r)) :
    ∃ B : HilbertBasis (ℤ × ℕ) ℂ (PhaseHilbertFamily (Fin r)),
      ∀ (x : PhaseHilbertFamily (Fin r)) (i : ℤ) (j : ℕ),
        B.repr (ampShift T r x) (i,j) = B.repr x (i-1,j) := by
  letI : TopologicalSpace.SeparableSpace PhaseL2 := phaseB6_ambient.1
  haveI : TopologicalSpace.SeparableSpace (PhaseHilbertFamily (Fin r)) := by
    change TopologicalSpace.SeparableSpace (Fin r → PhaseL2)
    infer_instance
  haveI : CompleteSpace (PhaseHilbertFamily (Fin r)) := by
    change CompleteSpace (Fin r → PhaseL2)
    infer_instance
  obtain ⟨K, hK, ⟨b⟩⟩ := h.exists_nat_hilbertBasis
  obtain ⟨B, hB⟩ := b6_bilateral_orbit_basis hK b
  exact ⟨B, b6_orbit_repr_shift B hB⟩

end Shifts
