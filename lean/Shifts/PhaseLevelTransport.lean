import Shifts.PhaseHilbertHardy

noncomputable section
namespace Shifts
open scoped InnerProductSpace
variable {I : Type*} [Fintype I]

def phaseTransportLevel (F : PhaseHilbertFamily I ≃ₗᵢ[ℂ] PhaseHilbertFamily I) (l : ℤ) :
    Submodule ℂ (PhaseHilbertFamily I) :=
  (phaseHilbertHardy l).comap F.symm.toLinearEquiv.toLinearMap

theorem phaseTransportLevel_closed (F : PhaseHilbertFamily I ≃ₗᵢ[ℂ] PhaseHilbertFamily I) (l : ℤ) :
    IsClosed (phaseTransportLevel F l : Set (PhaseHilbertFamily I)) :=
  (phaseHilbertHardy_closed l).preimage F.symm.continuous

theorem phaseTransportLevel_nested (F : PhaseHilbertFamily I ≃ₗᵢ[ℂ] PhaseHilbertFamily I) (l : ℤ) :
    phaseTransportLevel F (l+1) ≤ phaseTransportLevel F l :=
  fun _ hf => phaseHilbertHardy_anti (by omega : l ≤ l+1) hf

theorem phaseTransportLevel_separated (F : PhaseHilbertFamily I ≃ₗᵢ[ℂ] PhaseHilbertFamily I)
    (f : PhaseHilbertFamily I) (hf : ∀ n : ℕ, f ∈ phaseTransportLevel F n) : f = 0 := by
  apply F.symm.injective
  rw [map_zero]
  exact phaseHilbertHardy_separated (F.symm f) hf

theorem phaseTransportLevel_dense (F : PhaseHilbertFamily I ≃ₗᵢ[ℂ] PhaseHilbertFamily I) :
    Dense {f : PhaseHilbertFamily I | ∃ n : ℕ, f ∈ phaseTransportLevel F (-(n : ℤ))} :=
  (phaseHilbertHardy_dense (I := I)).preimage F.symm.toHomeomorph.isOpenMap

theorem phaseTransportLevel_witness (F : PhaseHilbertFamily I ≃ₗᵢ[ℂ] PhaseHilbertFamily I)
    (i : I) (l : ℤ) :
    ∃ f ∈ phaseTransportLevel F l, f ∈ (phaseTransportLevel F (l+1))ᗮ ∧ f ≠ 0 := by
  obtain ⟨v, hv, ho, hn⟩ := phaseHilbertHardy_witness i l
  refine ⟨F v, ?_, (Submodule.mem_orthogonal' _ _).2 ?_, ?_⟩
  · change F.symm (F v) ∈ phaseHilbertHardy l
    simpa using hv
  · intro g hg
    rw [← F.apply_symm_apply g, F.inner_map_map]
    exact (Submodule.mem_orthogonal' _ _).1 ho _ hg
  · intro h
    exact hn (F.injective (h.trans F.map_zero.symm))


theorem phaseTransportLevel_advance
    (F : PhaseHilbertFamily I ≃ₗᵢ[ℂ] PhaseHilbertFamily I)
    (U T : PhaseHilbertFamily I → PhaseHilbertFamily I)
    (h : ∀ f, U (F f) = F (T f))
    (ht : ∀ l f, f ∈ phaseHilbertHardy l → T f ∈ phaseHilbertHardy (l+1))
    (l : ℤ) (f : PhaseHilbertFamily I) (hf : f ∈ phaseTransportLevel F l) :
    U f ∈ phaseTransportLevel F (l+1) := by
  have he := h (F.symm f)
  rw [F.apply_symm_apply] at he
  change F.symm (U f) ∈ phaseHilbertHardy (l+1)
  rw [he, F.symm_apply_apply]
  exact ht l (F.symm f) hf

end Shifts
