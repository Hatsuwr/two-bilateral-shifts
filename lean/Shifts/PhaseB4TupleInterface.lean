import Shifts.PhaseB4FromConstantRange
import Shifts.B4Span

noncomputable section
namespace Shifts

/-- Pure finite-fibre construction, at the tuple interface used by the
rank-one coefficient tests. Nothing about the analytic approximants or
the wandering columns is needed for this remaining ingredient. -/
def PhaseB4TupleConstantRange (n : ℕ) : Prop :=
  ∀ D : Submodule ℂ (Fin n → PhaseL2),
    (∀ C : PhaseL2 →L[ℂ] PhaseL2, Preserves D C) →
    ∃ (s : ℕ) (K : PhaseHilbertFamily (Fin s) →ₗᵢ[ℂ] PhaseHilbertFamily (Fin n))
      (C : Matrix (Fin n) (Fin s) ℂ),
      (∀ f i, K f i = ∑ j, C i j • f j) ∧ LinearMap.range K.toLinearMap = hilbertCopy D

theorem phaseB4_constantRange_of_tuple {n : ℕ} (h : PhaseB4TupleConstantRange n) :
    PhaseB4ConstantRangeExistence n := by
  intro M ε hc hs hap hε _
  let G := (Wold.bilateral (ampShift phaseCircleS n) (hilbertCopy M)).topologicalClosure
  let J := PiLp.continuousLinearEquiv (p := 2) (𝕜 := ℂ) (β := fun _ : Fin n => PhaseL2)
  let D := G.map J.toLinearEquiv.toLinearMap
  have hcopy : hilbertCopy D = G := by
    change (G.map J.toLinearEquiv.toLinearMap).comap J.toLinearEquiv.toLinearMap = G
    exact Submodule.comap_map_eq_of_injective J.injective G
  have hi (A : PhaseL2 →L[ℂ] PhaseL2) : Preserves D A := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hy' : J.symm (fun i => A (J y i)) ∈ G :=
      B4.span_invariant circleFourierUnitary_generator circleFourierUnitary_generator_norm
        hc hs hap hε A y hy (J.symm (fun i => A (J y i))) (fun i => rfl)
    exact ⟨J.symm (fun i => A (J y i)), hy', J.apply_symm_apply _⟩
  obtain ⟨s,K,C,hK,hR⟩ := h D hi
  exact ⟨s,K,C,hK,hR.trans hcopy⟩

theorem phaseB4_squareFrame_of_tuple {n : ℕ} (h : PhaseB4TupleConstantRange n) :
    PhaseB4SquareFrameExistence n :=
  phaseB4_squareFrame_of_constantRange (phaseB4_constantRange_of_tuple h)

end Shifts
