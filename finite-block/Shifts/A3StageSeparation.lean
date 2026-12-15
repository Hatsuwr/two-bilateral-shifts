import Shifts.A3FrameTests
import Shifts.A3LimitWitness

noncomputable section
namespace Shifts
open Filter
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {k r : ℕ}

/-- The endgame, with the unresolved actual stage inputs visible.
There are two independently quantified inputs: eventual preservation of the
projected obstruction and eventual positive unit-ball testing of projected frames. -/
theorem a3_separation_from_stage_interface
    (A : Subalgebra ℂ (E →L[ℂ] E))
    (K : ℕ → Submodule ℂ E) [∀ j, CompleteSpace (K j)]
    (hmono : Monotone K) (hdense : ⊤ ≤ (⨆ j, K j).topologicalClosure)
    (D : ℕ → Submodule ℂ (A3TupleSpace E r)) [∀ n, CompleteSpace (D n)]
    [∀ n, CompleteSpace (D n)ᗮ]
    {d e : A3TupleSpace E r}
    (hd : d ∈ D 0) (he : e ∈ (D 0)ᗮ) (horth : Orthonormal ℂ (fun i => d i))
    (hne : e ≠ 0) (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n) (hδs : Summable δ)
    (hsmallD : (∑' n, δ n) * ‖d‖ < 1) (hsmallE : (∑' n, δ n) < 1)
    (hstepD : ∀ n w, w ∈ D n →
      ‖w - (D (n + 1)).orthogonalProjection w‖ ≤ δ n * ‖w‖)
    (hstepE : ∀ n w, w ∈ (D n)ᗮ →
      ‖w - (D (n + 1))ᗮ.orthogonalProjection w‖ ≤ δ n * ‖w‖)
    (hPres : ∀ B ∈ A, ∀ᶠ n in atTop,
      a3TupleAction B (a3ProjectedSequence D d n) ∈ D n)
    (hdet : ∀ (m n : ℕ), m = k → ∀ (X : Fin m → E) (Y : Fin n → E),
      Orthonormal ℂ X → Orthonormal ℂ Y → ∀ w : Fin m × Fin n → ℂ,
      (∑ p, ‖w p‖ ^ 2) = 1 → ∃ μ : ℝ, 0 < μ ∧
        ∀ᶠ j in atTop, ∃ B ∈ A, ‖B‖ ≤ 1 ∧
          μ ≤ (a3WeightedPair w B (fun i => ↑((K j).orthogonalProjection (X i)))
            (fun i => ↑((K j).orthogonalProjection (Y i)))).re) :
    TransitiveAt (wotClosure (A : Set (E →L[ℂ] E))) k ∧
      ¬ TransitiveAt (wotClosure (A : Set (E →L[ℂ] E))) r := by
  obtain ⟨u,v,hu,hv,hann⟩ := a3_limit_witness_from_projections D (A : Set (E →L[ℂ] E))
    hd he horth hne δ hδ hδs hsmallD hsmallE hstepD hstepE hPres
  refine a3_wot_separation_from_tuple_tests A ?_ hu hv hann
  intro x hx y hy
  apply a3_tuple_test_from_frame_test (A : Set (E →L[ℂ] E)) _ x hx y hy
  intro m n hm X Y hX hY w hw
  obtain ⟨μ,hμ,hμdet⟩ := hdet m n hm X Y hX hY w hw
  exact a3_frame_test_from_projected K hmono hdense A X Y hX hY w hw μ hμ hμdet

end Shifts

#print axioms Shifts.a3_separation_from_stage_interface
