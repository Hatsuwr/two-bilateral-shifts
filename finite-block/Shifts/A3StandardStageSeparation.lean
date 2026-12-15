import Shifts.A3ProjectionBudget

noncomputable section
namespace Shifts
open Filter
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {k r : ℕ}

/-- The endgame, with the unresolved actual stage inputs visible.
There are two independently quantified inputs: eventual preservation of the
projected obstruction and eventual positive unit-ball testing of projected frames. -/
theorem a3_wot_closed_separation_standard_interface
    (A : Subalgebra ℂ (E →L[ℂ] E))
    (K : ℕ → Submodule ℂ E) [∀ j, CompleteSpace (K j)]
    (hmono : Monotone K) (hdense : ⊤ ≤ (⨆ j, K j).topologicalClosure)
    (D : ℕ → Submodule ℂ (A3TupleSpace E r)) [∀ n, CompleteSpace (D n)]
    [∀ n, CompleteSpace (D n)ᗮ]
    {d e : A3TupleSpace E r}
    (hd : d ∈ D 0) (he : e ∈ (D 0)ᗮ) (horth : Orthonormal ℂ (fun i => d i))
    (hne : e ≠ 0) (hr : 0 < r)
    (hstepD : ∀ n w, w ∈ D n →
      ‖w - (D (n + 1)).orthogonalProjection w‖ ≤ a3ProjectionBudget r n * ‖w‖)
    (hstepE : ∀ n w, w ∈ (D n)ᗮ →
      ‖w - (D (n + 1))ᗮ.orthogonalProjection w‖ ≤ a3ProjectionBudget r n * ‖w‖)
    (hPres : ∀ B ∈ A, ∀ᶠ n in atTop,
      a3TupleAction B (a3ProjectedSequence D d n) ∈ D n)
    (hdet : ∀ (m n : ℕ), m = k → ∀ (X : Fin m → E) (Y : Fin n → E),
      Orthonormal ℂ X → Orthonormal ℂ Y → ∀ w : Fin m × Fin n → ℂ,
      (∑ p, ‖w p‖ ^ 2) = 1 → ∃ μ : ℝ, 0 < μ ∧
        ∀ᶠ j in atTop, ∃ B ∈ A, ‖B‖ ≤ 1 ∧
          μ ≤ (a3WeightedPair w B (fun i => ↑((K j).orthogonalProjection (X i)))
            (fun i => ↑((K j).orthogonalProjection (Y i)))).re) :
    ∃ W : Subalgebra ℂ (E →L[ℂ] E), wotClosure (W : Set (E →L[ℂ] E)) = W ∧
      TransitiveAt (W : Set (E →L[ℂ] E)) k ∧ ¬ TransitiveAt (W : Set (E →L[ℂ] E)) r := by
  have hs := a3_separation_from_stage_interface A K hmono hdense D hd he horth hne
    (a3ProjectionBudget r) (a3_projection_budget_nonneg r) (a3_projection_budget_summable r)
    (by rw [a3_projection_budget_seed hr horth]; norm_num)
    (a3_projection_budget_sum_lt_one hr) hstepD hstepE hPres hdet
  exact ⟨wotAlgebra A, wotClosure_idem _, hs⟩

end Shifts

#print axioms Shifts.a3_wot_closed_separation_standard_interface
