import Shifts.B3Schedule
import Shifts.B3Witness

/-! Joint choice of the approximation schedule and the products. The conclusion
includes a common witness for the adjoints of all nonempty positive words. -/
noncomputable section
namespace Shifts.B3
open Filter Set
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {S U V W X : E ≃ₗᵢ[ℂ] E} {e : E} {q d D : ℕ} {c t ω : ℂ}

open MeasureTheory Topology
variable {n : ℕ} {R : Rotations S}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CommMonoid F]
variable [CompleteSpace E]

/-- The model and frame bridge are still hypotheses. No finite products,
tolerances, actual limit or joint witness are assumed. -/
theorem exists_scheduled (M : Model S R (n+1))
    (he : FourierGenerator S e) (hu : ‖e‖ = 1)
    (P : PhaseSource μ (n+1)) (A : ℕ → ℕ → Stage F)
    (hρ : ∀ s, 0 < s → s ≤ n → Tendsto (fun k => (A s k).ρ) atTop (𝓝 0))
    (η : ℝ → ℝ) (hη : ∀ x, 0 < x → 0 < η x) (cost : ℕ → ℕ → ℝ)
    (bridge : ∀ ε : ℕ → ℝ, (∀ k, 0 < ε k) → Tendsto ε atTop (𝓝 0) →
      (∀ s : ℕ, ∀ C : ℝ, ∀ᶠ k in atTop,
        C * ε k * (|cost s k|+1) ≤ η (A s k).tolerance) →
      FrameBridge S e R M.modulus ε P A) :
    ∃ T : E ≃ₗᵢ[ℂ] E, ExactOrder S T n ∧ CommonWitness S T n ∧
      InfiniteShift (ampShift T (n+1)) ∧
      ∀ B : Subalgebra ℂ (E →L[ℂ] E), op S ∈ B → op T ∈ B →
        ContinuousLinearMap.adjoint (op S) ∈ B → sotClosure (B : Set (E →L[ℂ] E)) = univ := by
  obtain ⟨ε, hpos, hε, hcost⟩ := stage_schedule A η hη cost
  obtain ⟨W, δ, hp, _, hb, hf, hg, ⟨fil⟩⟩ := exists_products M ε he hu hpos
  obtain ⟨T, ht, horder, hinf, hd⟩ :=
    exists_from_prefixes he hu hp hε hb hf hg fil P A hρ (bridge ε hpos hε hcost)
  have ha := (transitive_iff_noExceptional (pairAlg S T) (he.infinite hu)).mp horder.1
  exact ⟨T, horder, common_witness fil ht ha, hinf, hd⟩

end Shifts.B3
