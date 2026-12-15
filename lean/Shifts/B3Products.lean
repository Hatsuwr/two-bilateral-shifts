import Shifts.B3Recursion
import Shifts.Construction

/-! Construct all the finite-product inputs of exists_from_prefixes from the same
circle-model data, for any prescribed strictly positive schedule. -/
noncomputable section
namespace Shifts.B3
open Filter Set
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {S U V W X : E ≃ₗᵢ[ℂ] E} {e : E} {q d D : ℕ} {c t ω : ℂ}

open MeasureTheory Topology
variable {r n : ℕ} {R : Rotations S}

theorem half_budget {a : ℕ → ℝ} (ha : ∀ k, 0 < a k)
    (hs : ∀ k, a (k+1) ≤ a k / 2) : TailBudget (fun k => a k / 2) a := by
  refine ⟨fun k => (half_pos (ha k)).le, ?_⟩
  intro k i
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← Nat.add_assoc, pow_succ]
    exact (div_le_div_of_nonneg_right (hs (k+i)) (by norm_num : (0 : ℝ) ≤ 2)).trans
      ((div_le_div_of_nonneg_right ih (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring))

variable (P : Model S R r) (ε : ℕ → ℝ) [CompleteSpace E]

def Model.modulus (P : Model S R r) (k : ℕ) := degree P.q (k+1)

theorem exists_products (he : FourierGenerator S e) (hu : ‖e‖ = 1) (hε : ∀ k, 0 < ε k) :
    ∃ (W : ℕ → E ≃ₗᵢ[ℂ] E) (δ : ℕ → ℝ),
      PrefixTests S R W P.modulus δ ε ∧ (∀ k, 0 < δ k) ∧
      TailBudget (fun k => δ k / 2) δ ∧
      (∀ k, multiplierSeminorm S e (op (W (k+1)) - op (W k)) ≤ δ k / 2) ∧
      (∀ k, multiplierSeminorm S e (op (W (k+1)).symm - op (W k).symm) ≤ δ k / 2) ∧
      Nonempty (ShiftFiltration S W r) := by
  obtain ⟨z, _, hs⟩ := sequence P ε he hu hε
  let W := fun k => (z (k+1)).W
  let δ := fun k => (z (k+1)).a
  have hδ : ∀ k, 0 < δ k := fun k => (z (k+1)).pos
  refine ⟨W, δ, ?_, hδ, half_budget hδ (fun k => (hs (k+1)).1),
    fun k => (hs (k+1)).2.1, fun k => (hs (k+1)).2.2.1, ?_⟩
  · intro k j hj
    obtain ⟨ξ, B, L, hB, hl, heq, hb⟩ := (z (k+1)).tests j (Nat.lt_succ_of_le hj)
    exact ⟨ξ, B, L, hB, hl, poly_comm hl, heq, hb⟩
  · choose t ht V hv heq using fun k => (hs (k+1)).2.2.2
    refine ⟨⟨P.D, P.closed, P.nested, P.separated, P.dense, P.witness, P.shift,
      fun k => (z (k+1)).advances, fun k => P.raw (k+1), t,
      fun k => P.raise (k+1) 0, ht, ?_⟩⟩
    intro k v hv'
    obtain ⟨u, hm, heq'⟩ := disk_preimage (P.D 0) (P.closed 0)
      (fun x hx => P.nested 0 (P.raise (k+1) 0 x hx)) (ht k) (hv k) v hv'
    refine ⟨u, hm, ?_⟩
    rw [← heq', show W (k+1) = W k * V k from heq k]
    rfl

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CommMonoid F]

/-- The finite-product hypotheses have been discharged. This theorem is still
conditional on a concrete model, a phase source and the analytic frame bridge. -/
theorem exists_from_model (M : Model S R (n+1))
    (he : FourierGenerator S e) (hu : ‖e‖ = 1)
    (hpos : ∀ k, 0 < ε k) (hε : Tendsto ε atTop (𝓝 0))
    (P : PhaseSource μ (n+1)) (A : ℕ → ℕ → Stage F)
    (hρ : ∀ s, 0 < s → s ≤ n → Tendsto (fun k => (A s k).ρ) atTop (𝓝 0))
    (bridge : FrameBridge S e R M.modulus ε P A) :
    ∃ T : E ≃ₗᵢ[ℂ] E, ExactOrder S T n ∧ InfiniteShift (ampShift T (n+1)) ∧
      ∀ B : Subalgebra ℂ (E →L[ℂ] E), op S ∈ B → op T ∈ B →
        ContinuousLinearMap.adjoint (op S) ∈ B → sotClosure (B : Set (E →L[ℂ] E)) = univ := by
  obtain ⟨W, δ, hp, _, hb, hf, hg, ⟨fil⟩⟩ := exists_products M ε he hu hpos
  obtain ⟨T, _, ht⟩ := exists_from_prefixes he hu hp hε hb hf hg fil P A hρ bridge
  exact ⟨T, ht⟩

end Shifts.B3
