import Shifts.Prefixes
import Shifts.MultiplierLimit
import Shifts.Filtration
import Shifts.Frames
import Shifts.Density

/-!
# Conditional construction from finite products

The theorem below constructs the unitary limit. Its inputs still include
the filtered sequence of finite products and an analytic frame estimate.
The conclusion about shift multiplicity is on the amplification.
-/

noncomputable section
namespace Shifts
open Set MeasureTheory Filter Topology
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {S T : E ≃ₗᵢ[ℂ] E} {e : E} {n : ℕ}

/-- A single Fourier generator implies separability of the ambient space. -/
theorem FourierGenerator.separable (he : FourierGenerator S e) :
    TopologicalSpace.SeparableSpace E := by
  let K := Submodule.span ℂ (range fun i : ℤ => (S ^ i) e)
  have hs : TopologicalSpace.IsSeparable (K : Set E) :=
    (countable_range _).isSeparable.span
  obtain ⟨u, hu, hd⟩ := hs
  refine (TopologicalSpace.separableSpace_iff _).2 ⟨u, hu, fun x => ?_⟩
  apply isClosed_closure.mem_of_tendsto (he x)
  refine Eventually.of_forall fun t => hd (K.sum_mem ?_)
  intro i _
  exact K.smul_mem _ (Submodule.subset_span (mem_range_self i))

variable {W : ℕ → E ≃ₗᵢ[ℂ] E} {D : ℕ → ℕ} {δ ε d : ℕ → ℝ}
variable {R : Rotations S}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CommMonoid F]

/-- The analytic implication still needed for the concrete model. On each
closed, forward-invariant M, the available approximate weighted rotations
must give the frame identities and bounded-entry approximations.
The stages may depend on the wandering dimension. -/
def FrameBridge (S : E ≃ₗᵢ[ℂ] E) (e : E) (R : Rotations S)
    (D : ℕ → ℕ) (ε : ℕ → ℝ) (P : PhaseSource μ (n+1)) (A : ℕ → ℕ → Stage F) : Prop :=
  ∀ M : Submodule ℂ (Fin n → E), IsClosed (M : Set (Fin n → E)) →
    Preserves M (op S) →
    (∀ k j : ℕ, j ≤ k → ∃ V : E →L[ℂ] E, Preserves M V ∧
      multiplierSeminorm S e (V - op S ^ (D k - 1) * op (R.U j)) ≤ ε k) →
    0 < wanderingRank S M → FrameEstimates P (A (wanderingRank S M)) (wanderingRank S M)

variable [CompleteSpace E]

theorem noDefect_of_frames (he : FourierGenerator S e) (hu : ‖e‖ = 1)
    (h : PrefixTests S R W D δ ε)
    (htail : ∀ k, multiplierSeminorm S e (op T - op (W k)) ≤ δ k)
    (P : PhaseSource μ (n+1)) (A : ℕ → ℕ → Stage F)
    (hρ : ∀ s, 0 < s → s ≤ n → Tendsto (fun k => (A s k).ρ) atTop (𝓝 0))
    (bridge : FrameBridge S e R D ε P A) : ¬ HasDefect S T n := by
  rintro ⟨M, hc, hs, ht, hn⟩
  obtain ⟨hp, hl⟩ := wanderingRank_bounds he hu M hc hs hn
  have hframe : FrameEstimates P (A (wanderingRank S M)) (wanderingRank S M) := by
    refine bridge M hc hs ?_ hp
    intro k j hj
    obtain ⟨V, hV, ha⟩ := h.approx htail k j hj
    exact ⟨V, invariant_norm_closure hc (preserves_generated hs ht) V hV, ha⟩
  have hdiv := (hframe.test (hρ _ hp hl)).dvd
  exact Nat.not_succ_le_self n ((Nat.le_of_dvd hp hdiv).trans hl)

/-- Sufficient conditions for a single limit to give the separation,
an amplified shift of infinite multiplicity and strong density after
adjoining the inverse of S. The target T is not among the inputs. -/
theorem exists_from_prefixes (he : FourierGenerator S e) (hu : ‖e‖ = 1)
    (h : PrefixTests S R W D δ ε) (hε : Tendsto ε atTop (𝓝 0))
    (budget : TailBudget d δ)
    (hf : ∀ k, multiplierSeminorm S e (op (W (k+1)) - op (W k)) ≤ d k)
    (hg : ∀ k, multiplierSeminorm S e (op (W (k+1)).symm - op (W k).symm) ≤ d k)
    (fil : ShiftFiltration S W (n+1))
    (P : PhaseSource μ (n+1)) (A : ℕ → ℕ → Stage F)
    (hρ : ∀ s, 0 < s → s ≤ n → Tendsto (fun k => (A s k).ρ) atTop (𝓝 0))
    (bridge : FrameBridge S e R D ε P A) :
    ∃ T : E ≃ₗᵢ[ℂ] E, StrongLimit.StrongStar W T ∧ ExactOrder S T n ∧
      InfiniteShift (ampShift T (n+1)) ∧
      ∀ B : Subalgebra ℂ (E →L[ℂ] E), op S ∈ B → op T ∈ B →
        ContinuousLinearMap.adjoint (op S) ∈ B → sotClosure (B : Set (E →L[ℂ] E)) = univ := by
  obtain ⟨T, ht, hbound⟩ := StrongLimit.exists_of_multiplier he W d budget.summable hf hg
  have htail : ∀ k, multiplierSeminorm S e (op T - op (W k)) ≤ δ k :=
    fun k => (hbound k).1.trans (budget.bound k).2
  have hr := h.recovery he htail hε
  have hn := noDefect_of_frames he hu h htail P A hρ bridge
  obtain ⟨hd, hinf⟩ := fil.conclusions ht
  refine ⟨T, ht, threshold S T he R (hr n) hn hd, hinf, ?_⟩
  intro B hs ht' hstar
  rw [adjoint_op] at hstar
  exact dense_with_inverse he R hr hs ht' hstar

end Shifts
