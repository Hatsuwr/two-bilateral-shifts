import Shifts.A3PathwiseSeparation

noncomputable section
namespace Shifts
open Filter
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {k r m n : ℕ}

omit [CompleteSpace E] in
/-- A compatible ambient extension gives exactly the same finite frame
payoff, without a second projection or any loss of the detector constant. -/
theorem a3_weightedPair_of_stage_restriction
    (K : Submodule ℂ E) (C : K →L[ℂ] K) (B : E →L[ℂ] E)
    (hB : ∀ z : K, B z = (C z : E))
    (w : Fin m × Fin n → ℂ) (X : Fin m → K) (Y : Fin n → K) :
    a3WeightedPair w B (fun i => (X i : E)) (fun i => (Y i : E)) =
      a3WeightedPair w C X Y := by
  simp only [a3WeightedPair, hB]
  rfl

/-- The lower-order tests can be supplied in the actual finite stage algebra.
Only the norm bound and exact restriction of its ambient lift are required. -/
theorem a3_wot_closed_separation_from_finite_stage_paths
    (A : Subalgebra ℂ (E →L[ℂ] E))
    (K : ℕ → Submodule ℂ E) [∀ j, CompleteSpace (K j)]
    (hmono : Monotone K) (hdense : ⊤ ≤ (⨆ j, K j).topologicalClosure)
    (L : ∀ j, Set (K j →L[ℂ] K j))
    (hLift : ∀ j C, C ∈ L j → ‖C‖ ≤ 1 →
      ∃ B ∈ A, ‖B‖ ≤ 1 ∧ ∀ z : K j, B z = (C z : E))
    (d e : ℕ → A3TupleSpace E r) (δ η : ℕ → ℝ)
    (hδ : Summable δ) (hη : Summable η)
    (hsmallD : (∑' n, δ n) < 1) (hsmallE : (∑' n, η n) < ‖e 0‖)
    (horth : Orthonormal ℂ (fun i => d 0 i))
    (hstepD : ∀ n, dist (d n) (d (n+1)) ≤ δ n)
    (hstepE : ∀ n, dist (e n) (e (n+1)) ≤ η n)
    (hpair : ∀ B ∈ A, ∀ᶠ n in atTop, ⟪a3TupleAction B (d n), e n⟫_ℂ = 0)
    (htest : ∀ (m n : ℕ), m = k → ∀ (X : Fin m → E) (Y : Fin n → E),
      Orthonormal ℂ X → Orthonormal ℂ Y → ∀ w : Fin m × Fin n → ℂ,
      (∑ p, ‖w p‖ ^ 2) = 1 → ∃ μ : ℝ, 0 < μ ∧
        ∀ᶠ j in atTop, ∃ C ∈ L j, ‖C‖ ≤ 1 ∧
          μ ≤ (a3WeightedPair w C (fun i => (K j).orthogonalProjection (X i))
            (fun i => (K j).orthogonalProjection (Y i))).re) :
    ∃ W : Subalgebra ℂ (E →L[ℂ] E), wotClosure (W : Set (E →L[ℂ] E)) = W ∧
      TransitiveAt (W : Set (E →L[ℂ] E)) k ∧ ¬ TransitiveAt (W : Set (E →L[ℂ] E)) r := by
  refine a3_wot_closed_separation_from_paths A K hmono hdense d e δ η hδ hη
    hsmallD hsmallE horth hstepD hstepE hpair ?_
  intro m n hm X Y hx hy w hw
  obtain ⟨μ,hμ,ht⟩ := htest m n hm X Y hx hy w hw
  refine ⟨μ,hμ,?_⟩
  filter_upwards [ht] with j hj
  obtain ⟨C,hCL,hC,hct⟩ := hj
  obtain ⟨B,hBA,hB,hr⟩ := hLift j C hCL hC
  refine ⟨B,hBA,hB,?_⟩
  rwa [a3_weightedPair_of_stage_restriction (K j) C B hr]


/-- Put a finite-stage tuple into the common Hilbert tuple space. -/
def a3StageTuple {K : Submodule ℂ E} (x : Fin r → K) : A3TupleSpace E r :=
  (PiLp.continuousLinearEquiv (p := 2) (𝕜 := ℂ) (β := fun _ : Fin r => E)).symm
    (fun i => (x i : E))

omit [CompleteSpace E] in
theorem a3TupleAction_stage_pair
    (K : Submodule ℂ E) (C : K →L[ℂ] K) (B : E →L[ℂ] E)
    (hB : ∀ z : K, B z = (C z : E)) (d e : Fin r → K) :
    ⟪a3TupleAction B (a3StageTuple d), a3StageTuple e⟫_ℂ =
      ∑ i, ⟪C (d i), e i⟫_ℂ := by
  rw [PiLp.inner_apply]
  simp [a3TupleAction, a3StageTuple, hB]

omit [CompleteSpace E] in
/-- Equal-input compatibility is used only in the following direction:
an ambient element eventually restricts to one finite-stage invariant
operator. The witness paths need never be extended outside their stages. -/
theorem a3_eventual_pair_of_stage_restrictions
    (K : ℕ → Submodule ℂ E) (L : ∀ j, Set (K j →L[ℂ] K j))
    (d e : ∀ j, Fin r → K j) (B : E →L[ℂ] E)
    (hrest : ∀ᶠ j in atTop, ∃ C ∈ L j, ∀ z : K j, B z = (C z : E))
    (hzero : ∀ j C, C ∈ L j → (∑ i, ⟪C (d j i), e j i⟫_ℂ) = 0) :
    ∀ᶠ j in atTop, ⟪a3TupleAction B (a3StageTuple (d j)), a3StageTuple (e j)⟫_ℂ = 0 := by
  filter_upwards [hrest] with j hj
  obtain ⟨C,hCL,hC⟩ := hj
  rw [a3TupleAction_stage_pair (K j) C B hC, hzero j C hCL]

end Shifts

#print axioms Shifts.a3_weightedPair_of_stage_restriction
#print axioms Shifts.a3_wot_closed_separation_from_finite_stage_paths

#print axioms Shifts.a3TupleAction_stage_pair
#print axioms Shifts.a3_eventual_pair_of_stage_restrictions
