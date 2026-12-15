import Shifts.A3StandardStageSeparation

noncomputable section
namespace Shifts
open Filter
open scoped InnerProductSpace Topology

private theorem a3_path_limit {H : Type*} [NormedAddCommGroup H] [CompleteSpace H]
    (x : ℕ → H) (a : ℕ → ℝ) (ha : Summable a)
    (hstep : ∀ n, dist (x n) (x (n+1)) ≤ a n) :
    ∃ u, Tendsto x atTop (𝓝 u) ∧ dist (x 0) u ≤ ∑' n, a n := by
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_dist_le_of_summable a hstep ha)
  exact ⟨u, hu, dist_le_tsum_of_dist_le_of_tendsto₀ a hstep ha hu⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {k r : ℕ}

/-- The two intended witness paths suffice. In particular the complementary
path can live in the orthogonal complement *inside* the finite stage,
without assuming any motion estimate on its full ambient orthogonal complement. -/
theorem a3_limit_witness_from_paths
    (A : Set (E →L[ℂ] E)) (d e : ℕ → A3TupleSpace E r) (δ η : ℕ → ℝ)
    (hδ : Summable δ) (hη : Summable η)
    (hsmallD : (∑' n, δ n) < 1) (hsmallE : (∑' n, η n) < ‖e 0‖)
    (horth : Orthonormal ℂ (fun i => d 0 i))
    (hstepD : ∀ n, dist (d n) (d (n+1)) ≤ δ n)
    (hstepE : ∀ n, dist (e n) (e (n+1)) ≤ η n)
    (hpair : ∀ B ∈ A, ∀ᶠ n in atTop, ⟪a3TupleAction B (d n), e n⟫_ℂ = 0) :
    ∃ u v : Fin r → E, LinearIndependent ℂ u ∧ v ≠ 0 ∧
      ∀ B ∈ A, (∑ i, ⟪B (u i), v i⟫_ℂ) = 0 := by
  letI : CompleteSpace (PiLp 2 (fun _ : Fin r => E)) :=
    inferInstanceAs (CompleteSpace (Fin r → E))
  obtain ⟨u, hu, huD⟩ := a3_path_limit d δ hδ hstepD
  obtain ⟨v, hv, hvE⟩ := a3_path_limit e η hη hstepE
  let F := PiLp.continuousLinearEquiv (p := 2) (𝕜 := ℂ) (β := fun _ : Fin r => E)
  refine ⟨F u, F v, a3_independent_of_l2_dist_lt_one _ _ horth (huD.trans_lt hsmallD), ?_, ?_⟩
  · intro hv0
    apply a3_projected_limit_nonzero _ _ (hvE.trans_lt hsmallE)
    exact F.injective (by simpa only [map_zero] using hv0)
  · intro B hB
    have hdu : Tendsto (fun n => F (d n)) atTop (𝓝 (F u)) :=
      F.continuous.continuousAt.tendsto.comp hu
    have hev : Tendsto (fun n => F (e n)) atTop (𝓝 (F v)) :=
      F.continuous.continuousAt.tendsto.comp hv
    apply a3_limit_pairing_zero B hdu hev
    filter_upwards [hpair B hB] with n hn
    change ⟪F.symm (fun i => B (F (d n) i)), e n⟫_ℂ = 0 at hn
    rw [PiLp.inner_apply] at hn
    exact hn

/-- Pathwise endpoint matching finite-stage iteration in the classical draft. -/
theorem a3_wot_closed_separation_from_paths
    (A : Subalgebra ℂ (E →L[ℂ] E))
    (K : ℕ → Submodule ℂ E) [∀ j, CompleteSpace (K j)]
    (hmono : Monotone K) (hdense : ⊤ ≤ (⨆ j, K j).topologicalClosure)
    (d e : ℕ → A3TupleSpace E r) (δ η : ℕ → ℝ)
    (hδ : Summable δ) (hη : Summable η)
    (hsmallD : (∑' n, δ n) < 1) (hsmallE : (∑' n, η n) < ‖e 0‖)
    (horth : Orthonormal ℂ (fun i => d 0 i))
    (hstepD : ∀ n, dist (d n) (d (n+1)) ≤ δ n)
    (hstepE : ∀ n, dist (e n) (e (n+1)) ≤ η n)
    (hpair : ∀ B ∈ A, ∀ᶠ n in atTop, ⟪a3TupleAction B (d n), e n⟫_ℂ = 0)
    (hdet : ∀ (m n : ℕ), m = k → ∀ (X : Fin m → E) (Y : Fin n → E),
      Orthonormal ℂ X → Orthonormal ℂ Y → ∀ w : Fin m × Fin n → ℂ,
      (∑ p, ‖w p‖ ^ 2) = 1 → ∃ μ : ℝ, 0 < μ ∧
        ∀ᶠ j in atTop, ∃ B ∈ A, ‖B‖ ≤ 1 ∧
          μ ≤ (a3WeightedPair w B (fun i => ↑((K j).orthogonalProjection (X i)))
            (fun i => ↑((K j).orthogonalProjection (Y i)))).re) :
    ∃ W : Subalgebra ℂ (E →L[ℂ] E), wotClosure (W : Set (E →L[ℂ] E)) = W ∧
      TransitiveAt (W : Set (E →L[ℂ] E)) k ∧ ¬ TransitiveAt (W : Set (E →L[ℂ] E)) r := by
  obtain ⟨u,v,hu,hv,hann⟩ := a3_limit_witness_from_paths (A : Set (E →L[ℂ] E))
    d e δ η hδ hη hsmallD hsmallE horth hstepD hstepE hpair
  refine ⟨wotAlgebra A, wotClosure_idem _, a3_wot_separation_from_tuple_tests A ?_ hu hv hann⟩
  intro x hx y hy
  apply a3_tuple_test_from_frame_test (A : Set (E →L[ℂ] E)) _ x hx y hy
  intro m n hm X Y hX hY w hw
  obtain ⟨μ,hμ,hμdet⟩ := hdet m n hm X Y hX hY w hw
  exact a3_frame_test_from_projected K hmono hdense A X Y hX hY w hw μ hμ hμdet


omit [CompleteSpace E] in
/-- A finite graph candidate suffices to certify the true projection move:
the candidate need not be the projection, and there is no requirement on
vectors outside the chosen witness path. -/
theorem a3_projected_path_step_of_candidate
    (D : ℕ → Submodule ℂ E) [∀ j, CompleteSpace (D j)]
    (z : E) (n : ℕ) (v : D (n+1)) {b : ℝ}
    (hv : dist (a3ProjectedSequence D z n) (v : E) ≤ b) :
    dist (a3ProjectedSequence D z n) (a3ProjectedSequence D z (n+1)) ≤ b := by
  change dist (a3ProjectedSequence D z n)
    ((D (n+1)).orthogonalProjection (a3ProjectedSequence D z n) : E) ≤ b
  rw [dist_eq_norm, Submodule.orthogonalProjection_minimal]
  exact (ciInf_le (show BddBelow (Set.range
      (fun x : D (n+1) => ‖a3ProjectedSequence D z n - (x : E)‖)) from
    ⟨0, by rintro _ ⟨y, rfl⟩; exact norm_nonneg _⟩) v).trans
      (by simpa only [dist_eq_norm] using hv)

omit [CompleteSpace E] in
/-- Any new nonzero direction orthogonal to the previous subspace makes a
strictly subunit motion bound on the entire ambient old complement impossible. -/
theorem a3_ambient_complement_motion_not_subunit
    (U V : Submodule ℂ E) [CompleteSpace Vᗮ] {x : E}
    (hx : x ≠ 0) (hU : x ∈ Uᗮ) (hV : x ∈ V) {ε : ℝ} (hε : ε < 1) :
    ¬ (∀ z ∈ Uᗮ, ‖z - Vᗮ.orthogonalProjection z‖ ≤ ε * ‖z‖) := by
  intro h
  have hproj : Vᗮ.orthogonalProjection x = 0 :=
    (Submodule.orthogonalProjection_eq_zero_iff (K := Vᗮ)).mpr
      (Submodule.le_orthogonal_orthogonal V hV)
  have hle := h x hU
  rw [hproj, Submodule.coe_zero, sub_zero] at hle
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  nlinarith [mul_lt_mul_of_pos_right hε hpos]


/-- The universal ambient complement premise obliges the next invariant
subspace not to grow in dimension. Hence it cannot be used as a premise
for a tower in which the finite graph subspaces grow. -/
theorem a3_ambient_complement_motion_finrank_le
    (U V : Submodule ℂ E) [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    {ε : ℝ} (hε : ε < 1)
    (hmotion : ∀ z ∈ Uᗮ, ‖z - Vᗮ.orthogonalProjection z‖ ≤ ε * ‖z‖) :
    Module.finrank ℂ V ≤ Module.finrank ℂ U := by
  let P : V →ₗ[ℂ] U := U.orthogonalProjection.toLinearMap.comp V.subtype
  apply LinearMap.finrank_le_finrank_of_injective (f := P)
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  have hp : U.orthogonalProjection (v : E) = 0 := hv
  have horth : (v : E) ∈ Uᗮ :=
    (Submodule.orthogonalProjection_eq_zero_iff (K := U)).mp hp
  by_contra hne
  have hv0 : (v : E) ≠ 0 := fun he => hne (Subtype.ext he)
  exact (a3_ambient_complement_motion_not_subunit U V hv0 horth v.2 hε) hmotion

end Shifts

#print axioms Shifts.a3_limit_witness_from_paths
#print axioms Shifts.a3_wot_closed_separation_from_paths
#print axioms Shifts.a3_ambient_complement_motion_not_subunit

#print axioms Shifts.a3_projected_path_step_of_candidate

#print axioms Shifts.a3_ambient_complement_motion_finrank_le
