import Shifts.A3WitnessStability
import Shifts.A3TupleEndgame

noncomputable section
namespace Shifts
open Filter
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {r : ℕ}

abbrev A3TupleSpace (E : Type*) (r : ℕ) := PiLp 2 (fun _ : Fin r => E)

def a3TupleAction (B : E →L[ℂ] E) (u : A3TupleSpace E r) : A3TupleSpace E r :=
  (PiLp.continuousLinearEquiv (p := 2) (𝕜 := ℂ) (β := fun _ : Fin r => E)).symm
    (fun i => B (u i))

/-- The upper witness comes from the limits of projected tuples, provided that
the stage errors are summable and every fixed operator eventually preserves
the stage subspaces. No exact nesting of the subspaces D themselves is used. -/
theorem a3_limit_witness_from_projections
    (D : ℕ → Submodule ℂ (A3TupleSpace E r)) [∀ n, CompleteSpace (D n)]
    [∀ n, CompleteSpace (D n)ᗮ]
    (A : Set (E →L[ℂ] E)) {d e : A3TupleSpace E r}
    (hd : d ∈ D 0) (he : e ∈ (D 0)ᗮ) (horth : Orthonormal ℂ (fun i => d i))
    (hne : e ≠ 0) (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n) (hδs : Summable δ)
    (hsmallD : (∑' n, δ n) * ‖d‖ < 1) (hsmallE : (∑' n, δ n) < 1)
    (hstepD : ∀ n w, w ∈ D n →
      ‖w - (D (n + 1)).orthogonalProjection w‖ ≤ δ n * ‖w‖)
    (hstepE : ∀ n w, w ∈ (D n)ᗮ →
      ‖w - (D (n + 1))ᗮ.orthogonalProjection w‖ ≤ δ n * ‖w‖)
    (hPres : ∀ B ∈ A, ∀ᶠ n in atTop,
      a3TupleAction B (a3ProjectedSequence D d n) ∈ D n) :
    ∃ u v : Fin r → E, LinearIndependent ℂ u ∧ v ≠ 0 ∧
      ∀ B ∈ A, (∑ i, ⟪B (u i), v i⟫_ℂ) = 0 := by
  let C : ℕ → Submodule ℂ (A3TupleSpace E r) := fun n => (D n)ᗮ
  letI : ∀ n, CompleteSpace (C n) := fun n => inferInstanceAs (CompleteSpace (D n)ᗮ)
  letI : CompleteSpace (PiLp 2 (fun _ : Fin r => E)) :=
    inferInstanceAs (CompleteSpace (Fin r → E))
  obtain ⟨u, hu, huD⟩ := a3ProjectedSequence_limit D hd δ hδ hδs hstepD
  obtain ⟨v, hv, hvE⟩ := a3ProjectedSequence_limit C he δ hδ hδs hstepE
  have hnormE : 0 < ‖e‖ := norm_pos_iff.mpr hne
  have hltE : dist e v < ‖e‖ := hvE.trans_lt
    (by simpa only [one_mul] using mul_lt_mul_of_pos_right hsmallE hnormE)
  have hvne : v ≠ 0 := a3_projected_limit_nonzero e v hltE
  let F := PiLp.continuousLinearEquiv (p := 2) (𝕜 := ℂ) (β := fun _ : Fin r => E)
  refine ⟨F u, F v, a3_independent_of_l2_dist_lt_one d u horth (huD.trans_lt hsmallD), ?_, ?_⟩
  · intro h
    apply hvne
    exact F.injective (by simpa only [map_zero] using h)
  · intro B hB
    have hdu : Tendsto (fun n => F (a3ProjectedSequence D d n)) atTop (𝓝 (F u)) :=
      F.continuous.continuousAt.tendsto.comp hu
    have hev : Tendsto (fun n => F (a3ProjectedSequence C e n)) atTop (𝓝 (F v)) :=
      F.continuous.continuousAt.tendsto.comp hv
    apply a3_limit_pairing_zero B hdu hev
    filter_upwards [hPres B hB] with n hn
    have hemem : a3ProjectedSequence C e n ∈ (D n)ᗮ :=
      a3ProjectedSequence_mem C he n
    have hpair := (Submodule.mem_orthogonal _ _).mp hemem _ hn
    change ⟪F.symm (fun i => B (F (a3ProjectedSequence D d n) i)),
      a3ProjectedSequence C e n⟫_ℂ = 0 at hpair
    rw [PiLp.inner_apply] at hpair
    exact hpair

end Shifts

#print axioms Shifts.a3_limit_witness_from_projections
