import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The unitary limit in Section 3

Convergence on a dense set is promoted to strong convergence on the whole
Hilbert space for both the finite products and their inverses.  It is
important to control both directions: a strong limit of unitaries alone
need not be onto.
-/

noncomputable section
open Filter Topology

namespace Shifts.StrongLimit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Strong convergence of the operators and of their inverses. -/
def StrongStar (W : ℕ → E ≃ₗᵢ[ℂ] E) (V : E ≃ₗᵢ[ℂ] E) : Prop :=
  (∀ x : E, Tendsto (fun n => W n x) atTop (𝓝 (V x))) ∧
  (∀ x : E, Tendsto (fun n => (W n).symm x) atTop (𝓝 (V.symm x)))

/-- Strong convergence passes invariance of closed sets to the limit. -/
theorem StrongStar.preserves {W : ℕ → E ≃ₗᵢ[ℂ] E} {V : E ≃ₗᵢ[ℂ] E}
    (h : StrongStar W V) {M : Set E} (hc : IsClosed M)
    (hi : ∀ n, ∀ x ∈ M, W n x ∈ M) :
    ∀ x ∈ M, V x ∈ M := fun x hx =>
  hc.mem_of_tendsto (h.1 x) (Eventually.of_forall fun n => hi n x hx)

/-- The diagonal actions preserve any common closed invariant set of tuples.
In particular this applies to every level of the Hardy filtration. -/
theorem StrongStar.preserves_tuples {W : ℕ → E ≃ₗᵢ[ℂ] E} {V : E ≃ₗᵢ[ℂ] E}
    (h : StrongStar W V) {ι : Type*} {M : Set (ι → E)} (hc : IsClosed M)
    (hi : ∀ n, ∀ x ∈ M, (fun i => W n (x i)) ∈ M) :
    ∀ x ∈ M, (fun i => V (x i)) ∈ M := by
  intro x hx
  have ht : Tendsto (fun n i => W n (x i)) atTop (𝓝 (fun i => V (x i))) :=
    tendsto_pi_nhds.mpr fun i => h.1 (x i)
  exact hc.mem_of_tendsto ht (Eventually.of_forall fun n => hi n x hx)

variable (W : ℕ → E ≃ₗᵢ[ℂ] E) {D : Set E}

/-- Isometries have a common modulus of continuity, so Cauchy orbits on
a dense set suffice. -/
theorem cauchy_of_dense (hd : Dense D)
    (hf : ∀ x ∈ D, CauchySeq (fun n => W n x)) (x : E) :
    CauchySeq (fun n => W n x) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have h3 : 0 < ε / 3 := by positivity
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp (hd x) (ε/3) h3
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (hf y hy) (ε/3) h3
  refine ⟨N, fun m hm n hn => ?_⟩
  have hmn : dist (W m y) (W n y) < ε/3 := hN m hm n hn
  have hm' : dist (W m x) (W m y) < ε/3 := by simpa using hxy
  have hn' : dist (W n y) (W n x) < ε/3 := by rw [dist_comm]; simpa using hxy
  exact lt_of_le_of_lt (dist_triangle4 (W m x) (W m y) (W n y) (W n x))
    (by linarith)

/-- Pointwise limits of inverse families really are mutual inverses.
This follows by evaluating the distance after a single isometry. -/
theorem limit_right_inverse {F G : E → E}
    (hf : ∀ x : E, Tendsto (fun n => W n x) atTop (𝓝 (F x)))
    (hg : ∀ x : E, Tendsto (fun n => (W n).symm x) atTop (𝓝 (G x))) :
    Function.RightInverse G F := by
  intro x
  have ha : Tendsto (fun n => dist (W n (G x)) x) atTop (𝓝 (dist (F (G x)) x)) :=
    (hf (G x)).dist tendsto_const_nhds
  have hb : Tendsto (fun n => dist (W n (G x)) x) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := G x)).dist (hg x)
    have he : (fun n => dist (W n (G x)) x) = fun n => dist (G x) ((W n).symm x) := by
      funext n
      rw [← (W n).isometry.dist_eq (G x) ((W n).symm x), (W n).apply_symm_apply]
    rw [he]
    simpa only [dist_self] using h
  exact dist_eq_zero.mp (tendsto_nhds_unique ha hb)

variable [CompleteSpace E]

/-- A pair of pointwise Cauchy hypotheses on dense inputs yields a unitary
limit and strong convergence in both directions. -/
theorem exists_of_dense (hd : Dense D)
    (hf : ∀ x ∈ D, CauchySeq (fun n => W n x))
    (hg : ∀ x ∈ D, CauchySeq (fun n => (W n).symm x)) :
    ∃ V : E ≃ₗᵢ[ℂ] E, StrongStar W V := by
  choose F hF using fun x => cauchySeq_tendsto_of_complete (cauchy_of_dense W hd hf x)
  choose G hG using fun x => cauchySeq_tendsto_of_complete
    (cauchy_of_dense (fun n => (W n).symm) hd hg x)
  have hadd (x y : E) : F (x + y) = F x + F y := by
    apply tendsto_nhds_unique (hF (x + y))
    simp only [map_add]
    exact (hF x).add (hF y)
  have hsmul (a : ℂ) (x : E) : F (a • x) = a • F x := by
    apply tendsto_nhds_unique (hF (a • x))
    simp only [map_smul]
    exact (hF x).const_smul a
  have hnorm (x : E) : ‖F x‖ = ‖x‖ := by
    apply tendsto_nhds_unique (hF x).norm
    simp only [LinearIsometryEquiv.norm_map]
    exact tendsto_const_nhds
  let V : E ≃ₗᵢ[ℂ] E :=
    { toFun := F
      invFun := G
      left_inv := limit_right_inverse (fun n => (W n).symm) hG hF
      right_inv := limit_right_inverse W hF hG
      map_add' := hadd
      map_smul' := hsmul
      norm_map' := hnorm }
  exact ⟨V, hF, hG⟩

/-- Quantitative form.  For the bounded inputs D of the paper, b can be
the essential supremum norm. No uniform operator-norm assumption on the
increments is needed. -/
theorem exists_of_summable (hd : Dense D) (d : ℕ → ℝ) (b : E → ℝ)
    (hs : Summable d)
    (hf : ∀ x ∈ D, ∀ n, dist (W n x) (W (n+1) x) ≤ d n * b x)
    (hg : ∀ x ∈ D, ∀ n, dist ((W n).symm x) ((W (n+1)).symm x) ≤ d n * b x) :
    ∃ V : E ≃ₗᵢ[ℂ] E, StrongStar W V ∧
      ∀ x ∈ D, ∀ n,
        dist (W n x) (V x) ≤ (∑' k : ℕ, d (n+k)) * b x ∧
        dist ((W n).symm x) (V.symm x) ≤ (∑' k : ℕ, d (n+k)) * b x := by
  obtain ⟨V, hV⟩ := exists_of_dense W hd
    (fun x hx => cauchySeq_of_dist_le_of_summable _ (hf x hx) (hs.mul_right (b x)))
    (fun x hx => cauchySeq_of_dist_le_of_summable _ (hg x hx) (hs.mul_right (b x)))
  refine ⟨V, hV, fun x hx n => ?_⟩
  rw [← tsum_mul_right]
  exact ⟨dist_le_tsum_of_dist_le_of_tendsto _ (hf x hx) (hs.mul_right (b x)) (hV.1 x) n,
    dist_le_tsum_of_dist_le_of_tendsto _ (hg x hx) (hs.mul_right (b x)) (hV.2 x) n⟩

end Shifts.StrongLimit

