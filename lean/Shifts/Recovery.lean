import Shifts.Orbit

/-! Passing from approximation by the forward algebra to a genuine reducing
subspace for a weighted rotation. Only action on a dense family is needed.
The approximants may have unbounded operator norms. -/

noncomputable section
namespace Shifts
open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {n : ℕ}

/-- The approximation conclusion of the rotation extraction step, on a
family of inputs dense in the subspace under study. -/
def RecoveredOn (S T U : E ≃ₗᵢ[ℂ] E) (M : Submodule ℂ (Fin n → E)) : Prop :=
  ∃ D : Set (Fin n → E), D ⊆ M ∧ (M : Set (Fin n → E)) ⊆ closure D ∧
    ∀ x ∈ D, ∃ (d : ℕ → ℕ) (V : ℕ → E →L[ℂ] E),
      (∀ k, V k ∈ closure (generated S.toContinuousLinearEquiv.toContinuousLinearMap
        T.toContinuousLinearEquiv.toContinuousLinearMap : Set (E →L[ℂ] E))) ∧
      ∀ i, Tendsto (fun k => ‖V k (x i) - (S ^ d k) (U (x i))‖) atTop (𝓝 0)

/-- A norm limit of operators preserving a closed subspace preserves it. -/
theorem invariant_norm_closure {A : Set (E →L[ℂ] E)} {M : Submodule ℂ (Fin n → E)}
    (hc : IsClosed (M : Set (Fin n → E))) (h : Invariant A M) :
    Invariant (closure A) M := by
  intro B hB x hx
  let f : (E →L[ℂ] E) → (Fin n → E) := fun C i => C (x i)
  have hf : Continuous f :=
    continuous_pi fun _ => continuous_id.clm_apply continuous_const
  have hsub : A ⊆ f ⁻¹' (M : Set (Fin n → E)) := fun C hC => h C hC x hx
  exact closure_minimal hsub (hc.preimage hf) hB

theorem preserves_unitary_pow {S : E ≃ₗᵢ[ℂ] E} {M : Submodule ℂ (Fin n → E)}
    (hs : Preserves M S.toContinuousLinearEquiv.toContinuousLinearMap) (d : ℕ) :
    Preserves M (S ^ d).toContinuousLinearEquiv.toContinuousLinearMap := by
  induction d with
  | zero => rw [pow_zero]; exact fun _ hx => hx
  | succ d ih => rw [pow_succ']; exact fun x hx => hs _ (ih x hx)

theorem preserves_unitary_pow_symm {S : E ≃ₗᵢ[ℂ] E} {M : Submodule ℂ (Fin n → E)}
    (hb : Preserves M S.symm.toContinuousLinearEquiv.toContinuousLinearMap) (d : ℕ) :
    Preserves M (S ^ d).symm.toContinuousLinearEquiv.toContinuousLinearMap := by
  induction d with
  | zero => rw [pow_zero]; exact fun _ hx => hx
  | succ d ih => rw [pow_succ']; exact fun x hx => ih _ (hb x hx)

/-- Remove the increasing powers by applying them backwards inside M. -/
theorem preserves_of_recovery (S T U : E ≃ₗᵢ[ℂ] E) (M : Submodule ℂ (Fin n → E))
    (hc : IsClosed (M : Set (Fin n → E)))
    (hs : Preserves M S.toContinuousLinearEquiv.toContinuousLinearMap)
    (hb : Preserves M S.symm.toContinuousLinearEquiv.toContinuousLinearMap)
    (ht : Preserves M T.toContinuousLinearEquiv.toContinuousLinearMap)
    (hr : RecoveredOn S T U M) :
    Preserves M U.toContinuousLinearEquiv.toContinuousLinearMap := by
  obtain ⟨D, hD, hdense, hDapprox⟩ := hr
  let f : (Fin n → E) → (Fin n → E) := fun x i => U (x i)
  have hf : Continuous f := continuous_pi fun i => U.continuous.comp (continuous_apply i)
  suffices hsub : D ⊆ f ⁻¹' (M : Set (Fin n → E)) from
    fun _ hx => closure_minimal hsub (hc.preimage hf) (hdense hx)
  intro x hx
  obtain ⟨d, V, hV, hlim⟩ := hDapprox x hx
  let w : ℕ → Fin n → E := fun k i => (S ^ d k).symm (V k (x i))
  have hw (k : ℕ) : w k ∈ M := by
    have hv := invariant_norm_closure hc (preserves_generated hs ht) _ (hV k) x (hD hx)
    exact preserves_unitary_pow_symm (S := S) hb (d k) _ hv
  have hconv : Tendsto w atTop (𝓝 (f x)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_iff_dist_tendsto_zero.mpr
    have he (k : ℕ) : dist (w k i) (f x i) = ‖V k (x i) - (S ^ d k) (U (x i))‖ := by
      rw [← (S ^ d k).isometry.dist_eq, dist_eq_norm]
      simp only [w, f, LinearIsometryEquiv.apply_symm_apply]
    simp_rw [he]
    exact hlim i
  exact hc.mem_of_tendsto hconv (Eventually.of_forall hw)

/-- The finite orbit relation makes the recovered invariance two-sided. -/
theorem reduces_of_recovery (S T U : E ≃ₗᵢ[ℂ] E) (M : Submodule ℂ (Fin n → E))
    (hc : IsClosed (M : Set (Fin n → E)))
    (hs : Preserves M S.toContinuousLinearEquiv.toContinuousLinearMap)
    (hb : Preserves M S.symm.toContinuousLinearEquiv.toContinuousLinearMap)
    (ht : Preserves M T.toContinuousLinearEquiv.toContinuousLinearMap)
    (hr : RecoveredOn S T U M)
    (hp : ∃ q d : ℕ, ∃ c : ℂ, c ≠ 0 ∧ ∀ x, (U ^ (q+1)) x = c • (S ^ d) x) :
    Preserves M U.toContinuousLinearEquiv.toContinuousLinearMap ∧
    Preserves M U.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
  have hu := preserves_of_recovery S T U M hc hs hb ht hr
  refine ⟨hu, ?_⟩
  obtain ⟨q, d, c, hc0, hpow⟩ := hp
  intro x hx
  have he (z : E) : U.symm z = (U ^ q) ((S ^ d).symm (c⁻¹ • z)) := by
    apply U.injective
    rw [U.apply_symm_apply]
    have h1 := hpow ((S ^ d).symm (c⁻¹ • z))
    rw [pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply,
      LinearIsometryEquiv.apply_symm_apply, smul_inv_smul₀ hc0] at h1
    exact h1.symm
  change (fun i => U.symm (x i)) ∈ M
  simp_rw [he]
  exact preserves_unitary_pow (S := U) hu q _
    (preserves_unitary_pow_symm (S := S) hb d _ (M.smul_mem c⁻¹ hx))

end Shifts
