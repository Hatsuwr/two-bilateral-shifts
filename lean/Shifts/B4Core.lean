import Shifts.Construction

/-! Recover the reducing core using only the forward approximants of FrameBridge. -/
noncomputable section
namespace Shifts.B4
open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {S U : E ≃ₗᵢ[ℂ] E} {n : ℕ} {M : Submodule ℂ (Fin n → E)} {e : E}

def core (S : E ≃ₗᵢ[ℂ] E) (M : Submodule ℂ (Fin n → E)) : Submodule ℂ (Fin n → E) where
  carrier := {x | ∀ a : ℤ, (fun i => (S ^ a) (x i)) ∈ M}
  zero_mem' := by intro a; simp; exact M.zero_mem
  add_mem' := by
    intro x y hx hy a
    simpa only [Pi.add_apply, map_add] using M.add_mem (hx a) (hy a)
  smul_mem' := by
    intro c x hx a
    simpa only [Pi.smul_apply, map_smul] using M.smul_mem c (hx a)

theorem core_closed (S : E ≃ₗᵢ[ℂ] E) (hc : IsClosed (M : Set (Fin n → E))) :
    IsClosed (core S M : Set (Fin n → E)) := by
  change IsClosed {x : Fin n → E | ∀ a : ℤ, (fun i => (S ^ a) (x i)) ∈ M}
  simp only [setOf_forall]
  exact isClosed_iInter fun a => hc.preimage
    (continuous_pi fun i => (S ^ a).continuous.comp (continuous_apply i))

theorem core_zpow (S : E ≃ₗᵢ[ℂ] E) (M : Submodule ℂ (Fin n → E)) (a : ℤ) :
    Preserves (core S M) (op (S ^ a)) := by
  intro x hx b
  change (fun i => (S ^ b) ((S ^ a) (x i))) ∈ M
  simpa only [zpow_add, LinearIsometryEquiv.coe_mul, Function.comp_apply] using hx (b+a)

theorem core_shift (S : E ≃ₗᵢ[ℂ] E) (M : Submodule ℂ (Fin n → E)) :
    Preserves (core S M) (op S) ∧ Preserves (core S M) (op S.symm) := by
  constructor
  · simpa only [zpow_one] using core_zpow S M 1
  · simpa only [zpow_neg_one] using core_zpow S M (-1)

theorem rotate_translate (R : Rotations S) (j : ℕ) (v : ℤ) (d : ℕ) (x : E) :
    (S ^ d) (R.U j ((S ^ (v-d)) x)) = R.a j (v-d) • (S ^ v) (R.U j x) := by
  rw [R.covariance, map_smul]
  have heq : S ^ d * S ^ (v-(d:ℤ)) = S ^ v := by
    rw [← zpow_natCast, ← zpow_add, show (d : ℤ) + (v-d) = v by omega]
  exact congrArg (fun Y : E ≃ₗᵢ[ℂ] E => R.a j (v-d) • Y (R.U j x)) heq

theorem controlled_translate {x : E} {C : ℝ}
    (hx : ∀ B : E →L[ℂ] E, ‖B x‖ ≤ C * multiplierSeminorm S e B) (hc : 0 ≤ C)
    (v : ℤ) (B : E →L[ℂ] E) :
    ‖B ((S ^ v) x)‖ ≤ C * multiplierSeminorm S e B := by
  have hh (z : E) : (S ^ v) (S z) = S ((S ^ v) z) :=
    congrArg (fun Y : E ≃ₗᵢ[ℂ] E => Y z) ((Commute.refl S).zpow_left v).eq
  exact (hx (B * op (S ^ v))).trans
    (mul_le_mul_of_nonneg_left (multiplier_right_bound S e _ hh B) hc)

theorem inverse_preserves (hs : Preserves M (op S.symm)) (hu : Preserves M (op U))
    (hp : ∃ q d : ℕ, ∃ c : ℂ, c ≠ 0 ∧ ∀ x, (U ^ (q+1)) x = c • (S ^ d) x) :
    Preserves M (op U.symm) := by
  obtain ⟨q, d, c, hc, hpow⟩ := hp
  intro x hx
  have he (z : E) : U.symm z = (U ^ q) ((S ^ d).symm (c⁻¹ • z)) := by
    apply U.injective
    rw [U.apply_symm_apply]
    have h := hpow ((S ^ d).symm (c⁻¹ • z))
    rw [pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply,
      LinearIsometryEquiv.apply_symm_apply, smul_inv_smul₀ hc] at h
    exact h.symm
  change (fun i => U.symm (x i)) ∈ M
  simp_rw [he]
  exact preserves_unitary_pow (S := U) hu q _
    (preserves_unitary_pow_symm (S := S) hs d _ (M.smul_mem c⁻¹ hx))


variable {D : ℕ → ℕ} {ε : ℕ → ℝ} {R : Rotations S}

/-- This is precisely the family of approximations offered by FrameBridge. -/
def Approx (S : E ≃ₗᵢ[ℂ] E) (e : E) (R : Rotations S) (D : ℕ → ℕ) (ε : ℕ → ℝ)
    (M : Submodule ℂ (Fin n → E)) : Prop :=
  ∀ k j : ℕ, j ≤ k → ∃ V : E →L[ℂ] E, Preserves M V ∧
    multiplierSeminorm S e (V - op S ^ (D k - 1) * op (R.U j)) ≤ ε k

theorem core_controlled (hc : IsClosed (M : Set (Fin n → E)))
    (hap : Approx S e R D ε M) (hε : Tendsto ε atTop (𝓝 0)) (j : ℕ)
    {x : Fin n → E} (hx : x ∈ core S M)
    (hh : ∀ i, ControlledInput (multiplierSeminorm S e) (x i)) :
    (fun i => R.U j (x i)) ∈ core S M := by
  intro v
  choose V hp hb using fun k => hap (k+j) j (Nat.le_add_left _ _)
  let d := fun k => D (k+j) - 1
  let a := fun k => v - (d k : ℤ)
  let c := fun k => R.a j (a k)
  let w := fun (k : ℕ) (i : Fin n) => (c k)⁻¹ • V k ((S ^ a k) (x i))
  have hw (k : ℕ) : w k ∈ M := M.smul_mem _ (hp k _ (hx (a k)))
  refine hc.mem_of_tendsto (f := w) (b := atTop) ?_ (Eventually.of_forall hw)
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_iff_dist_tendsto_zero.mpr
  obtain ⟨C, hC, hbound⟩ := hh i
  have ht := (hε.comp (tendsto_add_atTop_nat j)).const_mul C
  rw [mul_zero] at ht
  apply squeeze_zero (fun k => dist_nonneg) _ ht
  intro k
  let B := V k - op S ^ d k * op (R.U j)
  have h1 := (controlled_translate hbound hC (a k) B).trans
    (mul_le_mul_of_nonneg_left (hb k) hC)
  have hc1 : ‖c k‖ = 1 := R.unit _ _
  have hc0 : c k ≠ 0 := norm_ne_zero_iff.mp (by rw [hc1]; exact one_ne_zero)
  change dist ((c k)⁻¹ • V k ((S ^ a k) (x i))) ((S ^ v) (R.U j (x i))) ≤ _
  rw [dist_eq_norm, ← one_mul ‖_ - _‖, ← hc1, ← norm_smul, smul_sub, smul_inv_smul₀ hc0]
  unfold B at h1
  rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, isometry_pow_action] at h1
  change ‖V k ((S ^ a k) (x i)) - (S ^ d k) (R.U j ((S ^ (v-(d k:ℤ))) (x i)))‖ ≤ _ at h1
  rw [rotate_translate] at h1
  exact h1

theorem core_reduces [CompleteSpace E] (he : FourierGenerator S e)
    (hc : IsClosed (M : Set (Fin n → E))) (hap : Approx S e R D ε M)
    (hε : Tendsto ε atTop (𝓝 0)) (j : ℕ) :
    Preserves (core S M) (op (R.U j)) ∧ Preserves (core S M) (op (R.U j).symm) := by
  obtain ⟨hs, ht⟩ := core_shift S M
  have hcl := core_closed S hc
  have hd := controlled_dense he (core S M) hcl hs ht
  let f := fun x : Fin n → E => fun i => R.U j (x i)
  have hf : Continuous f := continuous_pi fun i => (R.U j).continuous.comp (continuous_apply i)
  have hu : Preserves (core S M) (op (R.U j)) := fun x hx =>
    closure_minimal (fun _ h => core_controlled hc hap hε j h.1 h.2) (hcl.preimage hf) (hd hx)
  exact ⟨hu, inverse_preserves ht hu (R.period j)⟩

end Shifts.B4
