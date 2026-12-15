import Shifts.B4Columns

/-! The bilateral hull of a forward invariant subspace can be recovered from the
same one-sided estimates, using the Wold decomposition and the column bound. -/
noncomputable section
namespace Shifts.B4
open Set Filter Topology
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {S U : E ≃ₗᵢ[ℂ] E} {n : ℕ} {M : Submodule ℂ (Fin n → E)} {e : E}

variable {D : ℕ → ℕ} {ε : ℕ → ℝ} {R : Rotations S}

def diagonal (U : E ≃ₗᵢ[ℂ] E) (n : ℕ) : (Fin n → E) →L[ℂ] (Fin n → E) :=
  ContinuousLinearMap.pi fun i => (op U).comp (ContinuousLinearMap.proj i)

def hull (S : E ≃ₗᵢ[ℂ] E) (M : Submodule ℂ (Fin n → E)) : Submodule ℂ (Fin n → E) :=
  (⨆ a : ℤ, M.map (diagonal (S ^ a) n).toLinearMap).topologicalClosure

theorem hull_closed (S : E ≃ₗᵢ[ℂ] E) (M : Submodule ℂ (Fin n → E)) :
    IsClosed (hull S M : Set (Fin n → E)) := isClosed_closure

theorem hull_mem {x : Fin n → E} (hx : x ∈ M) (S : E ≃ₗᵢ[ℂ] E) (a : ℤ) :
    (fun i => (S ^ a) (x i)) ∈ hull S M := by
  apply Submodule.le_topologicalClosure
  exact (le_iSup (fun b : ℤ => M.map (diagonal (S ^ b) n).toLinearMap) a)
    (Submodule.mem_map_of_mem hx)

theorem le_hull (S : E ≃ₗᵢ[ℂ] E) (M : Submodule ℂ (Fin n → E)) : M ≤ hull S M := by
  intro x hx
  simpa using hull_mem hx S 0

theorem core_le (S : E ≃ₗᵢ[ℂ] E) (M : Submodule ℂ (Fin n → E)) : core S M ≤ M := by
  intro x hx
  simpa using hx 0

theorem hull_preserves (h : ∀ a : ℤ, ∀ x ∈ M, (fun i => U ((S ^ a) (x i))) ∈ hull S M) :
    Preserves (hull S M) (op U) := by
  let K := (hull S M).comap (diagonal U n).toLinearMap
  change hull S M ≤ K
  refine Submodule.topologicalClosure_minimal _ (iSup_le ?_)
    ((hull_closed S M).preimage (diagonal U n).continuous)
  intro a
  rintro _ ⟨x, hx, rfl⟩
  exact h a x hx

theorem hull_zpow (S : E ≃ₗᵢ[ℂ] E) (M : Submodule ℂ (Fin n → E)) (a : ℤ) :
    Preserves (hull S M) (op (S ^ a)) := by
  apply hull_preserves
  intro b x hx
  simpa only [zpow_add, LinearIsometryEquiv.coe_mul, Function.comp_apply] using hull_mem hx S (a+b)

theorem hull_shift (S : E ≃ₗᵢ[ℂ] E) (M : Submodule ℂ (Fin n → E)) :
    Preserves (hull S M) (op S) ∧ Preserves (hull S M) (op S.symm) := by
  constructor
  · simpa only [zpow_one] using hull_zpow S M 1
  · simpa only [zpow_neg_one] using hull_zpow S M (-1)

theorem hull_controlled (hap : Approx S e R D ε M) (hε : Tendsto ε atTop (𝓝 0)) (j : ℕ)
    {x : Fin n → E} (hx : x ∈ M)
    (hh : ∀ i, ControlledInput (multiplierSeminorm S e) (x i)) :
    (fun i => R.U j (x i)) ∈ hull S M := by
  choose V hp hb using fun k => hap (k+j) j (Nat.le_add_left _ _)
  let d := fun k => D (k+j) - 1
  let w := fun (k : ℕ) (i : Fin n) => (S ^ d k).symm (V k (x i))
  have hw (k : ℕ) : w k ∈ hull S M :=
    preserves_unitary_pow_symm (S := S) (hull_shift S M).2 (d k) _ (le_hull S M (hp k x hx))
  refine (hull_closed S M).mem_of_tendsto (f := w) (b := atTop) ?_ (Eventually.of_forall hw)
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_iff_dist_tendsto_zero.mpr
  obtain ⟨C, hC, hbound⟩ := hh i
  have ht := (hε.comp (tendsto_add_atTop_nat j)).const_mul C
  rw [mul_zero] at ht
  apply squeeze_zero (fun k => dist_nonneg) _ ht
  intro k
  have h1 := (hbound _).trans (mul_le_mul_of_nonneg_left (hb k) hC)
  rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, isometry_pow_action] at h1
  rw [← (S ^ d k).isometry.dist_eq, dist_eq_norm]
  simp only [w, LinearIsometryEquiv.apply_symm_apply]
  exact h1

theorem tail_eq_core (hs : Preserves M (op S)) :
    Wold.tail (ampShift S n) (hilbertCopy M) = hilbertCopy (core S M) := by
  let J := PiLp.continuousLinearEquiv (p := 2) (𝕜 := ℂ) (β := fun _ : Fin n => E)
  let Y := ampShift S n
  let K := hilbertCopy M
  have hi : ∀ x ∈ K, Y x ∈ K := fun x hx => hs (J x) hx
  refine le_antisymm ?_ (Wold.le_tail Y K (fun x hx => core_le S M (show J x ∈ core S M from hx))
    (fun x hx => (core_shift S M).2 (J x) hx))
  intro x hx a
  have h : (Y ^ a) x ∈ Wold.tail Y K := by
    induction a using Int.induction_on with
    | hz => simpa using hx
    | hp k ih =>
      rw [add_comm, zpow_add, zpow_one]
      exact Wold.tail_invariant Y K hi ih
    | hn k ih =>
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one]
      exact Wold.tail_symm_invariant Y K ih
  have hm : (fun i => ((ampShift S n ^ a) x) i) ∈ M := Wold.tail_le Y K h
  simp_rw [ampShift_zpow_apply] at hm
  exact hm

theorem rotate_hull (R : Rotations S) (j : ℕ) (a : ℤ) {x : Fin n → E}
    (hx : (fun i => R.U j (x i)) ∈ hull S M) :
    (fun i => R.U j ((S ^ a) (x i))) ∈ hull S M := by
  simp_rw [R.covariance]
  exact (hull S M).smul_mem _ (hull_zpow S M a _ hx)

theorem hull_reduces [CompleteSpace E] (he : FourierGenerator S e) (hu : ‖e‖ = 1)
    (hc : IsClosed (M : Set (Fin n → E))) (hs : Preserves M (op S))
    (hap : Approx S e R D ε M) (hε : Tendsto ε atTop (𝓝 0)) (j : ℕ) :
    Preserves (hull S M) (op (R.U j)) ∧ Preserves (hull S M) (op (R.U j).symm) := by
  let J := PiLp.continuousLinearEquiv (p := 2) (𝕜 := ℂ) (β := fun _ : Fin n => E)
  let Y := ampShift S n
  let K := hilbertCopy M
  letI : CompleteSpace (PiLp 2 (fun _ : Fin n => E)) :=
    inferInstanceAs (CompleteSpace (Fin n → E))
  have hi : ∀ x ∈ K, Y x ∈ K := fun x hx => hs (J x) hx
  let L := (diagonal (R.U j) n).comp J.toContinuousLinearMap
  let G := (hull S M).comap L.toLinearMap
  have hsub : K ≤ G := by
    rw [(Wold.decomposition Y K (hc.preimage J.continuous) hi).1]
    refine sup_le ?_ (Submodule.topologicalClosure_minimal _ (iSup_le ?_)
      ((hull_closed S M).preimage L.continuous))
    · change Wold.tail (ampShift S n) (hilbertCopy M) ≤ G
      rw [tail_eq_core hs]
      intro x hx
      exact le_hull S M (core_le S M ((core_reduces he hc hap hε j).1 (J x) hx))
    · intro k
      rintro _ ⟨w, hw, rfl⟩
      have ha : (fun i => R.U j (w i)) ∈ hull S M :=
        hull_controlled hap hε j (x := fun i => w i) hw.1
          (fun i => ⟨‖w‖, norm_nonneg _, wandering_bound he hu hs hw i⟩)
      have hb := rotate_hull R j (k : ℤ) ha
      change (fun i => R.U j (((ampShift S n) ^ k) w i)) ∈ hull S M
      simp_rw [← zpow_natCast, ampShift_zpow_apply]
      exact hb
  have hf : Preserves (hull S M) (op (R.U j)) := by
    apply hull_preserves
    intro a x hx
    exact rotate_hull R j a (x := x) (hsub (show J.symm x ∈ K from hx))
  exact ⟨hf, inverse_preserves (hull_shift S M).2 hf (R.period j)⟩


theorem all_diagonal [CompleteSpace E] (he : FourierGenerator S e)
    (hc : IsClosed (M : Set (Fin n → E)))
    (hs : Preserves M (op S) ∧ Preserves M (op S.symm))
    (hr : ∀ j, Preserves M (op (R.U j)) ∧ Preserves M (op (R.U j).symm)) :
    ∀ C : E →L[ℂ] E, Preserves M C := by
  let family : Option ℕ → E ≃ₗᵢ[ℂ] E := fun i => i.elim S R.U
  apply preserves_of_scalar_commutant family _ M hc
  · intro i
    cases i with
    | none => exact hs.1
    | some j => exact (hr j).1
  · intro i
    cases i with
    | none => exact hs.2
    | some j => exact (hr j).2
  · intro B hB
    exact commutant_scalar he R.U R.a R.unit R.separate R.covariance B (hB none)
      (fun j => hB (some j))

/-- Both constant-fibre conclusions at the exact forward-only FrameBridge interface. -/
theorem core_hull_invariant [CompleteSpace E] (he : FourierGenerator S e) (hu : ‖e‖ = 1)
    (hc : IsClosed (M : Set (Fin n → E))) (hs : Preserves M (op S))
    (hap : Approx S e R D ε M) (hε : Tendsto ε atTop (𝓝 0)) :
    (∀ C : E →L[ℂ] E, Preserves (core S M) C) ∧
    (∀ C : E →L[ℂ] E, Preserves (hull S M) C) :=
  ⟨all_diagonal (R := R) he (core_closed S hc) (core_shift S M)
      (core_reduces he hc hap hε),
    all_diagonal (R := R) he (hull_closed S M) (hull_shift S M)
      (hull_reduces he hu hc hs hap hε)⟩

end Shifts.B4
