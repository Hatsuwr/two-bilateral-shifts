import Shifts.B4Hull

/-! Identify the bilateral span of the wandering columns with the orthogonal
difference of the two recovered subspaces. -/
noncomputable section
namespace Shifts.B4
open Set Filter Topology
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {S U : E ≃ₗᵢ[ℂ] E} {n : ℕ} {M : Submodule ℂ (Fin n → E)} {e : E}

abbrev Amp (n : ℕ) (E : Type*) := PiLp 2 (fun _ : Fin n => E)

theorem core_move (a : ℤ) {x : Amp n E} (hx : x ∈ hilbertCopy (core S M)) :
    (ampShift S n ^ a) x ∈ hilbertCopy (core S M) := by
  change (fun i => ((ampShift S n ^ a) x) i) ∈ core S M
  simp_rw [ampShift_zpow_apply]
  exact core_zpow S M a (fun i => x i) hx

theorem hull_lift (S : E ≃ₗᵢ[ℂ] E) (M : Submodule ℂ (Fin n → E))
    (G : Submodule ℂ (Amp n E)) (hc : IsClosed (G : Set (Amp n E)))
    (hr : ∀ a : ℤ, ∀ x ∈ hilbertCopy M, (ampShift S n ^ a) x ∈ G) :
    hilbertCopy (hull S M) ≤ G := by
  let J := PiLp.continuousLinearEquiv (p := 2) (𝕜 := ℂ) (β := fun _ : Fin n => E)
  have hle : hull S M ≤ G.comap J.symm.toLinearEquiv.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (iSup_le ?_) (hc.preimage J.symm.continuous)
    intro a
    rintro _ ⟨x, hx, rfl⟩
    have h : J.symm (diagonal (S ^ a) n x) = (ampShift S n ^ a) (J.symm x) := by
      ext i
      rw [ampShift_zpow_apply]
      rfl
    change J.symm (diagonal (S ^ a) n x) ∈ G
    rw [h]
    exact hr a _ hx
  intro x hx
  exact hle (show J x ∈ hull S M from hx)

theorem span_le_hull (S : E ≃ₗᵢ[ℂ] E) (M : Submodule ℂ (Fin n → E)) :
    Wold.bilateral (ampShift S n) (hilbertCopy M) ≤ hilbertCopy (hull S M) := by
  refine iSup_le fun a => ?_
  rintro _ ⟨w, hw, rfl⟩
  change (fun i => ((ampShift S n ^ a) w) i) ∈ hull S M
  simp_rw [ampShift_zpow_apply]
  exact hull_mem (x := fun i => w i) hw.1 S a

theorem core_orthogonal (S : E ≃ₗᵢ[ℂ] E) (M : Submodule ℂ (Fin n → E)) :
    hilbertCopy (core S M) ≤ (Wold.bilateral (ampShift S n) (hilbertCopy M))ᗮ := by
  let Y := ampShift S n
  let K := hilbertCopy M
  intro x hx
  rw [Wold.bilateral, ← Submodule.iInf_orthogonal, Submodule.mem_iInf]
  intro a
  rintro _ ⟨w, hw, rfl⟩
  have hs := core_move (-a) hx
  rw [zpow_neg] at hs
  have hh : Y.symm ((Y ^ a).symm x) ∈ K :=
    core_le S M (show (fun i => (Y.symm ((Y ^ a).symm x)) i) ∈ core S M from
      (core_shift S M).2 _ hs)
  have hz := ((Wold.mem_wander Y K).mp hw).2 _ hh
  rw [Y.apply_symm_apply] at hz
  change ⟪(Y ^ a) w, x⟫_ℂ = 0
  rw [LinearIsometryEquiv.inner_map_eq_flip, inner_eq_zero_symm]
  exact hz

variable [CompleteSpace E]

theorem hull_le_sum (hc : IsClosed (M : Set (Fin n → E))) (hs : Preserves M (op S)) :
    hilbertCopy (hull S M) ≤ (hilbertCopy (core S M) ⊔
      Wold.bilateral (ampShift S n) (hilbertCopy M)).topologicalClosure := by
  let J := PiLp.continuousLinearEquiv (p := 2) (𝕜 := ℂ) (β := fun _ : Fin n => E)
  letI : CompleteSpace (Amp n E) := inferInstanceAs (CompleteSpace (Fin n → E))
  let K := hilbertCopy M
  let Y := ampShift S n
  let G := (hilbertCopy (core S M) ⊔ Wold.bilateral Y K).topologicalClosure
  have hg : IsClosed (G : Set (Amp n E)) := isClosed_closure
  have hi : ∀ x ∈ K, Y x ∈ K := fun x hx => hs (J x) hx
  apply hull_lift S M G isClosed_closure
  intro a
  let L := G.comap (Y ^ a).toLinearEquiv.toLinearMap
  change K ≤ L
  rw [(Wold.decomposition Y K (hc.preimage J.continuous) hi).1]
  refine sup_le ?_ (Submodule.topologicalClosure_minimal _ (iSup_le ?_)
    (hg.preimage (Y ^ a).continuous))
  · change Wold.tail (ampShift S n) (hilbertCopy M) ≤ L
    rw [tail_eq_core hs]
    intro x hx
    exact Submodule.le_topologicalClosure _ (Submodule.mem_sup_left (core_move a hx))
  · intro k
    rintro _ ⟨w, hw, rfl⟩
    change (Y ^ a) ((Y ^ k) w) ∈ G
    have h : (Y ^ a) ((Y ^ k) w) = (Y ^ (a+k)) w := by
      rw [zpow_add, zpow_natCast]; rfl
    rw [h]
    have hm : (Y ^ (a+k)) w ∈ Wold.bilateral Y K := by
      let f (b : ℤ) := (Wold.wander Y K).map ((Y ^ b).toLinearEquiv : Amp n E →ₗ[ℂ] Amp n E)
      apply le_iSup f (a+(k:ℤ))
      exact Submodule.mem_map_of_mem hw
    exact (hilbertCopy (core S M) ⊔ Wold.bilateral Y K).le_topologicalClosure
      (Submodule.mem_sup_right hm)

theorem span_eq_difference (hc : IsClosed (M : Set (Fin n → E))) (hs : Preserves M (op S)) :
    (Wold.bilateral (ampShift S n) (hilbertCopy M)).topologicalClosure =
      hilbertCopy (hull S M) ⊓ (hilbertCopy (core S M))ᗮ := by
  let J := PiLp.continuousLinearEquiv (p := 2) (𝕜 := ℂ) (β := fun _ : Fin n => E)
  letI : CompleteSpace (Amp n E) := inferInstanceAs (CompleteSpace (Fin n → E))
  let K := hilbertCopy (core S M)
  let B := Wold.bilateral (ampShift S n) (hilbertCopy M)
  have hk : IsClosed (K : Set (Amp n E)) := (core_closed S hc).preimage J.continuous
  letI : CompleteSpace K := hk.completeSpace_coe
  have hkb : K ≤ Bᗮ := core_orthogonal S M
  apply le_antisymm
  · refine le_inf (B.topologicalClosure_minimal (span_le_hull S M)
      ((hull_closed S M).preimage J.continuous)) ?_
    rw [← Submodule.orthogonal_orthogonal_eq_closure]
    exact Submodule.orthogonal_le hkb
  · intro x hx
    have hl : x ∈ (K ⊔ B).topologicalClosure := hull_le_sum hc hs hx.1
    rw [← Submodule.orthogonal_orthogonal_eq_closure, ← Submodule.inf_orthogonal] at hl
    rw [← Submodule.orthogonal_orthogonal_eq_closure]
    intro y hy
    obtain ⟨a, ha, z, hz, rfl⟩ := K.exists_add_mem_mem_orthogonal y
    have hz' : z ∈ Bᗮ := (Bᗮ.add_mem_iff_right (hkb ha)).mp hy
    rw [inner_add_left, hx.2 a ha, hl z ⟨hz, hz'⟩, zero_add]


/-- Apply this to rank-one scalar operators for a constant-fibre description
of the whole bilateral span. -/
theorem span_invariant {D : ℕ → ℕ} {ε : ℕ → ℝ} {R : Rotations S}
    (he : FourierGenerator S e) (hu : ‖e‖ = 1)
    (hc : IsClosed (M : Set (Fin n → E))) (hs : Preserves M (op S))
    (hap : Approx S e R D ε M) (hε : Tendsto ε atTop (𝓝 0)) :
    let G := (Wold.bilateral (ampShift S n) (hilbertCopy M)).topologicalClosure
    ∀ C : E →L[ℂ] E, ∀ x ∈ G, ∀ y : Amp n E, (∀ i, y i = C (x i)) → y ∈ G := by
  rw [span_eq_difference hc hs]
  obtain ⟨ht, hh⟩ := core_hull_invariant he hu hc hs hap hε
  let J := PiLp.continuousLinearEquiv (p := 2) (𝕜 := ℂ) (β := fun _ : Fin n => E)
  intro G C x hx y hy
  have hxy : J y = fun i => C (J x i) := funext hy
  constructor
  · change J y ∈ hull S M
    rw [hxy]
    exact hh C (J x) hx.1
  · intro z hz
    let v := J.symm (fun i => ContinuousLinearMap.adjoint C (z i))
    have hv : v ∈ hilbertCopy (core S M) := ht (ContinuousLinearMap.adjoint C) (J z) hz
    have h := hx.2 v hv
    rw [PiLp.inner_apply] at h ⊢
    simp_rw [hy, ← ContinuousLinearMap.adjoint_inner_left]
    exact h


/-- Squared error on a full unit wandering column. Use with the extraction error
A = V - S^d R.U j to obtain the factor sqrt n in the entry estimate. -/
theorem column_error (he : FourierGenerator S e) (hu : ‖e‖ = 1)
    (hs : Preserves M (op S)) {w : Amp n E}
    (hw : w ∈ Wold.wander (ampShift S n) (hilbertCopy M)) (hn : ‖w‖ = 1)
    {A : E →L[ℂ] E} {b : ℝ} (hb : multiplierSeminorm S e A ≤ b) :
    (∑ i, ‖A (w i)‖ ^ 2) ≤ n * b ^ 2 := by
  have h (i : Fin n) : ‖A (w i)‖ ^ 2 ≤ b ^ 2 := by
    have hh := wandering_bound he hu hs hw i A
    rw [hn, one_mul] at hh
    exact pow_le_pow_left₀ (norm_nonneg _) (hh.trans hb) _
  exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)).trans_eq (by simp)

end Shifts.B4
