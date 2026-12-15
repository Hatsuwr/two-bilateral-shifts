import Shifts.Analytic

/-! Finite approximation and density after adjoining the inverse shift. -/
noncomputable section
namespace Shifts
open Set Filter
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {A : Subalgebra ℂ (E →L[ℂ] E)} {B : E →L[ℂ] E}

/-- Convert finite simultaneous approximation to membership in the strong
operator closure, with no uniform operator norm bound. -/
theorem mem_sot_of_finite {U : Set (E →L[ℂ] E)}
    (h : ∀ (n : ℕ) (x : Fin n → E), (fun i => B (x i)) ∈ closure (orbit U x)) :
    B ∈ sotClosure U := by
  classical
  apply mem_closure_iff_nhds.mpr
  intro V hV
  rw [nhds_pi, Filter.mem_pi] at hV
  obtain ⟨I, hI, t, ht, hs⟩ := hV
  letI := hI.fintype
  let f := (Fintype.equivFin I).symm
  let x := fun i => (f i).val
  have hv : (univ.pi fun i => t (x i)) ∈ 𝓝 (fun i => B (x i)) :=
    set_pi_mem_nhds (finite_univ) (fun i _ => ht (x i))
  obtain ⟨_, hm, C, hC, rfl⟩ := mem_closure_iff_nhds.mp (h _ x) _ hv
  refine ⟨_, hs ?_, C, hC, rfl⟩
  intro y hy
  obtain ⟨i, hi⟩ := f.surjective ⟨y, hy⟩
  have hxi : x i = y := congrArg Subtype.val hi
  simpa only [hxi] using hm i (mem_univ _)

variable [CompleteSpace E]

/-- Finite scalar tests already force finite simultaneous approximation
because the orbit of a linear algebra is a linear space. -/
theorem finite_of_weak (hb : WeakAdherent (A : Set (E →L[ℂ] E)) B)
    {n : ℕ} (x : Fin n → E) : (fun i => B (x i)) ∈ closure (orbit A x) := by
  let F := PiLp.continuousLinearEquiv (p := 2) (𝕜 := ℂ) (β := fun _ : Fin n => E)
  let K := hilbertCopy (orbitSpace A x)
  letI : CompleteSpace (PiLp 2 (fun _ : Fin n => E)) :=
    inferInstanceAs (CompleteSpace (Fin n → E))
  have h : F.symm (fun i => B (x i)) ∈ K.topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure]
    intro y hy
    rw [inner_eq_zero_symm, PiLp.inner_apply]
    apply weak_sum_zero (x := x) (y := F y) _ hb
    intro C hC
    have h' : F.symm (fun i => C (x i)) ∈ K := ⟨C, hC, rfl⟩
    exact hy _ h'
  have hm : MapsTo F (K : Set _) (orbit A x) := fun _ hv => hv
  exact hm.closure F.continuous h

/-- The weak and strong operator closures of any unital operator algebra
coincide. This argument also validates the finite scalar tests. -/
theorem wot_eq_sot (A : Subalgebra ℂ (E →L[ℂ] E)) :
    wotClosure (A : Set (E →L[ℂ] E)) = sotClosure (A : Set (E →L[ℂ] E)) :=
  Subset.antisymm (fun _ hb =>
    mem_sot_of_finite fun _ x => finite_of_weak (wotClosure_weak hb) x)
    (sotClosure_subset_wotClosure _)

theorem weakAdherent_iff : WeakAdherent (A : Set (E →L[ℂ] E)) B ↔
    B ∈ wotClosure (A : Set (E →L[ℂ] E)) :=
  ⟨fun h => (wot_eq_sot A).symm ▸ mem_sot_of_finite (U := (A : Set _))
    (fun _ x => finite_of_weak h x), wotClosure_weak⟩

variable {S T : E ≃ₗᵢ[ℂ] E} {e : E} {n : ℕ}

theorem ExactOrder.consequences (h : ExactOrder S T n) :
    let W := (wotAlgebra (pairAlg S T) : Set (E →L[ℂ] E))
    TransitiveAt W n ∧ ¬ TransitiveAt W (n+1) ∧ sotClosure W = W ∧
    ContinuousLinearMap.adjoint (op S) ∉ W ∧ W ≠ univ := by
  have hx : ContinuousLinearMap.adjoint (op S) ∉ wotClosure (pairAlg S T : Set _) := by
    rw [adjoint_op]
    intro hm
    exact one_ne_zero (h.2.2.2.symm.trans (Metric.infDist_zero_of_mem hm))
  refine ⟨fun x hl y => closure_mono (image_mono subset_wotClosure) (h.1 x hl y),
    h.2.1, (wot_eq_sot (wotAlgebra _)).symm.trans (wotClosure_idem _), hx, ?_⟩
  intro he
  exact hx (show ContinuousLinearMap.adjoint (op S) ∈ (wotAlgebra (pairAlg S T) : Set _)
    by rw [he]; exact mem_univ _)

/-- Any extension containing the inverse of the first shift is strongly
dense if recovery holds in each finite amplification. -/
theorem dense_with_inverse (he : FourierGenerator S e) (R : Rotations S)
    (hr : ∀ m, RecoveryAt S T R m) (hs : op S ∈ A) (ht : op T ∈ A)
    (hb : op S.symm ∈ A) : sotClosure (A : Set (E →L[ℂ] E)) = univ := by
  apply Set.eq_univ_of_forall
  intro B
  apply mem_sot_of_finite
  intro m x
  suffices NoExceptional (A : Set (E →L[ℂ] E)) m from this.approx x B
  intro M hc hM
  have hu (j : ℕ) := reduces_of_recovery S T (R.U j) M hc (hM _ hs) (hM _ hb) (hM _ ht)
    (hr m M hc (hM _ hs) (hM _ hb) (hM _ ht) j) (R.period j)
  let family : Option ℕ → E ≃ₗᵢ[ℂ] E := fun i => i.elim S R.U
  apply preserves_of_scalar_commutant family _ M hc
  · intro i
    cases i with
    | none => exact hM _ hs
    | some j => exact (hu j).1
  · intro i
    cases i with
    | none => exact hM _ hb
    | some j => exact (hu j).2
  · intro C hC
    exact commutant_scalar he R.U R.a R.unit R.separate R.covariance C (hC none)
      (fun j => hC (some j))

end Shifts
