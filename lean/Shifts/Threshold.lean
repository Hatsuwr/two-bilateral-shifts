import Shifts.Geometry
import Shifts.Obstruction
import Shifts.Weak
import Shifts.Reduction
import Shifts.Recovery
import Shifts.Cyclic

/-! The operator-theoretic reduction to recovery and the wandering obstruction.
This file does not postulate the existence of the required pair. -/

noncomputable section
namespace Shifts
open Set
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

abbrev op (S : E ≃ₗᵢ[ℂ] E) : E →L[ℂ] E :=
  S.toContinuousLinearEquiv.toContinuousLinearMap

abbrev pairAlg (S T : E ≃ₗᵢ[ℂ] E) := generated (op S) (op T)

variable [CompleteSpace E] {n : ℕ}

/-- The four conclusions for the *same* pair, in the actual weak operator closure.
Here S.symm is the inverse and hence the adjoint of the unitary S. -/
def ExactOrder (S T : E ≃ₗᵢ[ℂ] E) (n : ℕ) : Prop :=
  let A := (pairAlg S T : Set (E →L[ℂ] E))
  TransitiveAt A n ∧
  ¬ TransitiveAt (wotClosure A) (n+1) ∧
  (∃ x : Fin (n+1) → E, LinearIndependent ℂ x ∧ (∑ i, ‖x i‖^2) = 1 ∧
    IsLeast ((fun B : E →L[ℂ] E => ∑ i, ‖B (x i) - S.symm (x i)‖^2) ''
      wotClosure A) 1) ∧
  Metric.infDist (op S.symm) (wotClosure A) = 1

omit [CompleteSpace E] in
theorem exact_of_witness (S T : E ≃ₗᵢ[ℂ] E)
    (h : NoExceptional (pairAlg S T : Set (E →L[ℂ] E)) n)
    (x : Fin (n+1) → E) (hx : ∑ i, ‖x i‖^2 = 1)
    (ha : ∀ C ∈ pairAlg S T, ∑ i, ⟪C (x i), S.symm (x i)⟫_ℂ = 0) :
    ExactOrder S T n := by
  let A := (pairAlg S T : Set (E →L[ℂ] E))
  have hz : (0 : E →L[ℂ] E) ∈ wotClosure A :=
    subset_wotClosure (pairAlg S T).zero_mem
  have htarget : (fun i => S.symm (x i)) ∉ closure (orbit (wotClosure A) x) := by
    apply target_notMem_closure_orbit
    · simpa only [S.symm.norm_map] using hx
    · exact fun B hb => weak_sum_zero (A := A) ha (wotClosure_weak hb)
  have hli : LinearIndependent ℂ x := by
    apply independent_of_excluded h (op S.symm)
    exact fun hmem => htarget (closure_mono (image_mono subset_wotClosure) hmem)
  refine ⟨h.transitive, fun h' => htarget (h' x hli _), ⟨x, hli, hx, ?_⟩, ?_⟩
  · constructor
    · exact ⟨0, hz, by simpa using hx⟩
    · rintro _ ⟨B, hb, rfl⟩
      change 1 ≤ ∑ i, ‖B (x i) - S.symm (x i)‖^2
      rw [shift_error_identity S hx (A := A) ha (wotClosure_weak hb)]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · apply le_antisymm
    · refine (Metric.infDist_le_dist_of_mem hz).trans ?_
      rw [dist_zero_right]
      exact (op S.symm).opNorm_le_bound zero_le_one fun z => by
        change ‖S.symm z‖ ≤ 1 * ‖z‖
        rw [S.symm.norm_map, one_mul]
    · apply (Metric.le_infDist ⟨0, hz⟩).2
      intro B hb
      rw [dist_comm, dist_eq_norm]
      exact shift_norm_lower S hx (A := A) ha (wotClosure_weak hb)

/-- The first failed amplification comes from a subspace invariant in the
forward direction, but not under the inverse of the first generator. -/
def HasDefect (S T : E ≃ₗᵢ[ℂ] E) (r : ℕ) : Prop :=
  ∃ D : Submodule ℂ (Fin r → E), IsClosed (D : Set (Fin r → E)) ∧
    Preserves D (op S) ∧ Preserves D (op T) ∧ ¬ Preserves D (op S.symm)

theorem exact_of_defect (S T : E ≃ₗᵢ[ℂ] E)
    (h : NoExceptional (pairAlg S T : Set (E →L[ℂ] E)) n)
    (hd : HasDefect S T (n+1)) : ExactOrder S T n := by
  obtain ⟨D, hc, hs, ht, hn⟩ := hd
  obtain ⟨x, hx, ha⟩ := geometric_witness S T D hc hs ht hn
  exact exact_of_witness S T h x hx ha

/-- Information about weighted rotations needed to control the reducing part.
The index-separation property holds for rotations of unbounded finite order. -/
structure Rotations (S : E ≃ₗᵢ[ℂ] E) where
  U : ℕ → E ≃ₗᵢ[ℂ] E
  a : ℕ → ℤ → ℂ
  unit : ∀ j k, ‖a j k‖ = 1
  separate : ∀ k : ℤ, k ≠ 0 → ∃ j, a j k ≠ 1
  covariance : ∀ j (k : ℤ) x, U j ((S ^ k) x) = a j k • (S ^ k) (U j x)
  period : ∀ j, ∃ q d : ℕ, ∃ c : ℂ, c ≠ 0 ∧ ∀ x, (U j ^ (q+1)) x = c • (S ^ d) x

/-- Recovery is needed on the reducing subspaces only. -/
def RecoveryAt (S T : E ≃ₗᵢ[ℂ] E) (R : Rotations S) (n : ℕ) : Prop :=
  ∀ M : Submodule ℂ (Fin n → E), IsClosed (M : Set (Fin n → E)) →
    Preserves M (op S) → Preserves M (op S.symm) → Preserves M (op T) →
    ∀ j, RecoveredOn S T (R.U j) M

/-- The first n coordinates need no measurable projection-field argument.
Covariance of the rotations on a simple bilateral shift suffices. -/
theorem noExceptional_of_rotations (S T : E ≃ₗᵢ[ℂ] E) {e : E} (he : FourierGenerator S e)
    (R : Rotations S) (hr : RecoveryAt S T R n) (hn : ¬ HasDefect S T n) :
    NoExceptional (pairAlg S T : Set (E →L[ℂ] E)) n := by
  intro M hc hM
  have hs : Preserves M (op S) := hM _ (Algebra.subset_adjoin (by simp))
  have ht : Preserves M (op T) := hM _ (Algebra.subset_adjoin (by simp))
  have hb : Preserves M (op S.symm) := by
    by_contra hbad
    exact hn ⟨M, hc, hs, ht, hbad⟩
  have hu (j : ℕ) := reduces_of_recovery S T (R.U j) M hc hs hb ht
    (hr M hc hs hb ht j) (R.period j)
  let family : Option ℕ → E ≃ₗᵢ[ℂ] E := fun i => i.elim S R.U
  apply preserves_of_scalar_commutant family _ M hc
  · intro i
    cases i with
    | none => exact hs
    | some j => exact (hu j).1
  · intro i
    cases i with
    | none => exact hb
    | some j => exact (hu j).2
  · intro B hB
    exact commutant_scalar he R.U R.a R.unit R.separate R.covariance B (hB none)
      (fun j => hB (some j))

theorem threshold (S T : E ≃ₗᵢ[ℂ] E) {e : E} (he : FourierGenerator S e)
    (R : Rotations S) (hr : RecoveryAt S T R n)
    (hn : ¬ HasDefect S T n) (hd : HasDefect S T (n+1)) :
    ExactOrder S T n :=
  exact_of_defect S T (noExceptional_of_rotations S T he R hr hn) hd


omit [CompleteSpace E] in
/-- Transitivity descends by extending an independent tuple. -/
theorem TransitiveAt.lower {A : Set (E →L[ℂ] E)} (h : TransitiveAt A (n+1))
    (hd : ¬ FiniteDimensional ℂ E) : TransitiveAt A n := by
  intro x hx y
  let K := Submodule.span ℂ (range x)
  letI : FiniteDimensional ℂ K := FiniteDimensional.span_of_finite ℂ (finite_range x)
  have hex : ∃ z : E, z ∉ K := by
    by_contra! hh
    exact hd (FiniteDimensional.of_surjective K.subtype (fun z => ⟨⟨z, hh z⟩, rfl⟩))
  obtain ⟨z, hz⟩ := hex
  let u : Fin (n+1) → E := Fin.cons z x
  have hu : LinearIndependent ℂ u := linearIndependent_fin_cons.mpr ⟨hx, hz⟩
  let f := fun v : Fin (n+1) → E => fun i : Fin n => v i.succ
  have hf : Continuous f := continuous_pi fun i => continuous_apply i.succ
  have hm : MapsTo f (orbit A u) (orbit A x) := by
    rintro _ ⟨C, hC, rfl⟩
    exact ⟨C, hC, by funext i; simp [f, u]⟩
  have hh := hm.closure hf (h u hu (Fin.cons (0 : E) y))
  simpa [f] using hh

omit [CompleteSpace E] in
/-- On an infinite-dimensional Hilbert space the orbit criterion is an equivalence. -/
theorem transitive_iff_noExceptional (A : Subalgebra ℂ (E →L[ℂ] E))
    (hd : ¬ FiniteDimensional ℂ E) :
    TransitiveAt (A : Set (E →L[ℂ] E)) n ↔ NoExceptional (A : Set (E →L[ℂ] E)) n := by
  refine ⟨?_, NoExceptional.transitive⟩
  induction n with
  | zero =>
    intro _ M _ _ C x hx
    convert hx using 1
  | succ n ih =>
    intro ht M hc hi C x hx
    have hsub : closure (orbit A x) ⊆ (M : Set _) := by
      apply closure_minimal _ hc
      rintro _ ⟨B, hb, rfl⟩
      exact hi B hb x hx
    exact hsub (Classical.byContradiction fun bad =>
      bad (ht x (independent_of_excluded (ih (ht.lower hd)) C bad) (fun i => C (x i))))

omit [CompleteSpace E] in
theorem transitive_noDefect {S T : E ≃ₗᵢ[ℂ] E} (hd : ¬ FiniteDimensional ℂ E)
    (ht : TransitiveAt (pairAlg S T : Set (E →L[ℂ] E)) n) : ¬ HasDefect S T n := by
  rintro ⟨M, hc, hs, hu, hn⟩
  exact hn ((transitive_iff_noExceptional (pairAlg S T) hd).mp ht M hc
    (preserves_generated hs hu) _)

/-- Characterization of the threshold for any pair admitting the indicated
rotation approximation, including the converse. -/
theorem threshold_iff (S T : E ≃ₗᵢ[ℂ] E) {e : E} (he : FourierGenerator S e)
    (hd : ¬ FiniteDimensional ℂ E) (R : Rotations S)
    (hr : RecoveryAt S T R n) (hr' : RecoveryAt S T R (n+1)) :
    ExactOrder S T n ↔ ¬ HasDefect S T n ∧ HasDefect S T (n+1) := by
  refine ⟨fun h => ⟨transitive_noDefect hd h.1, ?_⟩, fun h =>
    threshold S T he R hr h.1 h.2⟩
  by_contra hbad
  have tr := (noExceptional_of_rotations S T he R hr' hbad).transitive
  apply h.2.1
  intro x hx y
  exact closure_mono (image_mono subset_wotClosure) (tr x hx y)

end Shifts
