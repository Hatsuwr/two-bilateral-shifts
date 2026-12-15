import Shifts.Basic

/-! Finite interpolation and the first possible obstruction, for arbitrary
unital subalgebras of bounded operators on a complex Hilbert space. -/

noncomputable section
namespace Shifts
open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {n : ℕ}

/-- Invariance for the finite diagonal action, on tuples with the product topology. -/
def Preserves (M : Submodule ℂ (Fin n → E)) (C : E →L[ℂ] E) : Prop :=
  ∀ z ∈ M, (fun i => C (z i)) ∈ M

def Invariant (A : Set (E →L[ℂ] E)) (M : Submodule ℂ (Fin n → E)) : Prop :=
  ∀ C ∈ A, Preserves M C

/-- The exact finite invariant-space statement used in the orbit argument.
For the shift example this is the conclusion of the constant-fibre reduction. -/
def NoExceptional (A : Set (E →L[ℂ] E)) (n : ℕ) : Prop :=
  ∀ M : Submodule ℂ (Fin n → E), IsClosed (M : Set (Fin n → E)) →
    Invariant A M → ∀ C : E →L[ℂ] E, Preserves M C

theorem preserves_generated {S T : E →L[ℂ] E} {M : Submodule ℂ (Fin n → E)}
    (hs : Preserves M S) (ht : Preserves M T) :
    Invariant (generated S T : Set (E →L[ℂ] E)) M := by
  intro C hc
  change C ∈ Algebra.adjoin ℂ ({S, T} : Set (E →L[ℂ] E)) at hc
  induction hc using Algebra.adjoin_induction with
  | mem C h =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl
    · exact hs
    · exact ht
  | algebraMap c =>
    intro z hz
    rw [Algebra.algebraMap_eq_smul_one]
    exact M.smul_mem c hz
  | add C D _ _ hc hd =>
    intro z hz
    exact M.add_mem (hc z hz) (hd z hz)
  | mul C D _ _ hc hd =>
    intro z hz
    exact hc _ (hd z hz)

/-- Prescribing the values on a finite independent family requires only the
orthogonal projection onto its finite-dimensional span. -/
theorem interpolate {x : Fin n → E} (hx : LinearIndependent ℂ x) (y : Fin n → E) :
    ∃ C : E →L[ℂ] E, (fun i => C (x i)) = y := by
  let K := Submodule.span ℂ (range x)
  letI : FiniteDimensional ℂ K := FiniteDimensional.span_of_finite ℂ (finite_range x)
  letI : CompleteSpace K := FiniteDimensional.complete ℂ K
  let b : Basis (Fin n) ℂ K := Basis.span hx
  let f : K →ₗ[ℂ] E := b.constr ℂ y
  refine ⟨(LinearMap.toContinuousLinearMap f).comp K.orthogonalProjection, ?_⟩
  funext i
  change f (K.orthogonalProjection (x i)) = y i
  have h : (b i : E) = x i := Basis.span_apply hx i
  rw [← h, Submodule.orthogonalProjection_mem_subspace_eq_self]
  exact b.constr_basis ℂ y i

def orbitSpace (A : Subalgebra ℂ (E →L[ℂ] E)) (x : Fin n → E) :
    Submodule ℂ (Fin n → E) where
  carrier := orbit A x
  zero_mem' := ⟨0, A.zero_mem, rfl⟩
  add_mem' := by
    rintro _ _ ⟨C, hc, rfl⟩ ⟨D, hd, rfl⟩
    exact ⟨C + D, A.add_mem hc hd, rfl⟩
  smul_mem' := by
    rintro c _ ⟨C, hc, rfl⟩
    exact ⟨c • C, A.smul_mem hc c, rfl⟩

theorem invariant_closed_orbit (A : Subalgebra ℂ (E →L[ℂ] E)) (x : Fin n → E) :
    Invariant (A : Set (E →L[ℂ] E)) (orbitSpace A x).topologicalClosure := by
  intro C hc
  have h : MapsTo (fun z : Fin n → E => fun i => C (z i)) (orbit A x) (orbit A x) := by
    rintro _ ⟨B, hb, rfl⟩
    exact ⟨C * B, A.mul_mem hc hb, rfl⟩
  exact h.closure (continuous_pi fun i => C.continuous.comp (continuous_apply i))

variable {A : Subalgebra ℂ (E →L[ℂ] E)}

theorem NoExceptional.approx (h : NoExceptional (A : Set (E →L[ℂ] E)) n)
    (x : Fin n → E) (C : E →L[ℂ] E) :
    (fun i => C (x i)) ∈ closure (orbit A x) := by
  apply h _ (orbitSpace A x).isClosed_topologicalClosure (invariant_closed_orbit A x) C x
  exact subset_closure (s := orbit A x) ⟨1, A.one_mem, rfl⟩

theorem NoExceptional.transitive (h : NoExceptional (A : Set (E →L[ℂ] E)) n) :
    TransitiveAt (A : Set (E →L[ℂ] E)) n := by
  intro x hx y
  obtain ⟨C, rfl⟩ := interpolate hx y
  exact h.approx x C

/-- No extension of an independent tuple to an infinite basis is used.
A relation would let us delete one coordinate and reinsert it continuously. -/
theorem independent_of_excluded (h : NoExceptional (A : Set (E →L[ℂ] E)) n)
    {x : Fin (n + 1) → E} (B : E →L[ℂ] E)
    (hbad : (fun j => B (x j)) ∉ closure (orbit A x)) :
    LinearIndependent ℂ x := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  by_contra hne
  let z : Fin n → E := fun j => x (i.succAbove j)
  let F : (Fin n → E) → (Fin (n+1) → E) := fun w =>
    Fin.insertNth (α := fun _ => E) i
      ((c i)⁻¹ • (-∑ j, c (i.succAbove j) • w j)) w
  have hF : Continuous F := by
    apply continuous_pi
    rw [Fin.forall_iff_succAbove i]
    constructor
    · simp only [F, Fin.insertNth_apply_same]
      exact continuous_const.smul (continuous_finset_sum _ fun j _ =>
        continuous_const.smul (continuous_apply j)).neg
    · intro j
      simp only [F, Fin.insertNth_apply_succAbove]
      exact continuous_apply j
  have hrec (C : E →L[ℂ] E) : F (fun j => C (z j)) = fun j => C (x j) := by
    funext l
    revert l
    rw [Fin.forall_iff_succAbove i]
    constructor
    · have rel : c i • C (x i) + ∑ j, c (i.succAbove j) • C (z j) = 0 := by
        have t := congrArg C hc
        rw [Fin.sum_univ_succAbove _ i, map_add, map_sum, map_zero] at t
        simpa only [map_smul, z] using t
      simp only [F, Fin.insertNth_apply_same]
      rw [← eq_neg_of_add_eq_zero_left rel, inv_smul_smul₀ hne]
    · intro j
      simp only [F, Fin.insertNth_apply_succAbove, z]
  have hm : MapsTo F (orbit A z) (orbit A x) := by
    rintro _ ⟨C, hC, rfl⟩
    exact ⟨C, hC, (hrec C).symm⟩
  apply hbad
  rw [← hrec B]
  exact hm.closure hF (h.approx z B)

end Shifts
