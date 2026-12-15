import Shifts.A2GraphOrthogonal
import Mathlib.Tactic

noncomputable section
namespace Shifts.A2InvariantFamily
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

abbrev TSpace (r : ℕ) := EuclideanSpace ℂ (Fin r)
abbrev Tuples (r : ℕ) (E : Type*) [NormedAddCommGroup E] := PiLp 2 (fun _ : Fin r => E)

def tupleActionLin (r : ℕ) (A : E →L[ℂ] E) :
    Tuples r E →ₗ[ℂ] Tuples r E where
  toFun x := (WithLp.equiv 2 (Fin r → E)).symm (fun i => A (x i))
  map_add' x y := by
    apply (WithLp.equiv 2 (Fin r → E)).injective
    funext i
    exact A.map_add (x i) (y i)
  map_smul' c x := by
    apply (WithLp.equiv 2 (Fin r → E)).injective
    funext i
    exact A.map_smul c (x i)

theorem tupleAction_bound (r : ℕ) (A : E →L[ℂ] E) (x : Tuples r E) :
    ‖tupleActionLin r A x‖ ≤ ‖A‖ * ‖x‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  change ‖A (x i)‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖x i‖ ^ 2
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2

/-- Norm-controlled finite diagonal action, including the empty amplification. -/
def tupleAction (r : ℕ) (A : E →L[ℂ] E) : Tuples r E →L[ℂ] Tuples r E :=
  (tupleActionLin r A).mkContinuous ‖A‖ (tupleAction_bound r A)

@[simp] theorem tupleAction_apply (r : ℕ) (A : E →L[ℂ] E) (x : Tuples r E) (i : Fin r) :
    tupleAction r A x i = A (x i) := rfl

theorem tupleAction_norm_le (r : ℕ) (A : E →L[ℂ] E) : ‖tupleAction r A‖ ≤ ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (tupleAction_bound r A)

def tupleActionHom (r : ℕ) : (E →L[ℂ] E) →+* (Tuples r E →L[ℂ] Tuples r E) where
  toFun := tupleAction r
  map_one' := by ext x i; rfl
  map_mul' _ _ := by ext x i; rfl
  map_zero' := by ext x i; rfl
  map_add' _ _ := by ext x i; rfl

/-- Restriction to an invariant subspace does not increase the norm. -/
def restrictOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : Submodule ℂ H) (A : H →L[ℂ] H) (hA : ∀ x ∈ D, A x ∈ D) :
    D →L[ℂ] D :=
  (A.toLinearMap.restrict hA).mkContinuous ‖A‖ (fun x => A.le_opNorm (x : H))

@[simp] theorem restrictOp_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : Submodule ℂ H) (A : H →L[ℂ] H) (hA : ∀ x ∈ D, A x ∈ D) (x : D) :
    (restrictOp D A hA x : H) = A x := rfl

theorem restrictOp_norm_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : Submodule ℂ H) (A : H →L[ℂ] H) (hA : ∀ x ∈ D, A x ∈ D) :
    ‖restrictOp D A hA‖ ≤ ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun x => A.le_opNorm (x : H))

/-- Invariance of the original subspace is the only compatibility needed
to compare a product of compressed operators with the original product. -/
theorem intertwining_list_prod {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (J : K →ₗ[ℂ] H) (w : List ((K →L[ℂ] K) × (H →L[ℂ] H)))
    (h : ∀ z ∈ w, ∀ x, J (z.1 x) = z.2 (J x)) (x : K) :
    J ((w.map Prod.fst).prod x) = (w.map Prod.snd).prod (J x) := by
  induction w generalizing x with
  | nil => rfl
  | cons z w ih =>
    simp only [List.map_cons, List.prod_cons, ContinuousLinearMap.mul_apply]
    rw [h z List.mem_cons_self _, ih (fun p hp => h p (List.mem_cons_of_mem _ hp))]


def JointNilpotent {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (S : Set (H →L[ℂ] H)) (N : ℕ) : Prop :=
  ∀ w : List (H →L[ℂ] H), w.length = N → (∀ A ∈ w, A ∈ S) → w.prod = 0

theorem jointNilpotent_of_intertwining {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (J : K →ₗ[ℂ] H) (hJ : Function.Injective J)
    {S : Set (H →L[ℂ] H)} {T : Set (K →L[ℂ] K)} {N : ℕ}
    (hS : JointNilpotent S N)
    (hlift : ∀ C ∈ T, ∃ A ∈ S, ∀ x, J (C x) = A (J x)) :
    JointNilpotent T N := by
  have lift (w : List (K →L[ℂ] K)) (hw : ∀ C ∈ w, C ∈ T) :
      ∃ v : List ((K →L[ℂ] K) × (H →L[ℂ] H)), v.map Prod.fst = w ∧
        (∀ z ∈ v, z.2 ∈ S) ∧ (∀ z ∈ v, ∀ x, J (z.1 x) = z.2 (J x)) := by
    induction w with
    | nil => exact ⟨[], rfl, by simp, by simp⟩
    | cons C w ih =>
      obtain ⟨A,hA,h⟩ := hlift C (hw C List.mem_cons_self)
      obtain ⟨v,hv,hvS,hvJ⟩ := ih (fun p hp => hw p (List.mem_cons_of_mem _ hp))
      refine ⟨(C,A)::v, by simp [hv], ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hA
        · exact hvS z hz
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact h
        · exact hvJ z hz
  intro w hlen hw
  obtain ⟨v,hv,hvS,hvJ⟩ := lift w hw
  have hN : (v.map Prod.snd).length = N := by
    simpa [← hv] using hlen
  have hz : (v.map Prod.snd).prod = 0 :=
    hS _ hN (fun A hA => by
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hA
      exact hvS z hz)
  ext x
  apply hJ
  rw [← hv, intertwining_list_prod J v hvJ, hz]
  simp

theorem jointNilpotent_tupleAction {S : Set (E →L[ℂ] E)} {N : ℕ}
    (r : ℕ) (hS : JointNilpotent S N) :
    JointNilpotent (tupleActionHom r '' S) N := by
  classical
  have hchoice (C : Tuples r E →L[ℂ] Tuples r E) :
      C ∈ tupleActionHom r '' S → ∃ A ∈ S, tupleActionHom r A = C := fun h => h
  let a (C : Tuples r E →L[ℂ] Tuples r E) : E →L[ℂ] E :=
    if h : C ∈ tupleActionHom r '' S then (hchoice C h).choose else 0
  have ha (C) (hC : C ∈ tupleActionHom r '' S) :
      a C ∈ S ∧ tupleActionHom r (a C) = C := by
    simpa only [a, dif_pos hC] using (hchoice C hC).choose_spec
  intro w hlen hw
  have he : (w.map a).map (tupleActionHom r) = w := by
    rw [List.map_map]
    calc
      _ = w.map id := List.map_congr_left fun C hC => (ha C (hw C hC)).2
      _ = w := List.map_id _
  have hz : (w.map a).prod = 0 := hS _ (by simpa using hlen)
    (fun C hC => by
      obtain ⟨C',hC',rfl⟩ := List.mem_map.mp hC
      exact (ha C' (hw C' hC')).1)
  rw [← he, ← map_list_prod, hz, map_zero]

theorem jointNilpotent_restrict {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : Submodule ℂ H) (S : Set (H →L[ℂ] H))
    (hInv : ∀ A ∈ S, ∀ x ∈ D, A x ∈ D) {N : ℕ}
    (hS : JointNilpotent S N) :
    JointNilpotent (Set.range (fun A : S => restrictOp D A.1 (hInv A.1 A.2))) N := by
  apply jointNilpotent_of_intertwining D.subtype Subtype.val_injective hS
  rintro C ⟨A,rfl⟩
  exact ⟨A.1,A.2,fun x => rfl⟩

variable [CompleteSpace E]

theorem adjoint_reverse_prod (w : List (E →L[ℂ] E)) :
    (w.reverse.map ContinuousLinearMap.adjoint).prod = w.prod.adjoint := by
  induction w with
  | nil =>
    change 1 = (ContinuousLinearMap.id ℂ E).adjoint
    rw [ContinuousLinearMap.adjoint_id]
    rfl
  | cons A w ih =>
    rw [List.reverse_cons, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, ih, List.prod_cons]
    exact (ContinuousLinearMap.adjoint_comp A w.prod).symm

/-- The adjoint family uses reversal, not the unchanged order of the word. -/
theorem jointNilpotent_adjoint {S : Set (E →L[ℂ] E)} {N : ℕ}
    (hS : JointNilpotent S N) : JointNilpotent (ContinuousLinearMap.adjoint '' S) N := by
  intro w hlen hw
  let v := w.reverse.map ContinuousLinearMap.adjoint
  have hv : ∀ A ∈ v, A ∈ S := by
    intro A hA
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hA
    obtain ⟨C,hC,rfl⟩ := hw B (List.mem_reverse.mp hB)
    simpa only [ContinuousLinearMap.adjoint_adjoint] using hC
  have hz := hS v (by simpa [v] using hlen) hv
  have hx := adjoint_reverse_prod w
  change v.prod = w.prod.adjoint at hx
  rw [hx] at hz
  simpa only [ContinuousLinearMap.adjoint_adjoint, map_zero] using
    congrArg (ContinuousLinearMap.adjoint (𝕜 := ℂ)) hz

variable [CompleteSpace (Tuples r E)]

@[simp] theorem tupleAction_adjoint (r : ℕ) [CompleteSpace (Tuples r E)]
    (A : E →L[ℂ] E) : (tupleAction r A).adjoint = tupleAction r A.adjoint := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
  intro x y
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl (fun i _ => A.adjoint_inner_left (y i) (x i))

end Shifts.A2InvariantFamily

#print axioms Shifts.A2InvariantFamily.tupleAction_norm_le
#print axioms Shifts.A2InvariantFamily.tupleActionHom
#print axioms Shifts.A2InvariantFamily.restrictOp_norm_le
#print axioms Shifts.A2InvariantFamily.intertwining_list_prod

#print axioms Shifts.A2InvariantFamily.jointNilpotent_tupleAction
#print axioms Shifts.A2InvariantFamily.jointNilpotent_restrict
#print axioms Shifts.A2InvariantFamily.jointNilpotent_adjoint
#print axioms Shifts.A2InvariantFamily.tupleAction_adjoint
