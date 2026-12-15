import Shifts.A2InstalledDiagonal
import Mathlib.Algebra.Algebra.NonUnitalSubalgebra

noncomputable section
namespace Shifts.A2CrossGlue
open scoped InnerProductSpace
open Shifts.A2ActualDiagonal Shifts.A2InvariantFamily Shifts.A2InstalledDiagonal

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- A pure cross corner in the same binary L² chart as the diagonal. -/
def crossLin (X : E →L[ℂ] F) : L2Pair E F →ₗ[ℂ] L2Pair E F where
  toFun z := (WithLp.equiv 2 (E × F)).symm (0, X z.fst)
  map_add' x y := by
    apply (WithLp.equiv 2 (E × F)).injective
    exact Prod.ext (by simp) (X.map_add x.fst y.fst)
  map_smul' c x := by
    apply (WithLp.equiv 2 (E × F)).injective
    exact Prod.ext (by simp) (X.map_smul c x.fst)

theorem crossLin_bound (X : E →L[ℂ] F) (z : L2Pair E F) :
    ‖crossLin X z‖ ≤ ‖X‖ * ‖z‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
  change ‖(0 : E)‖ ^ 2 + ‖X z.fst‖ ^ 2 ≤ ‖X‖ ^ 2 * (‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2)
  rw [norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add, mul_add, ← mul_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) (X.le_opNorm _) 2).trans
    (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _)))

def pureCross (X : E →L[ℂ] F) : L2Pair E F →L[ℂ] L2Pair E F :=
  (crossLin X).mkContinuous ‖X‖ (crossLin_bound X)

theorem pureCross_norm_le (X : E →L[ℂ] F) : ‖pureCross X‖ ≤ ‖X‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (crossLin_bound X)

def lowerPair (A : E →L[ℂ] E) (X : E →L[ℂ] F) (B : F →L[ℂ] F) :
    L2Pair E F →L[ℂ] L2Pair E F := diagPair A B + pureCross X

@[simp] theorem lowerPair_fst (A : E →L[ℂ] E) (X : E →L[ℂ] F) (B : F →L[ℂ] F)
    (z : L2Pair E F) : (lowerPair A X B z).fst = A z.fst := by
  change A z.fst + 0 = _
  simp

@[simp] theorem lowerPair_snd (A : E →L[ℂ] E) (X : E →L[ℂ] F) (B : F →L[ℂ] F)
    (z : L2Pair E F) : (lowerPair A X B z).snd = B z.snd + X z.fst := rfl

theorem lowerPair_mul (A A' : E →L[ℂ] E) (X X' : E →L[ℂ] F) (B B' : F →L[ℂ] F) :
    lowerPair A X B * lowerPair A' X' B' =
      lowerPair (A*A') (X.comp A' + B.comp X') (B*B') := by
  apply ContinuousLinearMap.ext
  intro z
  apply (WithLp.equiv 2 (E × F)).injective
  apply Prod.ext
  · change (lowerPair A X B (lowerPair A' X' B' z)).fst = _
    simp
  · change (lowerPair A X B (lowerPair A' X' B' z)).snd = _
    simp [map_add, add_assoc, add_comm, add_left_comm]

theorem lowerPair_add (A A' : E →L[ℂ] E) (X X' : E →L[ℂ] F) (B B' : F →L[ℂ] F) :
    lowerPair A X B + lowerPair A' X' B' =
      lowerPair (A+A') (X+X') (B+B') := by
  apply ContinuousLinearMap.ext
  intro z
  apply (WithLp.equiv 2 (E × F)).injective
  apply Prod.ext
  · change (lowerPair A X B z).fst + (lowerPair A' X' B' z).fst = _
    simp
  · change (lowerPair A X B z).snd + (lowerPair A' X' B' z).snd = _
    simp [add_assoc, add_left_comm, add_comm]

theorem lowerPair_smul (c : ℂ) (A : E →L[ℂ] E) (X : E →L[ℂ] F) (B : F →L[ℂ] F) :
    c • lowerPair A X B = lowerPair (c • A) (c • X) (c • B) := by
  apply ContinuousLinearMap.ext
  intro z
  apply (WithLp.equiv 2 (E × F)).injective
  apply Prod.ext
  · change c • (lowerPair A X B z).fst = _
    simp
  · change c • (lowerPair A X B z).snd = _
    simp [smul_add]

theorem lowerPair_zero : lowerPair (0 : E →L[ℂ] E) (0 : E →L[ℂ] F) (0 : F →L[ℂ] F) = 0 := by
  apply ContinuousLinearMap.ext
  intro z
  apply (WithLp.equiv 2 (E × F)).injective
  apply Prod.ext <;> simp

/-- Lower triangular gluing with a cross module stable under the two
diagonal actions. This is the nonunital algebra before weak closure. -/
def lowerAlgebra (L : NonUnitalSubalgebra ℂ (E →L[ℂ] E))
    (R : NonUnitalSubalgebra ℂ (F →L[ℂ] F)) (X : Submodule ℂ (E →L[ℂ] F))
    (hright : ∀ C ∈ X, ∀ A ∈ L, C.comp A ∈ X)
    (hleft : ∀ B ∈ R, ∀ C ∈ X, B.comp C ∈ X) :
    NonUnitalSubalgebra ℂ (L2Pair E F →L[ℂ] L2Pair E F) where
  carrier := {T | ∃ A ∈ L, ∃ C ∈ X, ∃ B ∈ R, lowerPair A C B = T}
  zero_mem' := ⟨0,L.zero_mem,0,X.zero_mem,0,R.zero_mem,lowerPair_zero⟩
  add_mem' := by
    rintro _ _ ⟨A,hA,C,hC,B,hB,rfl⟩ ⟨A',hA',C',hC',B',hB',rfl⟩
    exact ⟨A+A',L.add_mem hA hA',C+C',X.add_mem hC hC',B+B',R.add_mem hB hB',
      (lowerPair_add A A' C C' B B').symm⟩
  smul_mem' := by
    rintro c _ ⟨A,hA,C,hC,B,hB,rfl⟩
    exact ⟨c•A,L.smul_mem c hA,c•C,X.smul_mem c hC,c•B,R.smul_mem c hB,
      (lowerPair_smul c A C B).symm⟩
  mul_mem' := by
    rintro _ _ ⟨A,hA,C,hC,B,hB,rfl⟩ ⟨A',hA',C',hC',B',hB',rfl⟩
    exact ⟨A*A',L.mul_mem hA hA',C.comp A' + B.comp C',
      X.add_mem (hright C hC A' hA') (hleft B hB C' hC'),B*B',R.mul_mem hB hB',
      (lowerPair_mul A A' C C' B B').symm⟩


variable {r : ℕ}

/-- The actual cross module in graph equation (5). -/
def crossAdmissible (P : Submodule ℂ (Tuples r E)) (Q : Submodule ℂ (Tuples r F)) :
    Submodule ℂ (E →L[ℂ] F) where
  carrier := {X | ∀ z ∈ P, tupleMap X.toLinearMap z ∈ Qᗮ}
  zero_mem' := by
    intro z hz
    have h : tupleMap (0 : E →L[ℂ] F).toLinearMap z = 0 := by
      apply (WithLp.equiv 2 (Fin r → F)).injective
      funext i
      rfl
    rw [h]
    exact Qᗮ.zero_mem
  add_mem' := by
    intro X Y hX hY z hz
    have h : tupleMap (X+Y).toLinearMap z =
        tupleMap X.toLinearMap z + tupleMap Y.toLinearMap z := rfl
    rw [h]
    exact Qᗮ.add_mem (hX z hz) (hY z hz)
  smul_mem' := by
    intro a X hX z hz
    have h : tupleMap (a • X).toLinearMap z = a • tupleMap X.toLinearMap z := rfl
    rw [h]
    exact Qᗮ.smul_mem a (hX z hz)

theorem crossAdmissible_comp_left (P : Submodule ℂ (Tuples r E))
    (Q : Submodule ℂ (Tuples r F)) (X : E →L[ℂ] F) (A : E →L[ℂ] E)
    (hX : X ∈ crossAdmissible P Q) (hA : ∀ z ∈ P, tupleAction r A z ∈ P) :
    X.comp A ∈ crossAdmissible P Q := by
  intro z hz
  change tupleMap X.toLinearMap (tupleAction r A z) ∈ Qᗮ
  exact hX _ (hA z hz)

theorem crossAdmissible_comp_right (P : Submodule ℂ (Tuples r E))
    (Q : Submodule ℂ (Tuples r F)) (X : E →L[ℂ] F) (B : F →L[ℂ] F)
    (hX : X ∈ crossAdmissible P Q) (hB : ∀ z ∈ Qᗮ, tupleAction r B z ∈ Qᗮ) :
    B.comp X ∈ crossAdmissible P Q := by
  intro z hz
  change tupleAction r B (tupleMap X.toLinearMap z) ∈ Qᗮ
  exact hB _ (hX z hz)

/-- The actual successor subspace after the orthogonal regrouping. -/
def lowerGraphSpace (P : Submodule ℂ (Tuples r E)) (Q : Submodule ℂ (Tuples r F)) :
    Submodule ℂ (Tuples r (L2Pair E F)) :=
  P.map (tupleMap (primary E F)) ⊔ Qᗮ.map (tupleMap (auxiliary E F))

/-- Both diagonal invariances and the actual cross condition combine on
the same graph subspace used by the installed diagonal construction. -/
theorem lowerPair_preserves_graph (P : Submodule ℂ (Tuples r E)) (Q : Submodule ℂ (Tuples r F))
    (A : E →L[ℂ] E) (B : F →L[ℂ] F) (X : E →L[ℂ] F)
    (hA : ∀ z ∈ P, tupleAction r A z ∈ P)
    (hB : ∀ z ∈ Qᗮ, tupleAction r B z ∈ Qᗮ)
    (hX : X ∈ crossAdmissible P Q) :
    ∀ z ∈ lowerGraphSpace P Q, tupleAction r (lowerPair A X B) z ∈ lowerGraphSpace P Q := by
  intro z hz
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨x,hx,rfl⟩ := hu
  obtain ⟨y,hy,rfl⟩ := hv
  have h :
      tupleAction r (lowerPair A X B)
        (tupleMap (primary E F) x + tupleMap (auxiliary E F) y) =
      tupleMap (primary E F) (tupleAction r A x) +
        tupleMap (auxiliary E F) (tupleAction r B y + tupleMap X.toLinearMap x) := by
    apply (WithLp.equiv 2 (Fin r → L2Pair E F)).injective
    funext i
    apply (WithLp.equiv 2 (E × F)).injective
    apply Prod.ext
    · change (lowerPair A X B ((WithLp.equiv 2 (E × F)).symm (x i + 0, 0 + y i))).fst =
        A (x i) + 0
      simp
    · change (lowerPair A X B ((WithLp.equiv 2 (E × F)).symm (x i + 0, 0 + y i))).snd =
        0 + (B (y i) + X (x i))
      simp
  rw [h]
  exact Submodule.mem_sup.mpr ⟨_, ⟨_,hA _ hx,rfl⟩, _, ⟨_,Qᗮ.add_mem (hB _ hy) (hX _ hx),rfl⟩, rfl⟩

/-- Restrict the abstract lower-pair algebra to the graph-compatible
version without introducing a second ambient chart. -/
def graphLowerAlgebra
    (L : NonUnitalSubalgebra ℂ (E →L[ℂ] E)) (R : NonUnitalSubalgebra ℂ (F →L[ℂ] F))
    (P : Submodule ℂ (Tuples r E)) (Q : Submodule ℂ (Tuples r F))
    (hL : ∀ A ∈ L, ∀ z ∈ P, tupleAction r A z ∈ P)
    (hR : ∀ B ∈ R, ∀ z ∈ Qᗮ, tupleAction r B z ∈ Qᗮ) :
    NonUnitalSubalgebra ℂ (L2Pair E F →L[ℂ] L2Pair E F) :=
  lowerAlgebra L R (crossAdmissible P Q)
    (fun C hC A hA => crossAdmissible_comp_left P Q C A hC (hL A hA))
    (fun B hB C hC => crossAdmissible_comp_right P Q C B hC (hR B hB))

theorem graphLowerAlgebra_preserves
    (L : NonUnitalSubalgebra ℂ (E →L[ℂ] E)) (R : NonUnitalSubalgebra ℂ (F →L[ℂ] F))
    (P : Submodule ℂ (Tuples r E)) (Q : Submodule ℂ (Tuples r F))
    (hL : ∀ A ∈ L, ∀ z ∈ P, tupleAction r A z ∈ P)
    (hR : ∀ B ∈ R, ∀ z ∈ Qᗮ, tupleAction r B z ∈ Qᗮ)
    {T : L2Pair E F →L[ℂ] L2Pair E F} (hT : T ∈ graphLowerAlgebra L R P Q hL hR) :
    ∀ z ∈ lowerGraphSpace P Q, tupleAction r T z ∈ lowerGraphSpace P Q := by
  obtain ⟨A,hA,X,hX,B,hB,rfl⟩ := hT
  exact lowerPair_preserves_graph P Q A B X (hL A hA) (hR B hB) hX


abbrev Datum (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] :=
  (E →L[ℂ] E) × (E →L[ℂ] F) × (F →L[ℂ] F)

def fromDatum (t : Datum E F) := lowerPair t.1 t.2.1 t.2.2

private theorem word_fst (w : List (Datum E F)) (z : L2Pair E F) :
    ((w.map fromDatum).prod z).fst = (w.map Prod.fst).prod z.fst := by
  induction w generalizing z with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons, List.prod_cons, ContinuousLinearMap.mul_apply,
      fromDatum, lowerPair_fst]
    rw [ih]

private theorem word_on_right (w : List (Datum E F)) (y : F) :
    (w.map fromDatum).prod ((WithLp.equiv 2 _).symm (0,y)) =
      (WithLp.equiv 2 _).symm (0,(w.map (fun a => a.2.2)).prod y) := by
  induction w generalizing y with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons, List.prod_cons, ContinuousLinearMap.mul_apply]
    rw [ih]
    apply (WithLp.equiv 2 (E × F)).injective
    apply Prod.ext
    · change (fromDatum a ((WithLp.equiv 2 _).symm (0, _))).fst = 0
      simp [fromDatum]
    · change (fromDatum a ((WithLp.equiv 2 _).symm (0, _))).snd = _
      simp [fromDatum]

/-- The concrete algebra inherits the sharp sum of the two diagonal word
budgets. The rightmost N factors kill the first coordinate, then the leftmost
M kill the remaining coordinate. No norm estimate on the cross is needed. -/
theorem lowerAlgebra_jointNilpotent
    (L : NonUnitalSubalgebra ℂ (E →L[ℂ] E))
    (R : NonUnitalSubalgebra ℂ (F →L[ℂ] F)) (X : Submodule ℂ (E →L[ℂ] F))
    (hright : ∀ C ∈ X, ∀ A ∈ L, C.comp A ∈ X)
    (hleft : ∀ B ∈ R, ∀ C ∈ X, B.comp C ∈ X)
    {N M : ℕ} (hN : JointNilpotent (L : Set (E →L[ℂ] E)) N)
    (hM : JointNilpotent (R : Set (F →L[ℂ] F)) M) :
    JointNilpotent (lowerAlgebra L R X hright hleft : Set (L2Pair E F →L[ℂ] L2Pair E F)) (M+N) := by
  let S := lowerAlgebra L R X hright hleft
  have hrep (w : List (L2Pair E F →L[ℂ] L2Pair E F)) (hw : ∀ a ∈ w, a ∈ S) :
      ∃ v : List (Datum E F), v.map fromDatum = w ∧ ∀ a ∈ v, a.1 ∈ L ∧ a.2.2 ∈ R := by
    induction w with
    | nil => exact ⟨[],rfl,by simp⟩
    | cons a w ih =>
      obtain ⟨A,hA,C,_,B,hB,heq⟩ := hw a List.mem_cons_self
      obtain ⟨v,hv,h⟩ := ih (fun z hz => hw z (List.mem_cons_of_mem _ hz))
      refine ⟨(A,C,B)::v, by simp [hv,fromDatum,heq], ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨hA,hB⟩
      · exact h z hz
  intro w hwlen hw
  obtain ⟨v,hv,hvLR⟩ := hrep w hw
  have hlen : v.length = M+N := by simpa [← hv] using hwlen
  let l := v.take M
  let r := v.drop M
  have hl : l.length = M := by simp [l,hlen]
  have hr : r.length = N := by simp [r,hlen]
  have hleft0 : (r.map Prod.fst).prod = 0 :=
    hN _ (by simpa using hr) (by
      intro a ha
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
      exact (hvLR z (List.mem_of_mem_drop hz)).1)
  have hright0 : (l.map (fun a => a.2.2)).prod = 0 :=
    hM _ (by simpa using hl) (by
      intro a ha
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
      exact (hvLR z (List.mem_of_mem_take hz)).2)
  have hsplit : l ++ r = v := List.take_append_drop M v
  apply ContinuousLinearMap.ext
  intro x
  rw [← hv, ← hsplit, List.map_append, List.prod_append, ContinuousLinearMap.mul_apply]
  have hfx : ((r.map fromDatum).prod x).fst = 0 := by
    rw [word_fst, hleft0]
    rfl
  have hre : (r.map fromDatum).prod x =
      (WithLp.equiv 2 (E × F)).symm (0,((r.map fromDatum).prod x).snd) := by
    apply (WithLp.equiv 2 _).injective
    exact Prod.ext hfx rfl
  rw [hre, word_on_right, hright0]
  rfl

end Shifts.A2CrossGlue

#print axioms Shifts.A2CrossGlue.pureCross_norm_le
#print axioms Shifts.A2CrossGlue.lowerPair_mul
#print axioms Shifts.A2CrossGlue.lowerAlgebra

#print axioms Shifts.A2CrossGlue.crossAdmissible
#print axioms Shifts.A2CrossGlue.graphLowerAlgebra
#print axioms Shifts.A2CrossGlue.graphLowerAlgebra_preserves

#print axioms Shifts.A2CrossGlue.lowerAlgebra_jointNilpotent
