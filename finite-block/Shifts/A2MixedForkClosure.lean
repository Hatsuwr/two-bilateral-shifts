import Shifts.A2ActualDiagonal

noncomputable section
set_option maxHeartbeats 1600000
namespace Shifts.A2MixedForkClosure
open A2ActualDiagonal
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def pureCrossLin (X : E →L[ℂ] F) : L2Pair E F →ₗ[ℂ] L2Pair E F where
  toFun x := (WithLp.equiv 2 (E × F)).symm (0, X x.fst)
  map_add' x y := by
    apply (WithLp.equiv 2 (E × F)).injective
    exact Prod.ext (by simp) (X.map_add _ _)
  map_smul' z x := by
    apply (WithLp.equiv 2 (E × F)).injective
    exact Prod.ext (by simp) (X.map_smul _ _)

def pureCross (X : E →L[ℂ] F) : L2Pair E F →L[ℂ] L2Pair E F :=
  (pureCrossLin X).mkContinuous ‖X‖ fun x => by
    change ‖(WithLp.equiv 2 (E × F)).symm (0, X x.fst)‖ ≤ ‖X‖ * ‖x‖
    rw [WithLp.norm_equiv_symm_snd]
    exact (X.le_opNorm _).trans (mul_le_mul_of_nonneg_left (WithLp.norm_fst_le E x) (norm_nonneg _))

def mixed (A : E →L[ℂ] E) (X : E →L[ℂ] F) (B : F →L[ℂ] F) :
    L2Pair E F →L[ℂ] L2Pair E F :=
  diagPair A B + pureCross X

@[simp] theorem mixed_fst (A : E →L[ℂ] E) (X : E →L[ℂ] F) (B : F →L[ℂ] F) (x : L2Pair E F) :
    (mixed A X B x).fst = A x.fst := by
  change A x.fst + 0 = A x.fst
  exact add_zero _

@[simp] theorem mixed_snd (A : E →L[ℂ] E) (X : E →L[ℂ] F) (B : F →L[ℂ] F) (x : L2Pair E F) :
    (mixed A X B x).snd = X x.fst + B x.snd := by
  change B x.snd + X x.fst = X x.fst + B x.snd
  exact add_comm _ _

theorem mixed_mul (A A' : E →L[ℂ] E) (X X' : E →L[ℂ] F) (B B' : F →L[ℂ] F) :
    mixed A X B * mixed A' X' B' =
      mixed (A * A') (X.comp A' + B.comp X') (B * B') := by
  apply ContinuousLinearMap.ext
  intro x
  apply (WithLp.equiv 2 (E × F)).injective
  apply Prod.ext
  · simp [ContinuousLinearMap.mul_apply]
  · simp [ContinuousLinearMap.mul_apply, map_add, add_assoc]

theorem word_nilpotent
    (S : Set (L2Pair E F →L[ℂ] L2Pair E F))
    (L : (L2Pair E F →L[ℂ] L2Pair E F) → E →L[ℂ] E)
    (R : (L2Pair E F →L[ℂ] L2Pair E F) → F →L[ℂ] F)
    (N M : ℕ)
    (hL : ∀ A ∈ S, ∀ x : L2Pair E F, (A x).fst = L A x.fst)
    (hR : ∀ A ∈ S, ∀ y : F, A ((WithLp.equiv 2 (E × F)).symm (0,y)) =
      (WithLp.equiv 2 (E × F)).symm (0,R A y))
    (hN : ∀ w : List (L2Pair E F →L[ℂ] L2Pair E F), w.length = N →
      (∀ A ∈ w, A ∈ S) → (w.map L).prod = 0)
    (hM : ∀ w : List (L2Pair E F →L[ℂ] L2Pair E F), w.length = M →
      (∀ A ∈ w, A ∈ S) → (w.map R).prod = 0) :
    ∀ w : List (L2Pair E F →L[ℂ] L2Pair E F), w.length = M + N →
      (∀ A ∈ w, A ∈ S) → w.prod = 0 := by
  let j : F → L2Pair E F := fun y => (WithLp.equiv 2 (E × F)).symm (0,y)
  have hWL (w : List (L2Pair E F →L[ℂ] L2Pair E F)) (hw : ∀ A ∈ w, A ∈ S)
      (x : L2Pair E F) : (w.prod x).fst = (w.map L).prod x.fst := by
    induction w generalizing x with
    | nil => rfl
    | cons A w ih =>
      simp only [List.prod_cons, List.map_cons, ContinuousLinearMap.mul_apply]
      rw [hL A (hw A (by simp)), ih (fun B h => hw B (by simp [h]))]
  have hWR (w : List (L2Pair E F →L[ℂ] L2Pair E F)) (hw : ∀ A ∈ w, A ∈ S)
      (y : F) : w.prod (j y) = j ((w.map R).prod y) := by
    induction w generalizing y with
    | nil => rfl
    | cons A w ih =>
      simp only [List.prod_cons, List.map_cons, ContinuousLinearMap.mul_apply]
      rw [ih (fun B h => hw B (by simp [h]))]
      exact hR A (hw A (by simp)) _
  intro w hlen hw
  let l := w.take M
  let t := w.drop M
  have hl : l.length = M := by simp [l, hlen]
  have ht : t.length = N := by simp [t, hlen]
  have hleft : ∀ A ∈ l, A ∈ S := fun A ha => hw A (List.mem_of_mem_take ha)
  have hright : ∀ A ∈ t, A ∈ S := fun A ha => hw A (List.mem_of_mem_drop ha)
  have hs : l ++ t = w := List.take_append_drop M w
  apply ContinuousLinearMap.ext
  intro x
  rw [← hs, List.prod_append, ContinuousLinearMap.mul_apply]
  have hx : (t.prod x).fst = 0 := by rw [hWL t hright, hN t ht hright]; rfl
  have heq : t.prod x = j (t.prod x).snd := by
    apply (WithLp.equiv 2 (E × F)).injective
    exact Prod.ext hx rfl
  rw [heq, hWR l hleft, hM l hl hleft]
  rfl

#print axioms mixed_mul
#print axioms word_nilpotent
end Shifts.A2MixedForkClosure
