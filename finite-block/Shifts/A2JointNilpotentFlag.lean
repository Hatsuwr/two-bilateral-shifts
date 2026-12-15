import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Tactic

namespace Shifts.A2JointFlag

variable {R E : Type*} [Semiring R] [AddCommMonoid E] [Module R E]

def wordImages (S : Set (Module.End R E)) (n : ℕ) : Set E :=
  {y | ∃ (w : List (Module.End R E)), w.length = n ∧
    (∀ A ∈ w, A ∈ S) ∧ ∃ x : E, w.prod x = y}

def wordFlag (S : Set (Module.End R E)) (n : ℕ) : Submodule R E :=
  Submodule.span R (wordImages S n)

theorem wordFlag_zero (S : Set (Module.End R E)) :
    wordFlag S 0 = ⊤ := by
  apply le_antisymm le_top
  intro y _
  apply Submodule.subset_span
  exact ⟨[], rfl, by simp, y, rfl⟩

theorem wordFlag_succ_le (S : Set (Module.End R E)) (n : ℕ) :
    wordFlag S (n + 1) ≤ wordFlag S n := by
  apply Submodule.span_le.mpr
  intro y hy
  obtain ⟨w, hw, hS, x, rfl⟩ := hy
  have hn : w ≠ [] := by
    intro h
    simp [h] at hw
  have hd := List.dropLast_concat_getLast hn
  apply Submodule.subset_span
  refine ⟨w.dropLast, ?_, ?_, (w.getLast hn) x, ?_⟩
  · simp only [List.length_dropLast, hw, Nat.add_sub_cancel]
  · intro A hA
    apply hS A
    rw [← hd]
    exact List.mem_append_left _ hA
  · conv_rhs => rw [← hd, List.prod_append, List.prod_singleton, Module.End.mul_apply]

theorem map_wordFlag_le {S : Set (Module.End R E)} {A : Module.End R E}
    (hA : A ∈ S) (n : ℕ) :
    (wordFlag S n).map A ≤ wordFlag S (n + 1) := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  intro y hy
  obtain ⟨w, hw, hS, x, rfl⟩ := hy
  change A (w.prod x) ∈ wordFlag S (n + 1)
  apply Submodule.subset_span
  refine ⟨A :: w, by simp [hw], ?_, x, rfl⟩
  intro B hB
  rcases List.mem_cons.mp hB with rfl | h
  · exact hA
  · exact hS B h

theorem wordFlag_eq_bot_of_jointNilpotent {S : Set (Module.End R E)} {N : ℕ}
    (h : ∀ w : List (Module.End R E), w.length = N →
      (∀ A ∈ w, A ∈ S) → w.prod = 0) :
    wordFlag S N = ⊥ := by
  apply le_antisymm ?_ bot_le
  apply Submodule.span_le.mpr
  intro y hy
  obtain ⟨w, hw, hS, x, rfl⟩ := hy
  rw [h w hw hS]
  exact Submodule.zero_mem _

theorem wordFlag_antitone (S : Set (Module.End R E)) : Antitone (wordFlag S) :=
  antitone_nat_of_succ_le (wordFlag_succ_le S)

section Orthogonal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def wordLayer (S : Set (Module.End ℂ H)) (i : ℕ) : Submodule ℂ H :=
  wordFlag S i ⊓ (wordFlag S (i+1))ᗮ

theorem compress_wordLayer_eq_zero {S : Set (Module.End ℂ H)} {A : Module.End ℂ H}
    (hA : A ∈ S) (i j : ℕ) (hij : i ≤ j)
    [CompleteSpace (wordLayer S i)] [CompleteSpace (wordLayer S j)] (x : H) :
    (wordLayer S i).orthogonalProjection
      (A ((wordLayer S j).orthogonalProjection x : H)) = 0 := by
  apply (Submodule.orthogonalProjection_eq_zero_iff (K := wordLayer S i)).2
  let y := (wordLayer S j).orthogonalProjection x
  have hy : (y : H) ∈ wordFlag S j := y.property.1
  have hAhy : A (y : H) ∈ wordFlag S (j+1) :=
    map_wordFlag_le hA j ⟨y, hy, rfl⟩
  have hz : A (y : H) ∈ wordFlag S (i+1) :=
    wordFlag_antitone S (Nat.add_le_add_right hij 1) hAhy
  apply (Submodule.mem_orthogonal _ _).2
  intro u hu
  exact Submodule.inner_left_of_mem_orthogonal hz hu.2


theorem wordLayer_projection_split (S : Set (Module.End ℂ H)) (i : ℕ)
    [CompleteSpace (wordFlag S i)] [CompleteSpace (wordFlag S (i+1))]
    [CompleteSpace (wordLayer S i)] (x : H) :
    ((wordLayer S i).orthogonalProjection x : H) =
      ((wordFlag S i).orthogonalProjection x : H) -
        ((wordFlag S (i+1)).orthogonalProjection x : H) := by
  let u := (wordFlag S i).orthogonalProjection x
  let v := (wordFlag S (i+1)).orthogonalProjection x
  have huv : wordFlag S (i+1) ≤ wordFlag S i := wordFlag_succ_le S i
  have hxU : x - (u : H) ∈ (wordFlag S i)ᗮ :=
    (wordFlag S i).sub_orthogonalProjection_mem_orthogonal x
  have hxV : x - (v : H) ∈ (wordFlag S (i+1))ᗮ :=
    (wordFlag S (i+1)).sub_orthogonalProjection_mem_orthogonal x
  have hz : (u : H) - (v : H) ∈ wordLayer S i := by
    refine ⟨(wordFlag S i).sub_mem u.property (huv v.property), ?_⟩
    have hh := (wordFlag S (i+1))ᗮ.sub_mem hxV (Submodule.orthogonal_le huv hxU)
    convert hh using 1; abel
  have hp : x - ((u : H) - (v : H)) ∈ (wordLayer S i)ᗮ := by
    have hwU : x - (u : H) ∈ (wordLayer S i)ᗮ :=
      Submodule.orthogonal_le (inf_le_left : wordLayer S i ≤ wordFlag S i) hxU
    have hwV : (v : H) ∈ (wordLayer S i)ᗮ := by
      apply (Submodule.mem_orthogonal _ _).2
      intro z hz
      exact Submodule.inner_left_of_mem_orthogonal v.property hz.2
    convert (wordLayer S i)ᗮ.add_mem hwU hwV using 1 <;> abel
  exact Submodule.eq_orthogonalProjection_of_mem_orthogonal hz hp

theorem wordLayer_projection_sum (S : Set (Module.End ℂ H))
    [∀ i, CompleteSpace (wordFlag S i)] [∀ i, CompleteSpace (wordLayer S i)]
    (n : ℕ) (hn : wordFlag S n = ⊥) (x : H) :
    (∑ i ∈ Finset.range n, ((wordLayer S i).orthogonalProjection x : H)) = x := by
  have hh (k : ℕ) :
      (∑ i ∈ Finset.range k, ((wordLayer S i).orthogonalProjection x : H)) =
      ((wordFlag S 0).orthogonalProjection x : H) -
        ((wordFlag S k).orthogonalProjection x : H) := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, ih, wordLayer_projection_split]
        abel
  rw [hh]
  have h0 : ((wordFlag S 0).orthogonalProjection x : H) = x :=
    Submodule.eq_orthogonalProjection_of_mem_orthogonal
      (by rw [wordFlag_zero]; exact Submodule.mem_top) (by simp)
  have hN : ((wordFlag S n).orthogonalProjection x : H) = 0 := by
    have h := ((wordFlag S n).orthogonalProjection x).property
    exact (show wordFlag S n ≤ ⊥ from le_of_eq hn) h
  rw [h0, hN, sub_zero]


theorem wordLayer_projection_comp_eq_zero {S : Set (Module.End ℂ H)}
    {i j : ℕ} (hij : i ≠ j)
    [CompleteSpace (wordLayer S i)] [CompleteSpace (wordLayer S j)] (x : H) :
    (wordLayer S i).orthogonalProjection ((wordLayer S j).orthogonalProjection x : H) = 0 := by
  apply (Submodule.orthogonalProjection_eq_zero_iff (K := wordLayer S i)).2
  apply (Submodule.mem_orthogonal _ _).2
  intro u hu
  let v := (wordLayer S j).orthogonalProjection x
  rcases lt_or_gt_of_ne hij with h | h
  · have hv : (v : H) ∈ wordFlag S (i+1) :=
      wordFlag_antitone S (Nat.succ_le_of_lt h) v.property.1
    exact Submodule.inner_left_of_mem_orthogonal hv hu.2
  · have hw : u ∈ wordFlag S (j+1) :=
      wordFlag_antitone S (Nat.succ_le_of_lt h) hu.1
    exact Submodule.inner_right_of_mem_orthogonal hw v.property.2

theorem wordLayer_projection_idem (S : Set (Module.End ℂ H)) (i : ℕ)
    [CompleteSpace (wordLayer S i)] (x : H) :
    (wordLayer S i).orthogonalProjection ((wordLayer S i).orthogonalProjection x : H) =
      (wordLayer S i).orthogonalProjection x :=
  (wordLayer S i).orthogonalProjection_mem_subspace_eq_self _

theorem wordLayer_projection_contraction (S : Set (Module.End ℂ H)) (i : ℕ)
    [CompleteSpace (wordLayer S i)] :
    ‖(wordLayer S i).orthogonalProjection‖ ≤ 1 :=
  (wordLayer S i).orthogonalProjection_norm_le


/-- A finite jointly nilpotent family supplies *all* the contraction-layer inputs. -/
theorem exists_contracting_flag_layers (S : Set (Module.End ℂ H)) (N : ℕ)
    [FiniteDimensional ℂ H]
    (h : ∀ w : List (Module.End ℂ H), w.length = N →
      (∀ A ∈ w, A ∈ S) → w.prod = 0) :
    ∃ P : Fin N → H →L[ℂ] H,
      (∀ i, ‖P i‖ ≤ 1) ∧
      (∑ i, P i) = 1 ∧
      (∀ i j, P i * P j = if i = j then P i else 0) ∧
      (∀ (A : H →L[ℂ] H), A.toLinearMap ∈ S →
        ∀ i j, ¬ j < i → (P i * A) * P j = 0) := by
  letI (i : ℕ) : CompleteSpace (wordFlag S i) := FiniteDimensional.complete ℂ _
  letI (i : ℕ) : CompleteSpace (wordLayer S i) := FiniteDimensional.complete ℂ _
  let P (i : Fin N) : H →L[ℂ] H :=
    (wordLayer S i.val).subtypeL.comp (wordLayer S i.val).orthogonalProjection
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · intro i
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    exact (mul_le_mul (Submodule.norm_subtypeL_le _) (wordLayer_projection_contraction S i.val)
      (norm_nonneg ((wordLayer S i.val).orthogonalProjection)) zero_le_one).trans_eq (one_mul _)
  · ext x
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.one_apply]
    change (∑ i : Fin N, ((wordLayer S i.val).orthogonalProjection x : H)) = x
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => ((wordLayer S i).orthogonalProjection x : H))]
    exact wordLayer_projection_sum S N (wordFlag_eq_bot_of_jointNilpotent h) x
  · intro i j
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl]
      ext x
      change ((wordLayer S i.val).orthogonalProjection
        ((wordLayer S i.val).orthogonalProjection x : H) : H) =
        ((wordLayer S i.val).orthogonalProjection x : H)
      exact congrArg Subtype.val (wordLayer_projection_idem S i.val x)
    · rw [if_neg hij]
      ext x
      change ((wordLayer S i.val).orthogonalProjection
        ((wordLayer S j.val).orthogonalProjection x : H) : H) = 0
      have hv : i.val ≠ j.val := fun heq => hij (Fin.ext heq)
      have hzero := wordLayer_projection_comp_eq_zero (S := S) hv x
      exact congrArg Subtype.val hzero
  · intro A hA i j hij
    ext x
    change ((wordLayer S i.val).orthogonalProjection
      (A ((wordLayer S j.val).orthogonalProjection x : H)) : H) = 0
    exact congrArg Subtype.val (compress_wordLayer_eq_zero hA i.val j.val (le_of_not_gt hij) x)

end Orthogonal

#print axioms wordFlag_zero
#print axioms wordFlag_succ_le
#print axioms map_wordFlag_le
#print axioms wordFlag_eq_bot_of_jointNilpotent
#print axioms compress_wordLayer_eq_zero
#print axioms wordLayer_projection_split
#print axioms wordLayer_projection_sum
#print axioms wordLayer_projection_comp_eq_zero
#print axioms wordLayer_projection_idem
#print axioms wordLayer_projection_contraction
#print axioms exists_contracting_flag_layers

end Shifts.A2JointFlag
