import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
import Shifts.A3FiniteStagePaths
import Shifts.A2CoherentOperators

noncomputable section
namespace Shifts
open Filter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Eventually restricting to actual nonunital finite stages is enough
to assemble bounded detector extensions. Add the ambient unit separately. -/
def a2NonUnitalEventuallyRestricted (K : ℕ → Submodule ℂ E)
    (L : ∀ j, NonUnitalSubalgebra ℂ (K j →L[ℂ] K j)) : NonUnitalSubalgebra ℂ (E →L[ℂ] E) where
  carrier := {B | ∀ᶠ j in atTop, ∃ C ∈ L j, ∀ x : K j, B x = (C x : E)}
  zero_mem' := Eventually.of_forall (fun j => ⟨0, (L j).zero_mem, by simp⟩)
  smul_mem' := by
    intro c B hB
    filter_upwards [hB] with j h
    obtain ⟨C,hC,eC⟩ := h
    refine ⟨c • C, (L j).smul_mem c hC, fun x => ?_⟩
    change c • B x = c • (C x : E)
    rw [eC]
  add_mem' := by
    intro B B' hB hB'
    filter_upwards [hB,hB'] with j h h'
    obtain ⟨C,hC,eC⟩ := h
    obtain ⟨C',hC',eC'⟩ := h'
    refine ⟨C+C', (L j).add_mem hC hC', fun x => ?_⟩
    change B x + B' x = ((C x : K j) : E) + ((C' x : K j) : E)
    rw [eC,eC']
  mul_mem' := by
    intro B B' hB hB'
    filter_upwards [hB,hB'] with j h h'
    obtain ⟨C,hC,eC⟩ := h
    obtain ⟨C',hC',eC'⟩ := h'
    refine ⟨C*C', (L j).mul_mem hC hC', fun x => ?_⟩
    change B (B' x) = (C (C' x) : E)
    rw [eC']
    exact eC (C' x)

theorem a2_mem_nonUnitalEventuallyRestricted (K : ℕ → Submodule ℂ E)
    (L : ∀ j, NonUnitalSubalgebra ℂ (K j →L[ℂ] K j)) (B : E →L[ℂ] E) :
    B ∈ a2NonUnitalEventuallyRestricted K L ↔
      ∀ᶠ j in atTop, ∃ C ∈ L j, ∀ x : K j, B x = (C x : E) := Iff.rfl


variable [CompleteSpace E]

/-- A single stage operator need only have coherent lifts *after* its
initial stage. The tail is still dense, so it produces an ambient member with
the same prescribed upper bound and the exact initial-stage restriction. -/
theorem a2_nonUnitalEventuallyRestricted_lift_from_tail
    (K : ℕ → Submodule ℂ E) (L : ∀ j, NonUnitalSubalgebra ℂ (K j →L[ℂ] K j))
    (hmon : Monotone K) (hden : Dense ((⨆ i, K i : Submodule ℂ E) : Set E))
    (j : ℕ) (C : ∀ n, K (j+n) →L[ℂ] K (j+n))
    (hCL : ∀ n, C n ∈ L (j+n))
    (hstep : ∀ n (x : K (j+n)),
      (C (n+1) ⟨x.1, hmon (Nat.add_le_add_left (Nat.le_succ n) j) x.2⟩ : E) =
        (C n x : E))
    {M : ℝ} (hM : 0 ≤ M) (hnorm : ∀ n, ‖C n‖ ≤ M) :
    ∃ B ∈ a2NonUnitalEventuallyRestricted K L, ‖B‖ ≤ M ∧ ∀ x : K j, B x = (C 0 x : E) := by
  let K' (n : ℕ) := K (j+n)
  have hmon' : Monotone K' := fun _ _ h => hmon (Nat.add_le_add_left h j)
  have heq : (⨆ n, K' n) = ⨆ n, K n := by
    apply le_antisymm
    · exact iSup_le (fun n => le_iSup K (j+n))
    · refine iSup_le fun n => ?_
      exact (hmon (Nat.le_add_left n j)).trans (le_iSup K' n)
  have hd' : Dense ((⨆ n, K' n : Submodule ℂ E) : Set E) := by
    rwa [heq]
  obtain ⟨B,hB,hrest⟩ := A2CoherentOperators.exists_stageOperator K' hmon' hd' C
    (A2CoherentOperators.coherence_of_successor K' hmon' C hstep) hM hnorm
  refine ⟨B, (a2_mem_nonUnitalEventuallyRestricted K L B).mpr ?_, hB, hrest 0⟩
  filter_upwards [eventually_ge_atTop j] with m hm
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hm
  exact ⟨C n, hCL n, hrest n⟩


/-- Successor maps on the finite operator algebras, iterated concretely
starting from one stage unit-ball member. -/
def a2NonUnitalStageTail
    (K : ℕ → Submodule ℂ E) (L : ∀ j, NonUnitalSubalgebra ℂ (K j →L[ℂ] K j))
    (S : ∀ j, L j → L (j+1)) (j : ℕ) (C : L j) :
    ∀ n, L (j+n)
  | 0 => C
  | n+1 => S (j+n) (a2NonUnitalStageTail K L S j C n)

/-- Supply the lower witness lift from only successor extension maps,
exact restriction identities, and norm nonincrease. -/
theorem a2_nonUnitalEventuallyRestricted_lift_of_successors
    (K : ℕ → Submodule ℂ E) (L : ∀ j, NonUnitalSubalgebra ℂ (K j →L[ℂ] K j))
    (hmon : Monotone K) (hden : Dense ((⨆ i, K i : Submodule ℂ E) : Set E))
    (S : ∀ j, L j → L (j+1))
    (hS : ∀ j (D : L j) (x : K j),
      ((S j D : K (j+1) →L[ℂ] K (j+1)) ⟨x.1, hmon (Nat.le_succ j) x.2⟩ : E) =
        ((D : K j →L[ℂ] K j) x : E))
    (hSn : ∀ j (D : L j), ‖(S j D : K (j+1) →L[ℂ] K (j+1))‖ ≤ ‖(D : K j →L[ℂ] K j)‖)
    (j : ℕ) (C : K j →L[ℂ] K j) (hC : C ∈ L j) (hcn : ‖C‖ ≤ 1) :
    ∃ B ∈ a2NonUnitalEventuallyRestricted K L, ‖B‖ ≤ 1 ∧ ∀ x : K j, B x = (C x : E) := by
  let F (n : ℕ) : K (j+n) →L[ℂ] K (j+n) := a2NonUnitalStageTail K L S j ⟨C,hC⟩ n
  apply a2_nonUnitalEventuallyRestricted_lift_from_tail K L hmon hden j F
    (fun n => (a2NonUnitalStageTail K L S j ⟨C,hC⟩ n).property) ?_ zero_le_one ?_
  · intro n x
    exact hS (j+n) (a2NonUnitalStageTail K L S j ⟨C,hC⟩ n) x
  · intro n
    induction n with
    | zero => exact hcn
    | succ n ih => exact (hSn (j+n) (a2NonUnitalStageTail K L S j ⟨C,hC⟩ n)).trans ih

end Shifts

#print axioms Shifts.a2NonUnitalEventuallyRestricted
#print axioms Shifts.a2_mem_nonUnitalEventuallyRestricted

#print axioms Shifts.a2_nonUnitalEventuallyRestricted_lift_from_tail

#print axioms Shifts.a2_nonUnitalEventuallyRestricted_lift_of_successors
