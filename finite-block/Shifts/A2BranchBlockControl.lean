import Shifts.A2BranchRecursion
import Mathlib.Algebra.Algebra.NonUnitalSubalgebra

noncomputable section
set_option maxHeartbeats 3500000
namespace Shifts.A2BranchBlockControl
open Shifts.A2BranchRecursion A3DescendantEnergy

variable {K : ℕ → Type*} [∀ n, NormedAddCommGroup (K n)] [∀ n, InnerProductSpace ℂ (K n)]
variable [∀ n, CompleteSpace (K n)]
variable (S : ∀ n, NonUnitalSubalgebra ℂ (K n →L[ℂ] K n))
variable (U : ∀ n, Fin 2 → K n →ₗᵢ[ℂ] K (n+1))
variable (L : ∀ n, S n → S n → S (n+1))

def assemble (n : ℕ) : ∀ d, (Leaf d → S n) → S (n+d)
  | 0, a => a PUnit.unit
  | d+1, a => L (n+d) (assemble n d (fun j => a (0,j))) (assemble n d (fun j => a (1,j)))

theorem assemble_controls (γ : ℕ → ℝ) (hγ : ∀ n, 0 ≤ γ n)
    (hL : ∀ n (a b : S n), ‖(a : K n →L[ℂ] K n)‖ ≤ 1 →
      ‖(b : K n →L[ℂ] K n)‖ ≤ 1 →
      ∀ (R : Fin 2 → K n →L[ℂ] K n) (ε : ℝ), 0 ≤ ε →
      (∀ i : Fin 2, ‖(if i = 0 then (a : K n →L[ℂ] K n) else (b : K n →L[ℂ] K n)) - R i‖ ≤ ε) →
      let T := (L n a b : K (n+1) →L[ℂ] K (n+1))
      ‖T‖ ≤ 1 ∧ ‖T - copyBlock (U n) R‖ ≤ γ n + ε)
    (n d : ℕ) (a : Leaf d → S n)
    (ha : ∀ j, ‖(a j : K n →L[ℂ] K n)‖ ≤ 1) :
    let T := (assemble S L n d a : K (n+d) →L[ℂ] K (n+d))
    ‖T‖ ≤ 1 ∧ ‖T - copyBlock (copies U n d) (fun j => (a j : K n →L[ℂ] K n))‖ ≤
        ∑ k ∈ Finset.range d, γ (n+k) := by
  induction d with
  | zero =>
    have h : copyBlock (copies U n 0) (fun j => (a j : K n →L[ℂ] K n)) =
        (a PUnit.unit : K n →L[ℂ] K n) := by
      apply ContinuousLinearMap.ext
      intro x
      rw [copyBlock_apply]
      change (∑ j : PUnit, (a j : K n →L[ℂ] K n) ((ContinuousLinearMap.id ℂ (K n)).adjoint x)) = _
      simp
    dsimp only [assemble]
    rw [h, sub_self, norm_zero]
    exact ⟨ha _, by simp⟩
  | succ d ih =>
    let B : Fin 2 → S (n+d) := fun i => assemble S L n d (fun j => a (i,j))
    let R : Fin 2 → K (n+d) →L[ℂ] K (n+d) := fun i =>
      copyBlock (copies U n d) (fun j => (a (i,j) : K n →L[ℂ] K n))
    let ε := ∑ k ∈ Finset.range d, γ (n+k)
    have hε : 0 ≤ ε := Finset.sum_nonneg fun k _ => hγ (n+k)
    have hn (i : Fin 2) : ‖(B i : K (n+d) →L[ℂ] K (n+d))‖ ≤ 1 :=
      (ih (fun j => a (i,j)) (fun j => ha (i,j))).1
    have he (i : Fin 2) : ‖(B i : K (n+d) →L[ℂ] K (n+d)) - R i‖ ≤ ε :=
      (ih (fun j => a (i,j)) (fun j => ha (i,j))).2
    have hR : ∀ i : Fin 2, ‖(if i = 0 then (B 0 : K (n+d) →L[ℂ] K (n+d))
        else (B 1 : K (n+d) →L[ℂ] K (n+d))) - R i‖ ≤ ε := by
      intro i
      fin_cases i
      · simpa using he 0
      · simpa using he 1
    obtain ⟨hNorm,hErr⟩ := hL (n+d) (B 0) (B 1) (hn 0) (hn 1) R ε hε hR
    have hBlock : copyBlock (U (n+d)) R =
        copyBlock (copies U n (d+1)) (fun j => (a j : K n →L[ℂ] K n)) :=
      copyBlock_nested (copies U n d) (U (n+d)) _
    refine ⟨hNorm,?_⟩
    rw [← hBlock, Finset.sum_range_succ]
    simpa only [add_comm] using hErr

end Shifts.A2BranchBlockControl

#print axioms Shifts.A2BranchBlockControl.assemble
#print axioms Shifts.A2BranchBlockControl.assemble_controls
