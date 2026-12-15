import Shifts.A2InstalledDiagonal
import Shifts.A3CopyGlue
import Mathlib.Algebra.BigOperators.Fin

noncomputable section
namespace Shifts.A2PrimaryCopies
open scoped InnerProductSpace
open Shifts.A2ActualDiagonal Shifts.A2InstalledDiagonal A3DescendantEnergy

variable (H D E : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]

abbrev Fork := ForkSpace H D E
def fstIso : L2Pair H D →ₗᵢ[ℂ] Fork H D E where
  toLinearMap := primary (L2Pair H D) (L2Pair H E)
  norm_map' x := WithLp.norm_equiv_symm_fst 2 _ _ x
def sndIso : L2Pair H E →ₗᵢ[ℂ] Fork H D E where
  toLinearMap := auxiliary (L2Pair H D) (L2Pair H E)
  norm_map' x := WithLp.norm_equiv_symm_snd 2 _ _ x
def sidePrimary (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] :
    H →ₗᵢ[ℂ] L2Pair H F where
  toLinearMap := primary H F
  norm_map' x := WithLp.norm_equiv_symm_fst 2 _ _ x

def copies (i : Fin 2) : H →ₗᵢ[ℂ] Fork H D E :=
  if i = 0 then (fstIso H D E).comp (sidePrimary H D)
  else (sndIso H D E).comp (sidePrimary H E)

theorem orthogonal : OrthogonalFamily ℂ (fun _ : Fin 2 => H) (copies H D E) := by
  intro i j hij x y
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · change ⟪(WithLp.equiv 2 (L2Pair H D × L2Pair H E)).symm (sidePrimary H D x,0),
        (WithLp.equiv 2 (L2Pair H D × L2Pair H E)).symm (0,sidePrimary H E y)⟫_ℂ = 0
    simp [WithLp.prod_inner_apply]
  · change ⟪(WithLp.equiv 2 (L2Pair H D × L2Pair H E)).symm (0,sidePrimary H E x),
        (WithLp.equiv 2 (L2Pair H D × L2Pair H E)).symm (sidePrimary H D y,0)⟫_ℂ = 0
    simp [WithLp.prod_inner_apply]
  · exact (hij rfl).elim

theorem balancedPrimary_as_sum (c : ℂ) (hc : ‖c‖ ^ 2 * (2 : ℝ) = 1) (x : H) :
    (balancedPrimary (D := D) (E' := E) c hc x) = c • ∑ i : Fin 2, copies H D E i x := by
  rw [Fin.sum_univ_two]
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  all_goals
    apply (WithLp.equiv 2 _).injective
    apply Prod.ext
    all_goals simp [balancedPrimary, balancedPrimaryLin, copies, fstIso, sndIso,
      sidePrimary, primary, auxiliary]

variable [CompleteSpace H] [CompleteSpace D] [CompleteSpace E]

theorem left_adjoint (z : Fork H D E) :
    ((copies H D E 0).toContinuousLinearMap).adjoint z = z.fst.fst := by
  apply ext_inner_left (𝕜 := ℂ)
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪(WithLp.equiv 2 (L2Pair H D × L2Pair H E)).symm
    ((WithLp.equiv 2 (H × D)).symm (x,0),0), z⟫_ℂ = _
  simp [WithLp.prod_inner_apply]

theorem right_adjoint (z : Fork H D E) :
    ((copies H D E 1).toContinuousLinearMap).adjoint z = z.snd.fst := by
  apply ext_inner_left (𝕜 := ℂ)
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪(WithLp.equiv 2 (L2Pair H D × L2Pair H E)).symm
    (0,(WithLp.equiv 2 (H × E)).symm (x,0)), z⟫_ℂ = _
  simp [WithLp.prod_inner_apply]

/-- The ideal pair in the independent-lift estimate agrees with the
orthogonal descendant block construction, including zero auxiliaries. -/
theorem ideal_eq_copyBlock (A B : H →L[ℂ] H) :
    forkDiag A B (0 : D →L[ℂ] D) (0 : E →L[ℂ] E) =
      copyBlock (copies H D E) (fun i => if i = 0 then A else B) := by
  apply ContinuousLinearMap.ext
  intro z
  rw [copyBlock_apply, Fin.sum_univ_two, left_adjoint, right_adjoint]
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  all_goals
    apply (WithLp.equiv 2 _).injective
    apply Prod.ext
    all_goals simp [forkDiag, copies, fstIso, sndIso, sidePrimary, primary, auxiliary]


end Shifts.A2PrimaryCopies

#print axioms Shifts.A2PrimaryCopies.orthogonal
#print axioms Shifts.A2PrimaryCopies.balancedPrimary_as_sum

#print axioms Shifts.A2PrimaryCopies.left_adjoint
#print axioms Shifts.A2PrimaryCopies.right_adjoint
#print axioms Shifts.A2PrimaryCopies.ideal_eq_copyBlock
