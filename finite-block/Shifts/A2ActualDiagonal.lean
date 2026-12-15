import Shifts.A2AuxiliaryOrder
import Mathlib.Analysis.InnerProductSpace.ProdL2

noncomputable section
namespace Shifts.A2ActualDiagonal
open scoped InnerProductSpace
open Shifts.A2InvariantFamily Shifts.A2AuxiliaryOrder

abbrev L2Pair (E F : Type*) := WithLp 2 (E × F)

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def diagPairLin (A : E →L[ℂ] E) (B : F →L[ℂ] F) : L2Pair E F →ₗ[ℂ] L2Pair E F where
  toFun x := (WithLp.equiv 2 (E × F)).symm (A x.fst, B x.snd)
  map_add' x y := by
    apply (WithLp.equiv 2 (E × F)).injective
    exact Prod.ext (A.map_add x.fst y.fst) (B.map_add x.snd y.snd)
  map_smul' c x := by
    apply (WithLp.equiv 2 (E × F)).injective
    exact Prod.ext (A.map_smul c x.fst) (B.map_smul c x.snd)

theorem diagPairLin_bound (A : E →L[ℂ] E) (B : F →L[ℂ] F)
    (M : ℝ) (hM : 0 ≤ M) (hA : ‖A‖ ≤ M) (hB : ‖B‖ ≤ M) (x : L2Pair E F) :
    ‖diagPairLin A B x‖ ≤ M * ‖x‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg hM (norm_nonneg _))
  rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, mul_add]
  change ‖A x.fst‖ ^ 2 + ‖B x.snd‖ ^ 2 ≤ _
  have ha := pow_le_pow_left₀ (norm_nonneg (A x.fst))
    ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg x.fst))) 2
  have hb := pow_le_pow_left₀ (norm_nonneg (B x.snd))
    ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg x.snd))) 2
  rw [mul_pow] at ha hb
  exact add_le_add ha hb

def diagPair (A : E →L[ℂ] E) (B : F →L[ℂ] F) : L2Pair E F →L[ℂ] L2Pair E F :=
  (diagPairLin A B).mkContinuous (max ‖A‖ ‖B‖)
    (diagPairLin_bound A B _ ((norm_nonneg A).trans (le_max_left _ _)) (le_max_left _ _) (le_max_right _ _))

@[simp] theorem diagPair_fst (A : E →L[ℂ] E) (B : F →L[ℂ] F) (x : L2Pair E F) :
    (diagPair A B x).fst = A x.fst := rfl

@[simp] theorem diagPair_snd (A : E →L[ℂ] E) (B : F →L[ℂ] F) (x : L2Pair E F) :
    (diagPair A B x).snd = B x.snd := rfl

theorem diagPair_norm_le (A : E →L[ℂ] E) (B : F →L[ℂ] F)
    (M : ℝ) (hM : 0 ≤ M) (hA : ‖A‖ ≤ M) (hB : ‖B‖ ≤ M) : ‖diagPair A B‖ ≤ M :=
  ContinuousLinearMap.opNorm_le_bound _ hM (diagPairLin_bound A B M hM hA hB)

theorem diagPair_mul (A A' : E →L[ℂ] E) (B B' : F →L[ℂ] F) :
    diagPair A B * diagPair A' B' = diagPair (A*A') (B*B') := by
  ext x
  rfl

theorem diagPair_adjoint [CompleteSpace E] [CompleteSpace F] [CompleteSpace (L2Pair E F)]
    (A : E →L[ℂ] E) (B : F →L[ℂ] F) :
    (diagPair A B).adjoint = diagPair A.adjoint B.adjoint := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
  intro x y
  simp only [WithLp.prod_inner_apply, diagPair_fst, diagPair_snd,
    ContinuousLinearMap.adjoint_inner_left]


theorem diagPair_sub (A A' : E →L[ℂ] E) (B B' : F →L[ℂ] F) :
    diagPair A B - diagPair A' B' = diagPair (A-A') (B-B') := by
  ext x
  rfl

variable {H D E' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D]
  [NormedAddCommGroup E'] [InnerProductSpace ℂ E']

abbrev ForkSpace (H D E' : Type*) := L2Pair (L2Pair H D) (L2Pair H E')

def forkDiag (A B : H →L[ℂ] H) (L : D →L[ℂ] D) (R : E' →L[ℂ] E') :
    ForkSpace H D E' →L[ℂ] ForkSpace H D E' := diagPair (diagPair A L) (diagPair B R)

theorem forkDiag_mul (A B A' B' : H →L[ℂ] H) (L L' : D →L[ℂ] D) (R R' : E' →L[ℂ] E') :
    forkDiag A B L R * forkDiag A' B' L' R' =
      forkDiag (A*A') (B*B') (L*L') (R*R') := by
  simp only [forkDiag, diagPair_mul]

theorem forkDiag_norm_le (A B : H →L[ℂ] H) (L : D →L[ℂ] D) (R : E' →L[ℂ] E')
    (M : ℝ) (hM : 0 ≤ M) (hA : ‖A‖ ≤ M) (hB : ‖B‖ ≤ M) (hL : ‖L‖ ≤ M) (hR : ‖R‖ ≤ M) :
    ‖forkDiag A B L R‖ ≤ M :=
  diagPair_norm_le _ _ M hM (diagPair_norm_le A L M hM hA hL) (diagPair_norm_le B R M hM hB hR)

/-- The two independent diagonal lifts differ from the primary-only blocks
by at most the chosen auxiliary diagonal bound. -/
theorem forkDiag_primary_error (A B : H →L[ℂ] H) (L : D →L[ℂ] D) (R : E' →L[ℂ] E')
    (γ : ℝ) (hγ : 0 ≤ γ) (hL : ‖L‖ ≤ γ) (hR : ‖R‖ ≤ γ) :
    ‖forkDiag A B L R - forkDiag A B (0 : D →L[ℂ] D) (0 : E' →L[ℂ] E')‖ ≤ γ := by
  simp only [forkDiag, diagPair_sub, sub_self, sub_zero]
  exact forkDiag_norm_le 0 0 L R γ hγ (by simpa) (by simpa) hL hR

def balancedPrimaryLin (c : ℂ) : H →ₗ[ℂ] ForkSpace H D E' where
  toFun x := (WithLp.equiv 2 (L2Pair H D × L2Pair H E')).symm
    ((WithLp.equiv 2 (H × D)).symm (c • x, 0), (WithLp.equiv 2 (H × E')).symm (c • x, 0))
  map_add' x y := by
    apply (WithLp.equiv 2 _).injective
    apply Prod.ext
    all_goals
      apply (WithLp.equiv 2 _).injective
      apply Prod.ext <;> simp [smul_add]
  map_smul' a x := by
    apply (WithLp.equiv 2 _).injective
    apply Prod.ext
    all_goals
      apply (WithLp.equiv 2 _).injective
      apply Prod.ext <;> simp [smul_comm c a]

/-- The old space sits as the exact isometric balanced primary copy. -/
def balancedPrimary (c : ℂ) (hc : ‖c‖ ^ 2 * (2 : ℝ) = 1) :
    H →ₗᵢ[ℂ] ForkSpace H D E' where
  toLinearMap := balancedPrimaryLin (H := H) (D := D) (E' := E') c
  norm_map' x := by
    have hp : ‖balancedPrimaryLin (H := H) (D := D) (E' := E') c x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
        WithLp.prod_norm_sq_eq_of_L2]
      change ‖c • x‖ ^ 2 + ‖(0 : D)‖ ^ 2 + (‖c • x‖ ^ 2 + ‖(0 : E')‖ ^ 2) = _
      simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero, norm_smul, mul_pow]
      calc
        _ = (‖c‖ ^ 2 * 2) * ‖x‖ ^ 2 := by ring
        _ = _ := by rw [hc, one_mul]
    exact le_antisymm (le_of_sq_le_sq hp.le (norm_nonneg _))
      (le_of_sq_le_sq hp.ge (norm_nonneg _))

theorem forkDiag_equal_intertwines
    (A : H →L[ℂ] H) (L : D →L[ℂ] D) (R : E' →L[ℂ] E')
    (c : ℂ) (hc : ‖c‖ ^ 2 * (2 : ℝ) = 1) (x : H) :
    forkDiag A A L R (balancedPrimary c hc x) = balancedPrimary c hc (A x) := by
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  all_goals
    apply (WithLp.equiv 2 _).injective
    apply Prod.ext <;> simp [balancedPrimary, balancedPrimaryLin, forkDiag]

theorem forkDiag_equal_norm
    (A : H →L[ℂ] H) (L : D →L[ℂ] D) (R : E' →L[ℂ] E')
    (c : ℂ) (hc : ‖c‖ ^ 2 * (2 : ℝ) = 1) (hL : ‖L‖ ≤ ‖A‖) (hR : ‖R‖ ≤ ‖A‖) :
    ‖forkDiag A A L R‖ = ‖A‖ := by
  apply le_antisymm (forkDiag_norm_le A A L R _ (norm_nonneg _) le_rfl le_rfl hL hR)
  apply ContinuousLinearMap.opNorm_le_bound A (norm_nonneg (forkDiag A A L R))
  intro x
  have h := (forkDiag A A L R).le_opNorm (balancedPrimary c hc x)
  rwa [forkDiag_equal_intertwines, LinearIsometry.norm_map, LinearIsometry.norm_map] at h

variable [CompleteSpace H] [CompleteSpace D] [CompleteSpace E']

theorem forkDiag_equal_adjoint_intertwines
    (A : H →L[ℂ] H) (L : D →L[ℂ] D) (R : E' →L[ℂ] E')
    (c : ℂ) (hc : ‖c‖ ^ 2 * (2 : ℝ) = 1) (x : H) :
    (forkDiag A A L R).adjoint (balancedPrimary c hc x) = balancedPrimary c hc (A.adjoint x) := by
  simp only [forkDiag, diagPair_adjoint]
  exact forkDiag_equal_intertwines A.adjoint L.adjoint R.adjoint c hc x

end Shifts.A2ActualDiagonal

#print axioms Shifts.A2ActualDiagonal.diagPair_norm_le
#print axioms Shifts.A2ActualDiagonal.diagPair_mul
#print axioms Shifts.A2ActualDiagonal.diagPair_adjoint

#print axioms Shifts.A2ActualDiagonal.forkDiag_mul
#print axioms Shifts.A2ActualDiagonal.forkDiag_primary_error
#print axioms Shifts.A2ActualDiagonal.forkDiag_equal_norm
#print axioms Shifts.A2ActualDiagonal.forkDiag_equal_adjoint_intertwines
