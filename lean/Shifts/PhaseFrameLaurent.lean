import Shifts.PhaseFiniteFrame
import Shifts.HardyRotation

noncomputable section

namespace Shifts
open Set Matrix
open scoped Matrix ComplexConjugate

def phaseRotateMap (a : UnitAddCircle) : C(UnitAddCircle, ℂ) →⋆ₐ[ℂ] C(UnitAddCircle, ℂ) :=
  ContinuousMap.compStarAlgHom' ℂ ℂ ⟨haarRotate a, (continuous_const.add continuous_id)⟩


theorem phaseRotateMap_mem (a : UnitAddCircle) (p : PhaseLaurent) :
    phaseRotateMap a (p : C(UnitAddCircle, ℂ)) ∈ fourierSubalgebra := by
  have hp : (p : C(UnitAddCircle, ℂ)) ∈ Submodule.span ℂ (range (fourier (T := (1 : ℝ)))) := by
    rw [← fourierSubalgebra_coe]
    exact p.property
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
  · rintro g ⟨n, rfl⟩
    have h : phaseRotateMap a (fourier n) = fourier n a • fourier n := by
      ext x
      exact circleFourier_add_argument n a x
    rw [h]
    exact (fourierSubalgebra (T := (1 : ℝ))).smul_mem (Algebra.subset_adjoin ⟨n, rfl⟩) _
  · rw [map_zero]
    exact zero_mem _
  · intro f g _ _ hf hg
    rw [map_add]
    exact add_mem hf hg
  · intro c f _ hf
    rw [map_smul]
    exact (fourierSubalgebra (T := (1 : ℝ))).smul_mem hf c

def phaseRotateLaurent (a : UnitAddCircle) (p : PhaseLaurent) : PhaseLaurent :=
  ⟨phaseRotateMap a p, phaseRotateMap_mem a p⟩

@[simp] theorem phaseRotateLaurent_eval (a : UnitAddCircle) (p : PhaseLaurent)
    (x : UnitAddCircle) : phaseLaurentEval x (phaseRotateLaurent a p) =
      phaseLaurentEval (haarRotate a x) p := rfl

namespace PhaseFrameFactors
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {δ : ℕ → ℝ} (F : PhaseFrameFactors ι δ)

def PL (n : ℕ) : Matrix (Option ι) (Option ι) PhaseLaurent :=
  phaseLeftProduct (fun j => (F.base j).map (phaseDilateLaurent (phaseScale (phaseFrameRank ι) j))) n

theorem PL_eval (n : ℕ) (x : UnitAddCircle) :
    (phaseLaurentEval x).mapMatrix (F.PL n) = F.P n x := by
  induction n with
  | zero => simp [PL, P]
  | succ n ih =>
    change (phaseLaurentEval x).mapMatrix ((F.base n).map
      (phaseDilateLaurent (phaseScale (phaseFrameRank ι) n)) * F.PL n) = F.B n x * F.P n x
    rw [map_mul, ih]
    rfl

def cocycleLaurent (k : ℕ) : Matrix (Option ι) (Option ι) PhaseLaurent :=
  (F.PL (k+1))ᴴ * (F.PL (k+1)).map (phaseRotateLaurent (phaseStageAngle (phaseFrameRank ι) k))

theorem cocycleLaurent_eval (k : ℕ) (x : UnitAddCircle) :
    (phaseLaurentEval x).mapMatrix (F.cocycleLaurent k) =
      (F.P (k+1) x)ᴴ * F.P (k+1) (haarRotate (phaseStageAngle (phaseFrameRank ι) k) x) := by
  unfold cocycleLaurent
  rw [map_mul]
  have hl : (phaseLaurentEval x).mapMatrix (F.PL (k+1))ᴴ =
      ((phaseLaurentEval x).mapMatrix (F.PL (k+1)))ᴴ := rfl
  rw [hl, F.PL_eval]
  change _ * (phaseLaurentEval (haarRotate (phaseStageAngle (phaseFrameRank ι) k) x)).mapMatrix
    (F.PL (k+1)) = _
  rw [F.PL_eval]

end PhaseFrameFactors

/-- One common positive monomial clears every Laurent entry and makes the
resulting constant matrix zero. This is the polynomial input for Hardy advance. -/
theorem phaseLaurentMatrix_positive_shift {n : Type*} [Fintype n] [DecidableEq n]
    (L : Matrix n n PhaseLaurent) :
    ∃ (m : ℕ) (A : Matrix n n (Polynomial ℂ)), 0 < m ∧
      (∀ i j, (A i j).coeff 0 = 0) ∧
      (∀ x : UnitAddCircle, ∀ i j,
        (A i j).eval (circleCoord x) =
          circleCoord x ^ m * ((phaseLaurentEval x).mapMatrix L) i j) := by
  classical
  have h i j := phaseLaurent_shift_poly (L i j)
  choose d Q hQ using h
  let m := (∑ i, ∑ j, d i j) + 1
  have hd (i j : n) : d i j < m := by
    have h := (Finset.single_le_sum (f := d i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, d i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    exact Nat.lt_succ_of_le h
  let A : Matrix n n (Polynomial ℂ) := Matrix.of fun i j => Polynomial.X^(m - d i j) * Q i j
  refine ⟨m, A, Nat.succ_pos _, ?_, ?_⟩
  · intro i j
    change (Polynomial.X^(m - d i j) * Q i j).coeff 0 = 0
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, zero_pow (Nat.sub_ne_zero_of_lt (hd i j)), zero_mul]
  · intro x i j
    change (Polynomial.X^(m - d i j) * Q i j).eval (circleCoord x) = _
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, hQ i j x,
      ← mul_assoc, ← pow_add, Nat.sub_add_cancel (hd i j).le]
    rfl

end Shifts
