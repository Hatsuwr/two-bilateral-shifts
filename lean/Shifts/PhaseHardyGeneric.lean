import Shifts.PhaseMatrixHermitian
import Shifts.HardyRotation
import Mathlib.Algebra.Polynomial.Eval.Coeff

noncomputable section
namespace Shifts
open MeasureTheory Matrix Filter Polynomial
open scoped Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

def phasePolynomialCutoff (P : Matrix I I ℂ[X]) : ℕ :=
  (∑ i, ∑ j, (P i j).natDegree) + 1

theorem phasePolynomialCutoff_gt (P : Matrix I I ℂ[X]) (i j : I) :
    (P i j).natDegree < phasePolynomialCutoff P := by
  unfold phasePolynomialCutoff
  have h := (Finset.single_le_sum (f := fun j => (P i j).natDegree) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, (P i j).natDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i))
  exact Nat.lt_succ_of_le h

def phasePolynomialMatrix (P : Matrix I I ℂ[X]) (x : UnitAddCircle) : Matrix I I ℂ :=
  Matrix.of fun i j => (P i j).eval (circleCoord x)

def phasePolynomialFamily (P : Matrix I I ℂ[X]) (a : UnitAddCircle)
    (f : PhaseL2Family I) : PhaseL2Family I :=
  hardyPolynomialRotation (phasePolynomialCutoff P) a (fun i j d => (P i j).coeff d) f

theorem phasePolynomialFamily_ae (P : Matrix I I ℂ[X]) (a : UnitAddCircle)
    (f : PhaseL2Family I) (i : I) :
    phasePolynomialFamily P a f i =ᵐ[circleHaar] fun x =>
      (phasePolynomialMatrix P x).mulVec (fun j => f j (haarRotate a x)) i := by
  unfold phasePolynomialFamily
  filter_upwards [hardyPolynomialRotation_ae (phasePolynomialCutoff P) a
    (fun i j d => (P i j).coeff d) f i] with x hx
  rw [hx]
  simp only [phasePolynomialMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.eval_eq_sum_range' (phasePolynomialCutoff_gt P i j), Finset.sum_mul]

theorem phasePolynomialFamily_advances (P : Matrix I I ℂ[X]) (a : UnitAddCircle)
    (hP : ∀ i j, (P i j).coeff 0 = 0) (l : ℤ) (f : PhaseL2Family I)
    (hf : ∀ i, f i ∈ haarHardyLevel l) (i : I) :
    phasePolynomialFamily P a f i ∈ haarHardyLevel (l+1) :=
  hardyPolynomialRotation_advances _ _ _ hP _ f hf i


/-- Use only the a.e. specifications of the three operators. This keeps the
Hardy transport independent of the choice of frame and weight construction. -/
theorem phaseHardy_conjugacy
    (A : UnitAddCircle → Matrix I I ℂ) (a : UnitAddCircle)
    (w : UnitAddCircle → ℂ) (P : Matrix I I ℂ[X])
    (F : PhaseL2Family I → PhaseL2Family I) (U : PhaseL2 → PhaseL2)
    (hF : ∀ f i, F f i =ᵐ[circleHaar] fun x => (A x).mulVec (fun j => f j x) i)
    (hU : ∀ f, U f =ᵐ[circleHaar] fun x => w x * f (haarRotate a x))
    (hC : ∀ᵐ x ∂circleHaar,
      A x * phasePolynomialMatrix P x = w x • A (haarRotate a x))
    (f : PhaseL2Family I) :
    (fun i => U (F f i)) = F (phasePolynomialFamily P a f) := by
  funext i
  apply Lp.ext
  have hF' := (haarRotate_preserves a).quasiMeasurePreserving.tendsto_ae
    (eventually_all.2 (hF f))
  have hP := eventually_all.2 (phasePolynomialFamily_ae P a f)
  filter_upwards [hU (F f i), hF (phasePolynomialFamily P a f) i, hF', hP, hC]
    with x hx hfx hf' hp hc
  rw [hx, hfx, hf' i]
  rw [show (fun j => phasePolynomialFamily P a f j x) =
    (phasePolynomialMatrix P x).mulVec (fun j => f j (haarRotate a x)) from funext hp,
    Matrix.mulVec_mulVec, hc, Matrix.smul_mulVec_assoc]
  rfl

theorem phasePointwise_cocycle_left
    (A B C : Matrix I I ℂ) (w z : ℂ)
    (hu : A * Aᴴ = 1) (h : w • (Aᴴ * B) = C) :
    A * (z • C) = (z * w) • B := by
  rw [← h, smul_smul, Matrix.mul_smul, ← Matrix.mul_assoc, hu, one_mul]

end Shifts
