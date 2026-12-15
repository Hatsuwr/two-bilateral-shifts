import Shifts.PhaseB4ColumnBridge
import Shifts.PhaseConcreteFrameAssembly

noncomputable section
namespace Shifts
open MeasureTheory Matrix Filter Polynomial
open scoped Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def phaseFrameCocycle (A : UnitAddCircle → Matrix I I ℂ)
    (a : UnitAddCircle) (w : UnitAddCircle → ℂ) (x : UnitAddCircle) : Matrix I I ℂ :=
  w x • ((A x)ᴴ * A (haarRotate a x))

theorem phaseFrameCocycle_unitary (A : UnitAddCircle → Matrix I I ℂ)
    (hL : ∀ x, (A x)ᴴ * A x = 1) (hR : ∀ x, A x * (A x)ᴴ = 1)
    (a : UnitAddCircle) (w : UnitAddCircle → ℂ) (hw : ∀ x, ‖w x‖ = 1) (x : UnitAddCircle) :
    (phaseFrameCocycle A a w x)ᴴ * phaseFrameCocycle A a w x = 1 := by
  have hc : star (w x) * w x = 1 := by simpa [hw x] using Complex.conj_mul' (w x)
  unfold phaseFrameCocycle
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc, one_smul]
  rw [← Matrix.mul_assoc, Matrix.mul_assoc ((A (haarRotate a x))ᴴ), hR, Matrix.mul_one, hL]

theorem phaseFrameCocycle_det (A : UnitAddCircle → Matrix I I ℂ)
    (a : UnitAddCircle) (w : UnitAddCircle → ℂ) (x : UnitAddCircle) :
    (phaseFrameCocycle A a w x).det =
      w x ^ Fintype.card I * star (A x).det * (A (haarRotate a x)).det := by
  rw [phaseFrameCocycle, Matrix.det_smul, Matrix.det_mul, Matrix.det_conjTranspose, mul_assoc]

/-- The Bessel coordinate of a recovered target column is exactly
the corresponding entry of the weighted frame cocycle. -/
theorem phaseBesselCoordinate_cocycle_entry_ae
    (A : UnitAddCircle → Matrix I I ℂ)
    (ha : ∀ i j, AEStronglyMeasurable (fun x => A x i j) circleHaar)
    (hb : ∀ i j, AEStronglyMeasurable (fun x => (A x)ᴴ i j) circleHaar)
    (hL : ∀ x, (A x)ᴴ * A x = 1) (hR : ∀ x, A x * (A x)ᴴ = 1)
    (K : PhaseHilbertFamily I →ₗᵢ[ℂ] E)
    (i j : I) (b : ℤ → E) (hbasis : Orthonormal ℂ b)
    (a : UnitAddCircle) (w : UnitAddCircle → ℂ) (f : PhaseHilbertFamily I)
    (hf : ∀ l, f l =ᵐ[circleHaar] fun x => w x * A (haarRotate a x) l j)
    (hJ : ∀ k, K (phaseMatrixUnitary A (fun x => (A x)ᴴ) ha hb hL
      (fun x => by simpa only [Matrix.conjTranspose_conjTranspose] using hR x)
      hR hL (phaseModeInColumn i k)) = b k) :
    phaseBesselCoordinate b hbasis (K f) =ᵐ[circleHaar] fun x =>
      phaseFrameCocycle A a w x i j := by
  have h := phaseBesselCoordinate_matrix_ae A (fun x => (A x)ᴴ) ha hb hL
    (fun x => by simpa only [Matrix.conjTranspose_conjTranspose] using hR x)
    hR hL K i b hbasis hJ f
  filter_upwards [h, eventually_all.2 hf] with x hx hfx
  rw [hx]
  change ((A x)ᴴ *ᵥ fun l => f l x) i = phaseFrameCocycle A a w x i j
  rw [show (fun l => f l x) = w x • (fun l => A (haarRotate a x) l j) from funext hfx,
    Matrix.mulVec_smul]
  rfl

end Shifts
