import Shifts.PhaseB4Coordinate
import Shifts.PhaseMatrixHermitian

noncomputable section
namespace Shifts
open MeasureTheory Matrix Filter
open scoped InnerProductSpace Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def phaseModeInColumn (i : I) (k : ℤ) : PhaseHilbertFamily I :=
  (WithLp.linearEquiv 2 ℂ (PhaseL2Family I)).symm (Pi.single i (circleFourierBasis k))

theorem phaseModeInColumn_inner (i : I) (k : ℤ) (f : PhaseHilbertFamily I) :
    ⟪phaseModeInColumn i k, f⟫_ℂ = ⟪circleFourierBasis k, f i⟫_ℂ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · change ⟪Pi.single (f := fun _ : I => PhaseL2) i (circleFourierBasis k) i, f i⟫_ℂ = _
    rw [Pi.single_eq_same]
  · intro j _ hj
    change ⟪Pi.single (f := fun _ : I => PhaseL2) i (circleFourierBasis k) j, f j⟫_ℂ = 0
    rw [Pi.single_eq_of_ne hj, inner_zero_left]
  · simp

/-- Coordinate identity after transporting the measurable frame to the
identified constant fibre. No surjectivity of the ambient inclusion is used. -/
theorem phaseBesselCoordinate_frame_apply (J : PhaseHilbertFamily I →ₗᵢ[ℂ] E)
    (i : I) (w : ℤ → E) (hw : Orthonormal ℂ w)
    (hJ : ∀ k, J (phaseModeInColumn i k) = w k)
    (f : PhaseHilbertFamily I) :
    phaseBesselCoordinate w hw (J f) = f i := by
  apply circleFourierBasis.repr.injective
  ext k
  simp only [HilbertBasis.repr_apply_apply]
  rw [phaseBesselCoordinate_coeff, ← hJ k, J.inner_map_map, phaseModeInColumn_inner]

theorem phaseMatrixUnitary_symm_ae (A B : UnitAddCircle → Matrix I I ℂ)
    (ha : ∀ i j, AEStronglyMeasurable (fun x => A x i j) circleHaar)
    (hb : ∀ i j, AEStronglyMeasurable (fun x => B x i j) circleHaar)
    (hAu : ∀ x, (A x)ᴴ * A x = 1) (hBu : ∀ x, (B x)ᴴ * B x = 1)
    (hAB : ∀ x, A x * B x = 1) (hBA : ∀ x, B x * A x = 1)
    (f : PhaseHilbertFamily I) (i : I) :
    (phaseMatrixUnitary A B ha hb hAu hBu hAB hBA).symm f i =ᵐ[circleHaar]
      fun x => (B x).mulVec (fun j => f j x) i :=
  phaseMatrixMultiplier_ae B hb hBu f i

theorem phaseBesselCoordinate_matrix_ae
    (A B : UnitAddCircle → Matrix I I ℂ)
    (ha : ∀ i j, AEStronglyMeasurable (fun x => A x i j) circleHaar)
    (hb : ∀ i j, AEStronglyMeasurable (fun x => B x i j) circleHaar)
    (hAu : ∀ x, (A x)ᴴ * A x = 1) (hBu : ∀ x, (B x)ᴴ * B x = 1)
    (hAB : ∀ x, A x * B x = 1) (hBA : ∀ x, B x * A x = 1)
    (K : PhaseHilbertFamily I →ₗᵢ[ℂ] E)
    (i : I) (w : ℤ → E) (hw : Orthonormal ℂ w)
    (hJ : ∀ k, K (phaseMatrixUnitary A B ha hb hAu hBu hAB hBA (phaseModeInColumn i k)) = w k)
    (f : PhaseHilbertFamily I) :
    phaseBesselCoordinate w hw (K f) =ᵐ[circleHaar]
      fun x => (B x).mulVec (fun j => f j x) i := by
  let U := phaseMatrixUnitary A B ha hb hAu hBu hAB hBA
  let J := K.comp U.toLinearIsometry
  have h := phaseBesselCoordinate_frame_apply J i w hw hJ (U.symm f)
  change phaseBesselCoordinate w hw (K (U (U.symm f))) = U.symm f i at h
  rw [U.apply_symm_apply] at h
  rw [h]
  exact phaseMatrixUnitary_symm_ae A B ha hb hAu hBu hAB hBA f i

end Shifts
