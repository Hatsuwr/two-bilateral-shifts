import Shifts.PhaseB4FrameModes

noncomputable section
namespace Shifts
open MeasureTheory Matrix Filter
open scoped Matrix

variable {n s : ℕ}

def phaseRecoveredOp (n k : ℕ) : PhaseL2 →L[ℂ] PhaseL2 :=
  op phaseCircleS ^ ((phaseConcreteB3Model n).modulus k - 1) *
    op ((phaseActualRotations (ι := Fin n)).U k)

def phaseRecoveredWeight (n k : ℕ) (x : UnitAddCircle) : ℂ :=
  circleCoord x ^ ((phaseConcreteB3Model n).modulus k +
    (phaseActualRawData (ι := Fin n) k).m) * PhaseFrameFactors.stageRatio (ι := Fin n) k x

theorem phaseConstantFibre_diag (K : PhaseHilbertFamily (Fin s) →ₗᵢ[ℂ] PhaseHilbertFamily (Fin n))
    (C : Matrix (Fin n) (Fin s) ℂ)
    (hK : ∀ f i, K f i = ∑ j, C i j • f j)
    (U : PhaseL2 →L[ℂ] PhaseL2) (f : PhaseHilbertFamily (Fin s)) :
    phaseDiagColumn U (K f) = K (phaseDiagColumn U f) := by
  apply (WithLp.linearEquiv 2 ℂ (PhaseL2Family (Fin n))).injective
  funext i
  change U (K f i) = K (phaseDiagColumn U f) i
  rw [hK, hK, map_sum]
  exact Finset.sum_congr rfl fun j _ => U.map_smul (C i j) (f j)

theorem phaseConstantFibre_zpow (K : PhaseHilbertFamily (Fin s) →ₗᵢ[ℂ] PhaseHilbertFamily (Fin n))
    (C : Matrix (Fin n) (Fin s) ℂ)
    (hK : ∀ f i, K f i = ∑ j, C i j • f j)
    (k : ℤ) (f : PhaseHilbertFamily (Fin s)) :
    K ((phaseHilbertShift ^ k) f) = (ampShift phaseCircleS n ^ k) (K f) := by
  apply (WithLp.linearEquiv 2 ℂ (PhaseL2Family (Fin n))).injective
  funext i
  change K ((phaseHilbertShift ^ k) f) i = (phaseHilbertShift ^ k) (K f) i
  rw [hK, phaseHilbertShift_zpow_apply, hK, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [phaseHilbertShift_zpow_apply, map_smul]

theorem phaseB4_concrete_recovered_entry_ae
    (A : UnitAddCircle → Matrix (Fin s) (Fin s) ℂ)
    (ha : ∀ i j, AEStronglyMeasurable (fun x => A x i j) circleHaar)
    (hb : ∀ i j, AEStronglyMeasurable (fun x => (A x)ᴴ i j) circleHaar)
    (hL : ∀ x, (A x)ᴴ * A x = 1) (hR : ∀ x, A x * (A x)ᴴ = 1)
    (K : PhaseHilbertFamily (Fin s) →ₗᵢ[ℂ] PhaseHilbertFamily (Fin n))
    (C : Matrix (Fin n) (Fin s) ℂ)
    (hK : ∀ f i, K f i = ∑ j, C i j • f j)
    (k : ℕ) (i j : Fin s) :
    let F := phaseMatrixUnitary A (fun x => (A x)ᴴ) ha hb hL
      (fun x => by simpa only [Matrix.conjTranspose_conjTranspose] using hR x) hR hL
    let w (l : Fin s) := K (F (phaseModeInColumn l 0))
    ∀ (hw : Orthonormal ℂ (fun z : ℤ => (ampShift phaseCircleS n ^ z) (w i))),
    phaseBesselCoordinate (fun z : ℤ => (ampShift phaseCircleS n ^ z) (w i)) hw
      (phaseDiagColumn (phaseRecoveredOp n k) (w j)) =ᵐ[circleHaar]
      fun x => phaseFrameCocycle A (phaseActualAngle (Fin n) k) (phaseRecoveredWeight n k) x i j := by
  dsimp only
  let F := phaseMatrixUnitary A (fun x => (A x)ᴴ) ha hb hL
    (fun x => by simpa only [Matrix.conjTranspose_conjTranspose] using hR x) hR hL
  let w (l : Fin s) := K (F (phaseModeInColumn l 0))
  intro hw
  let f := phaseDiagColumn (phaseRecoveredOp n k) (F (phaseModeInColumn j 0))
  have hh : K f = phaseDiagColumn (phaseRecoveredOp n k) (w j) :=
    (phaseConstantFibre_diag K C hK _ _).symm
  have hf (l : Fin s) : f l =ᵐ[circleHaar] fun x =>
      phaseRecoveredWeight n k x * A (haarRotate (phaseActualAngle (Fin n) k) x) l j := by
    have hcol := phaseB4_frame_column_ae A (fun x => (A x)ᴴ) ha hb hL
      (fun x => by simpa only [Matrix.conjTranspose_conjTranspose] using hR x) hR hL j l
    have hr := (haarRotate_preserves (phaseActualAngle (Fin n) k)).quasiMeasurePreserving.tendsto_ae hcol
    filter_upwards [phaseConcrete_recovered_target_ae n k k (F (phaseModeInColumn j 0) l), hr]
      with x h hx
    change phaseRecoveredOp n k (F (phaseModeInColumn j 0) l) x =
      phaseRecoveredWeight n k x * A (haarRotate (phaseActualAngle (Fin n) k) x) l j
    rw [show phaseRecoveredOp n k (F (phaseModeInColumn j 0) l) x = _ from h]
    exact congrArg (fun z : ℂ => phaseRecoveredWeight n k x * z) hx
  change phaseBesselCoordinate (fun z : ℤ => (ampShift phaseCircleS n ^ z) (w i)) hw
    (phaseDiagColumn (phaseRecoveredOp n k) (w j)) =ᵐ[circleHaar] _
  rw [← hh]
  exact phaseBesselCoordinate_cocycle_entry_ae A ha hb hL hR K i j _
    hw _ _ f hf (phaseB4_frame_mode_of_column A _ ha hb hL
      (fun x => by simpa only [Matrix.conjTranspose_conjTranspose] using hR x) hR hL
      (ampShift phaseCircleS n) K (phaseConstantFibre_zpow K C hK) i)

end Shifts
