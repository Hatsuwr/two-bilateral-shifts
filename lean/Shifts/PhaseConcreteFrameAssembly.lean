import Shifts.PhaseConcreteFrameStage

noncomputable section
namespace Shifts
open MeasureTheory Filter Polynomial
open scoped ENNReal Topology Matrix

abbrev phaseFrameExponent (n s k : ℕ) :=
  ((phaseConcreteB3Model n).modulus k + (phaseActualRawData (ι := Fin n) k).m)*s

/-- Mathematical inputs still to be supplied by the wandering-frame proof.
The analytic scalar, determinant algebra and metric conversion are not
assumptions in this adapter. -/
structure PhaseFrameMatrixData (n s : ℕ) (P : PhaseSource circleHaar (n+1)) where
  M : ℕ → ℕ → Matrix (Fin s) (Fin s) PhaseBoundedL2
  u : UnitAddCircle → ℂ
  v : ℕ → UnitAddCircle → ℂ
  hu_meas : AEStronglyMeasurable u circleHaar
  hv_meas : ∀ k, AEStronglyMeasurable (v k) circleHaar
  hu_norm : ∀ᵐ x ∂circleHaar, ‖u x‖ = 1
  cocycle : ∀ k, ∀ᵐ x ∂circleHaar,
    (Matrix.of fun i j => (M k 0 i j).1 x).det =
      circleCoord x ^ phaseFrameExponent n s k * P.C k x ^ s * star (u x) * v k x
  rotated : ∀ k i, i < phasePeriod (n+1) k →
    PhaseBoundedL2.rotate (i • phaseActualAngle (Fin n) k) (PhaseBoundedL2.boundedDet (M k 0)) =
      PhaseBoundedL2.boundedDet (M k i)
  orbit : ∀ k, (PhaseBoundedL2.circleModel (phaseActualAngle (Fin n) k)).OrbitData
    (phasePeriod (n+1) k) (phaseFrameExponent n s k) (PhaseBoundedL2.boundedDet (M k 0))
  rot_close : Tendsto (fun k => eLpNorm (fun x => v k x - u x) 2 circleHaar) atTop (𝓝 0)
  approx_entries : ∀ᶠ k in atTop,
    (∀ i < phasePeriod (n+1) k, ∀ j l, ∀ᵐ x ∂circleHaar, ‖(M k i j l).1 x‖ ≤ 1) ∧
    (∀ i < phasePeriod (n+1) k, ∀ j l, ∃ Q : ℂ[X],
      dist (M k i j l) (PhaseBoundedL2.evalBounded Q) ≤ 2*b2Tolerance (phaseFrameStage n s k).tolerance)

theorem PhaseFrameMatrixData.toFrameEstimates {n s : ℕ} {P : PhaseSource circleHaar (n+1)}
    (F : PhaseFrameMatrixData n s P) : FrameEstimates P (phaseFrameStage n s) s := by
  refine ⟨fun k x => circleCoord x ^ phaseFrameExponent n s k,
    fun k x => (Matrix.of fun i j => (F.M k 0 i j).1 x).det, F.u, F.v,
    fun k => PhaseBoundedL2.boundedDet (F.M k 0), F.hu_meas, F.hv_meas, F.hu_norm, ?_,
    F.cocycle, F.rot_close, ?_, ?_⟩
  · exact fun k => Eventually.of_forall fun x => by rw [norm_pow, circleCoord_norm, one_pow]
  · intro k z
    exact (PhaseBoundedL2.boundedDet_metric (F.M k 0) (phaseFrameExponent n s k) z).le
  · filter_upwards [F.approx_entries] with k hk
    exact PhaseBoundedL2.determinantStage_entries _ _ (F.orbit k) (F.M k) (F.rotated k) hk.1 hk.2

end Shifts
