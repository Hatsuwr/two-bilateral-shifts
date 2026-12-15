import Shifts.PhaseConcreteB3
import Shifts.PhaseTargetBoundary

noncomputable section
namespace Shifts
open MeasureTheory

theorem phaseDegree_eq_scale (r k : ℕ) :
    B3.degree (phasePeriod r) k = phaseScale r k := by
  induction k with
  | zero => simp [B3.degree, phaseScale]
  | succ k ih =>
    have h : B3.degree (phasePeriod r) (k+1) =
        B3.degree (phasePeriod r) k * phasePeriod r k := Finset.prod_range_succ _ _
    rw [h, ih, phaseScale_succ, mul_comm]

theorem phaseConcrete_modulus (n k : ℕ) :
    (phaseConcreteB3Model n).modulus k = phaseScale (n+1) (k+1) := by
  unfold B3.Model.modulus
  have h : (phaseConcreteB3Model n).q = phasePeriod (phaseFrameRank (Fin n)) := rfl
  rw [h, phaseDegree_eq_scale]
  simp [phaseFrameRank]

private def phaseOpHom : (PhaseL2 ≃ₗᵢ[ℂ] PhaseL2) →* (PhaseL2 →L[ℂ] PhaseL2) where
  toFun := op
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Exact a.e. identity for the recovered target in the B4 hypothesis. -/
theorem phaseConcrete_recovered_target_ae (n k j : ℕ) (f : PhaseL2) :
    ((op phaseCircleS ^ ((phaseConcreteB3Model n).modulus k - 1)) *
      op ((phaseActualRotations (ι := Fin n)).U j)) f =ᵐ[circleHaar] fun x =>
      (circleCoord x ^ ((phaseConcreteB3Model n).modulus k +
        (phaseActualRawData (ι := Fin n) j).m) *
        PhaseFrameFactors.stageRatio (ι := Fin n) j x) * f (haarRotate (phaseActualAngle (Fin n) j) x) := by
  let D := (phaseConcreteB3Model n).modulus k
  let m := (phaseActualRawData (ι := Fin n) j).m
  have hD : 0 < D := by
    unfold D
    rw [phaseConcrete_modulus]
    exact phaseScale_pos _ _
  have hm : D - 1 + (m + 1) = D + m := by omega
  have hh : phaseOpHom (phaseCircleS ^ (D-1)) = op phaseCircleS ^ (D-1) :=
    map_pow phaseOpHom _ _
  change ((op phaseCircleS ^ (D-1)) * op (phaseActualTarget (ι := Fin n) j)) f =ᵐ[circleHaar] _
  rw [← hh]
  have h := phaseActualTarget_shifted_ae (ι := Fin n) (D-1) j f
  change (phaseCircleS ^ (D-1)) (phaseActualTarget (ι := Fin n) j f) =ᵐ[circleHaar]
    (fun x => (circleCoord x ^ (D-1+(m+1)) * _) * _) at h
  rw [hm] at h
  exact h

end Shifts
