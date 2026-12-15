import Shifts.PhaseB4DetOrbit
import Shifts.PhaseHaarRotationContinuity

noncomputable section
namespace Shifts
open MeasureTheory Matrix Filter
open scoped Matrix ComplexConjugate

variable {s : ℕ}

theorem phaseRecoveredWeight_measurable (n k : ℕ) : Measurable (phaseRecoveredWeight n k) := by
  unfold phaseRecoveredWeight PhaseFrameFactors.stageRatio
  exact (circleCoord.continuous.measurable.pow_const _).mul (concretePhaseRatio_measurable _ _ _ _)

theorem phaseB4_matrixEntry_meas
    (A : UnitAddCircle → Matrix (Fin s) (Fin s) ℂ)
    (ha : ∀ i j, AEStronglyMeasurable (fun x => A x i j) circleHaar)
    (n k : ℕ) (i j : Fin s) :
    AEStronglyMeasurable
      (fun x => phaseFrameCocycle A (phaseActualAngle (Fin n) k) (phaseRecoveredWeight n k) x i j)
      circleHaar := by
  unfold phaseFrameCocycle
  change AEStronglyMeasurable (fun x =>
    phaseRecoveredWeight n k x * ∑ l, conj (A x l i) * A (haarRotate (phaseActualAngle (Fin n) k) x) l j) _
  exact (phaseRecoveredWeight_measurable n k).aestronglyMeasurable.mul
    (Finset.univ.aestronglyMeasurable_sum fun l _ =>
      (Complex.continuous_conj.comp_aestronglyMeasurable (ha l i)).mul
        ((ha l j).comp_quasiMeasurePreserving (haarRotate_preserves _).quasiMeasurePreserving))

def phaseB4_boundedCocycle (A : UnitAddCircle → Matrix (Fin s) (Fin s) ℂ)
    (ha : ∀ i j, AEStronglyMeasurable (fun x => A x i j) circleHaar)
    (hL : ∀ x, (A x)ᴴ * A x = 1) (hR : ∀ x, A x * (A x)ᴴ = 1) (n k : ℕ) :
    Matrix (Fin s) (Fin s) PhaseBoundedL2 := Matrix.of fun i j =>
  PhaseBoundedL2.ofBoundedFunction _ (phaseB4_matrixEntry_meas A ha n k i j) 1
    (Eventually.of_forall fun x =>
      phaseUnitary_entry_bound _ (phaseFrameCocycle_unitary A hL hR _ _ (phaseRecoveredWeight_norm n k) x) i j)

theorem phaseB4_boundedCocycle_ae (A : UnitAddCircle → Matrix (Fin s) (Fin s) ℂ)
    (ha : ∀ i j, AEStronglyMeasurable (fun x => A x i j) circleHaar)
    (hL : ∀ x, (A x)ᴴ * A x = 1) (hR : ∀ x, A x * (A x)ᴴ = 1)
    (n k : ℕ) (i j : Fin s) :
    (phaseB4_boundedCocycle A ha hL hR n k i j).1 =ᵐ[circleHaar] fun x =>
      phaseFrameCocycle A (phaseActualAngle (Fin n) k) (phaseRecoveredWeight n k) x i j :=
  PhaseBoundedL2.ofBoundedFunction_ae _ (phaseB4_matrixEntry_meas A ha n k i j) 1
    (Eventually.of_forall fun x =>
      phaseUnitary_entry_bound _ (phaseFrameCocycle_unitary A hL hR _ _ (phaseRecoveredWeight_norm n k) x) i j)

theorem phaseB4_boundedCocycle_det_ae (A : UnitAddCircle → Matrix (Fin s) (Fin s) ℂ)
    (ha : ∀ i j, AEStronglyMeasurable (fun x => A x i j) circleHaar)
    (hL : ∀ x, (A x)ᴴ * A x = 1) (hR : ∀ x, A x * (A x)ᴴ = 1)
    (n k : ℕ) :
    (PhaseBoundedL2.boundedDet (phaseB4_boundedCocycle A ha hL hR n k)).1 =ᵐ[circleHaar] fun x =>
      (phaseFrameCocycle A (phaseActualAngle (Fin n) k) (phaseRecoveredWeight n k) x).det := by
  filter_upwards [PhaseBoundedL2.boundedDet_ae (phaseB4_boundedCocycle A ha hL hR n k),
    eventually_all.2 (fun i => eventually_all.2 (phaseB4_boundedCocycle_ae A ha hL hR n k i))]
    with x h hx
  rw [h]
  congr 1
  ext i j
  exact hx i j

private theorem phaseOrbit_of_ae_rep {a : UnitAddCircle} {q d : ℕ}
    (f : PhaseBoundedL2) (G : UnitAddCircle → ℂ)
    (hAE : f.1 =ᵐ[circleHaar] G)
    (hG : ∀ᵐ x ∂circleHaar, ‖G x‖ = 1)
    (β : ℂ) (hβ : ‖β‖ = 1)
    (hprod : ∀ x, (∏ l ∈ Finset.range q, G (haarRotate (l • a) x)) = β * circleCoord x ^ (d*q)) :
    (PhaseBoundedL2.circleModel a).OrbitData q d f := by
  have hf : ∀ᵐ x ∂circleHaar, ‖f.1 x‖ = 1 := by
    filter_upwards [hAE, hG] with x hx hy
    rw [hx, hy]
  apply PhaseBoundedL2.orbitData_of_ae f hf β hβ
  have hR' : ∀ᵐ x ∂circleHaar, ∀ l ∈ Finset.range q, f.1 (haarRotate (l • a) x) =
      G (haarRotate (l • a) x) := by
    have hl (l : {l // l ∈ Finset.range q}) : ∀ᵐ x ∂circleHaar,
        f.1 (haarRotate (l.1 • a) x) = G (haarRotate (l.1 • a) x) :=
      (haarRotate_preserves (l.1 • a)).quasiMeasurePreserving.ae_eq (g₁ := (f.1 : UnitAddCircle → ℂ)) (g₂ := G) hAE
    exact (eventually_all.2 hl).mono fun _ hx l hmem => hx ⟨l,hmem⟩
  filter_upwards [hR'] with x hx
  exact (Finset.prod_congr rfl hx).trans (hprod x)

attribute [local irreducible] phaseB4_boundedCocycle phaseFrameCocycle phaseRecoveredWeight

theorem phaseB4_boundedCocycle_orbit (A : UnitAddCircle → Matrix (Fin s) (Fin s) ℂ)
    (ha : ∀ i j, AEStronglyMeasurable (fun x => A x i j) circleHaar)
    (hL : ∀ x, (A x)ᴴ * A x = 1) (hR : ∀ x, A x * (A x)ᴴ = 1)
    (n k : ℕ) :
    (PhaseBoundedL2.circleModel (phaseActualAngle (Fin n) k)).OrbitData (phasePeriod (n+1) k)
      (phaseFrameExponent n s k) (PhaseBoundedL2.boundedDet (phaseB4_boundedCocycle A ha hL hR n k)) := by
  obtain ⟨β, hβ, hprod⟩ := phaseB4_recovered_det_orbit n k A hL
  refine phaseOrbit_of_ae_rep _ _ (phaseB4_boundedCocycle_det_ae A ha hL hR n k) ?_ β hβ hprod
  exact Eventually.of_forall fun x =>
    phaseDet_norm_of_unitary _ (phaseFrameCocycle_unitary A hL hR _ _ (phaseRecoveredWeight_norm n k) x)

theorem phaseB4_frame_det_meas (A : UnitAddCircle → Matrix (Fin s) (Fin s) ℂ)
    (ha : ∀ i j, AEStronglyMeasurable (fun x => A x i j) circleHaar) :
    AEStronglyMeasurable (fun x => (A x).det) circleHaar := by
  have hc : Continuous fun B : Fin s → Fin s → ℂ => (Matrix.of B).det :=
    (show Continuous (fun B : Fin s → Fin s → ℂ => Matrix.of B) from continuous_id).matrix_det
  have h : AEMeasurable (fun x i j => A x i j) circleHaar :=
    aemeasurable_pi_lambda _ fun i => aemeasurable_pi_lambda _ fun j => (ha i j).aemeasurable
  exact (hc.measurable.comp_aemeasurable h).aestronglyMeasurable

end Shifts
