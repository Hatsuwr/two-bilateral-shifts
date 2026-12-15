import Shifts.PhaseB4ConcreteEntries

noncomputable section
namespace Shifts
open MeasureTheory Matrix Filter Polynomial
open scoped Matrix

variable {n s : ℕ}

theorem phaseRecoveredWeight_norm (n k : ℕ) (x : UnitAddCircle) :
    ‖phaseRecoveredWeight n k x‖ = 1 := by
  unfold phaseRecoveredWeight PhaseFrameFactors.stageRatio
  rw [norm_mul, norm_pow, circleCoord_norm, one_pow, one_mul]
  exact concretePhaseRatio_norm _ _ _ _ x

/-- Once the square wandering frame and constant-fibre inclusion are supplied,
the actual recovered-target entry has a bona-fide bounded L² representative
and satisfies the analytic distance hypothesis of B2. -/
theorem phaseB4_concrete_entry_approx
    (A : UnitAddCircle → Matrix (Fin s) (Fin s) ℂ)
    (ha : ∀ i j, AEStronglyMeasurable (fun x => A x i j) circleHaar)
    (hb : ∀ i j, AEStronglyMeasurable (fun x => (A x)ᴴ i j) circleHaar)
    (hL : ∀ x, (A x)ᴴ * A x = 1) (hR : ∀ x, A x * (A x)ᴴ = 1)
    (K : PhaseHilbertFamily (Fin s) →ₗᵢ[ℂ] PhaseHilbertFamily (Fin n))
    (C : Matrix (Fin n) (Fin s) ℂ)
    (hK : ∀ f i, K f i = ∑ j, C i j • f j)
    (k : ℕ) (i j : Fin s) (M : Submodule ℂ (Fin n → PhaseL2))
    (hs : Preserves M (op phaseCircleS))
    (V : PhaseL2 →L[ℂ] PhaseL2) (hV : Preserves M V)
    (b ε : ℝ) (hε : 0 < ε)
    (herr : multiplierSeminorm phaseCircleS phaseConcreteFourierZero (V-phaseRecoveredOp n k) ≤ b)
    (hbudget : (n : ℝ)*b^2 ≤ ε^2) :
    let F := phaseMatrixUnitary A (fun x => (A x)ᴴ) ha hb hL
      (fun x => by simpa only [Matrix.conjTranspose_conjTranspose] using hR x) hR hL
    let w (l : Fin s) := K (F (phaseModeInColumn l 0))
    (∀ l, w l ∈ Wold.wander (ampShift phaseCircleS n) (hilbertCopy M) ∧ ‖w l‖ = 1) →
    ∃ f : PhaseBoundedL2,
      (f.1 =ᵐ[circleHaar] fun x =>
        phaseFrameCocycle A (phaseActualAngle (Fin n) k) (phaseRecoveredWeight n k) x i j) ∧
      (∀ᵐ x ∂circleHaar, ‖f.1 x‖ ≤ 1) ∧
      ∃ P : ℂ[X], dist f (PhaseBoundedL2.evalBounded P) ≤ 2*ε := by
  dsimp only
  intro hw
  let Y := ampShift phaseCircleS n
  let F := phaseMatrixUnitary A (fun x => (A x)ᴴ) ha hb hL
    (fun x => by simpa only [Matrix.conjTranspose_conjTranspose] using hR x) hR hL
  let w (l : Fin s) := K (F (phaseModeInColumn l 0))
  have hi : ∀ f ∈ hilbertCopy M, Y f ∈ hilbertCopy M := fun _ hf => hs _ hf
  let hO := phaseWandering_orbit_orthonormal Y (hilbertCopy M) hi (hw i).1 (hw i).2
  let v := phaseBesselCoordinate (fun z : ℤ => (Y ^ z) (w i)) hO
    (phaseDiagColumn (phaseRecoveredOp n k) (w j))
  have hae : (v : UnitAddCircle → ℂ) =ᵐ[circleHaar] fun x =>
      phaseFrameCocycle A (phaseActualAngle (Fin n) k) (phaseRecoveredWeight n k) x i j :=
    phaseB4_concrete_recovered_entry_ae A ha hb hL hR K C hK k i j hO
  have hv : ∀ᵐ x ∂circleHaar, ‖v x‖ ≤ 1 := by
    filter_upwards [hae] with x h
    rw [h]
    exact phaseUnitary_entry_bound _ (phaseFrameCocycle_unitary A hL hR _ _ (phaseRecoveredWeight_norm n k) x) i j
  let f : PhaseBoundedL2 := ⟨v, memLp_top_of_bound (Lp.memLp v).1 1 hv⟩
  refine ⟨f, hae, hv, ?_⟩
  exact phaseB4_recovered_entry_near circleFourierUnitary_generator circleFourierUnitary_generator_norm
    hs (hw j).1 (hw j).2 (hw i).1 (hw i).2 hV herr hε hbudget

end Shifts
