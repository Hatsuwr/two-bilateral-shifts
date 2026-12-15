import Shifts.PhaseB4DetData

noncomputable section
namespace Shifts
open MeasureTheory Matrix Filter Polynomial
open scoped Matrix Topology ComplexConjugate

variable {n s : ℕ}

theorem phaseB4_cocycle_det_formula
    (A : UnitAddCircle → Matrix (Fin s) (Fin s) ℂ) (n k : ℕ) (hn : 0 < n) (x : UnitAddCircle) :
    (phaseFrameCocycle A (phaseActualAngle (Fin n) k) (phaseRecoveredWeight n k) x).det =
      circleCoord x ^ phaseFrameExponent n s k *
        (concretePhaseSource (r := n+1) (by omega)).C k x ^ s *
        conj ((A x).det) * (A (haarRotate (phaseActualAngle (Fin n) k) x)).det := by
  rw [phaseFrameCocycle_det, Fintype.card_fin, phaseRecoveredWeight, mul_pow, ← pow_mul]
  have hr : PhaseFrameFactors.stageRatio (ι := Fin n) k x =
      (concretePhaseSource (r := n+1) (by omega)).C k x := by
    simp only [PhaseFrameFactors.stageRatio, phaseFrameRank, Fintype.card_fin, concretePhaseSource]
  rw [hr]
  rfl

theorem phaseB4_frameEstimates_of_square_frame
    (hn : 0 < n) (M : Submodule ℂ (Fin n → PhaseL2))
    (hs : Preserves M (op phaseCircleS)) {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k)
    (hRecover : ∀ k, ∃ V : PhaseL2 →L[ℂ] PhaseL2, Preserves M V ∧
      multiplierSeminorm phaseCircleS phaseConcreteFourierZero (V - phaseRecoveredOp n k) ≤ ε k)
    (hsched : ∀ᶠ k in atTop, Real.sqrt n * ε k ≤ b2Tolerance (phaseFrameStage n s k).tolerance)
    (A : UnitAddCircle → Matrix (Fin s) (Fin s) ℂ)
    (ha : ∀ i j, AEStronglyMeasurable (fun x => A x i j) circleHaar)
    (hL : ∀ x, (A x)ᴴ * A x = 1)
    (K : PhaseHilbertFamily (Fin s) →ₗᵢ[ℂ] PhaseHilbertFamily (Fin n))
    (C : Matrix (Fin n) (Fin s) ℂ)
    (hK : ∀ f i, K f i = ∑ j, C i j • f j) :
    let hR := fun x => Matrix.mul_eq_one_comm.1 (hL x)
    let hb := fun i j => Complex.continuous_conj.comp_aestronglyMeasurable (ha j i)
    let F := phaseMatrixUnitary A (fun x => (A x)ᴴ) ha hb hL
      (fun x => by simpa only [Matrix.conjTranspose_conjTranspose] using hR x) hR hL
    (∀ l, let w := K (F (phaseModeInColumn l 0))
      w ∈ Wold.wander (ampShift phaseCircleS n) (hilbertCopy M) ∧ ‖w‖ = 1) →
    FrameEstimates (concretePhaseSource (r := n+1) (by omega)) (phaseFrameStage n s) s := by
  dsimp only
  intro hW
  let hR := fun x => Matrix.mul_eq_one_comm.1 (hL x)
  let hb := fun (i j : Fin s) => Complex.continuous_conj.comp_aestronglyMeasurable (ha j i)
  let P := concretePhaseSource (r := n+1) (by omega)
  let U (x : UnitAddCircle) := (A x).det
  let a := phaseActualAngle (Fin n)
  let T0 k := phaseB4_boundedCocycle A ha hL hR n k
  let D k x := (phaseFrameCocycle A (a k) (phaseRecoveredWeight n k) x).det
  let phase k x := circleCoord x ^ phaseFrameExponent n s k
  have hU := phaseB4_frame_det_meas A ha
  have hnU (x : UnitAddCircle) : ‖U x‖ = 1 := phaseDet_norm_of_unitary _ (hL x)
  have hv k : AEStronglyMeasurable (fun x => U (haarRotate (a k) x)) circleHaar :=
    hU.comp_quasiMeasurePreserving (haarRotate_preserves _).quasiMeasurePreserving
  refine ⟨phase, D, U, (fun k x => U (haarRotate (a k) x)), (fun k => PhaseBoundedL2.boundedDet (T0 k)),
    hU, hv, Eventually.of_forall hnU, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun k => Eventually.of_forall fun x => by simp [phase, norm_pow, circleCoord_norm]
  · exact fun k => Eventually.of_forall fun x => phaseB4_cocycle_det_formula A n k hn x
  · apply phaseStage_rotated_det_tendsto (r := phaseFrameRank (Fin n)) (Nat.succ_pos _) U hU
    exact Eventually.of_forall hnU
  · intro k z
    have h := PhaseBoundedL2.boundedDet_metric (T0 k) (phaseFrameExponent n s k) z
    have he : eLpNorm (fun x => D k x - phase k x * z) 2 circleHaar =
        eLpNorm (fun x => (Matrix.of fun i j => (T0 k i j).1 x).det - phase k x * z) 2 circleHaar := by
      apply eLpNorm_congr_ae
      filter_upwards [PhaseBoundedL2.boundedDet_ae (T0 k), phaseB4_boundedCocycle_det_ae A ha hL hR n k]
        with x hx hx'
      change D k x - phase k x*z = (Matrix.of fun i j => (T0 k i j).1 x).det - phase k x*z
      rw [← hx, hx']
    rw [he]
    exact h.le
  · filter_upwards [hsched] with k hk
    have ho := phaseB4_boundedCocycle_orbit A ha hL hR n k
    have hopen : 0 < b2Tolerance (phaseFrameStage n s k).tolerance :=
      b2Tolerance_pos (phaseFrameStage n s k).tolerance_pos
    have hn0 : (0 : ℝ) ≤ n := by positivity
    have hsq := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (hε k).le) hk 2
    rw [mul_pow, Real.sq_sqrt hn0] at hsq
    obtain ⟨V,hV,herr⟩ := hRecover k
    apply PhaseBoundedL2.determinantStage_entries_at_zero _ _ (T0 k) ho
    · intro i j
      filter_upwards [phaseB4_boundedCocycle_ae A ha hL hR n k i j] with x hx
      change ‖(phaseB4_boundedCocycle A ha hL hR n k i j).1 x‖ ≤ 1
      rw [hx]
      exact phaseUnitary_entry_bound _ (phaseFrameCocycle_unitary A hL hR _ _ (phaseRecoveredWeight_norm n k) x) i j
    · intro i j
      obtain ⟨f,hf,_,Q,hQ⟩ := phaseB4_concrete_entry_approx A ha hb hL hR K C hK k i j M hs V hV
        (ε k) (b2Tolerance (phaseFrameStage n s k).tolerance) hopen herr hsq hW
      have heq : f = T0 k i j := Subtype.ext (Lp.ext
        (hf.trans (phaseB4_boundedCocycle_ae A ha hL hR n k i j).symm))
      exact ⟨Q, heq ▸ hQ⟩

end Shifts
