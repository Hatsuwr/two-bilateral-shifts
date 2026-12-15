import Shifts.PhaseFrameDilation

noncomputable section
open MeasureTheory Matrix
open scoped Matrix ComplexConjugate

namespace Shifts

abbrev phaseFrameRank (ι : Type*) [Fintype ι] : ℕ := Fintype.card ι + 1

def phaseFrameStep (r : ℕ) (hr : r ≠ 0) (j : ℕ) (x : UnitAddCircle) : Circle :=
  phaseStepStage r (concretePhaseRoot r) (concretePhaseRoot_pow hr) j x

theorem phaseFrameStep_dilate (r : ℕ) (hr : r ≠ 0) (j : ℕ) (x : UnitAddCircle) :
    phaseFrameStep r hr 0 (phaseDilate (phaseScale r j) x) = phaseFrameStep r hr j x := by
  unfold phaseFrameStep phaseStepStage
  have he : phaseGridSize r 0 = r := by simp [phaseGridSize, phaseScale]
  simp only [he]
  exact phaseDilate_step r (phaseScale r j) (concretePhaseRoot r) (concretePhaseRoot_pow hr) x

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev PhaseFrameMatrix (ι : Type*) := Matrix (Option ι) (Option ι) ℂ

/-- The Laurent factors come from one base step, followed by the exact stage
dilation. The displayed upper errors are squared, integrated HS errors. -/
structure PhaseFrameFactors (ι : Type*) [Fintype ι] [DecidableEq ι] (δ : ℕ → ℝ) where
  base : ℕ → Matrix (Option ι) (Option ι) PhaseLaurent
  unitary : ∀ j x, PhaseDetOneUnitary ((phaseLaurentEval x).mapMatrix (base j))
  base_integrable : ∀ j, Integrable (fun x =>
    phaseHS2 ((phaseLaurentEval x).mapMatrix (base j) -
      (phaseFrameStep (phaseFrameRank ι) (Nat.succ_ne_zero _) 0 x : ℂ) • 1)) circleHaar
  base_error : ∀ j, (∫ x, phaseHS2 ((phaseLaurentEval x).mapMatrix (base j) -
    (phaseFrameStep (phaseFrameRank ι) (Nat.succ_ne_zero _) 0 x : ℂ) • 1) ∂circleHaar) < δ j

namespace PhaseFrameFactors
variable {δ : ℕ → ℝ}

theorem nonempty (hδ : ∀ j, 0 < δ j) : Nonempty (PhaseFrameFactors ι δ) := by
  have h (j : ℕ) := phase_approximate_actual_step (ι := ι) 0 (hδ j)
  choose A hAu hAi hAe using h
  exact ⟨⟨A, hAu, hAi, hAe⟩⟩

def φ (_F : PhaseFrameFactors ι δ) (j : ℕ) (x : UnitAddCircle) : ℂ :=
  phaseFrameStep (phaseFrameRank ι) (Nat.succ_ne_zero _) j x

def B (F : PhaseFrameFactors ι δ) (j : ℕ) (x : UnitAddCircle) : PhaseFrameMatrix ι :=
  (phaseLaurentEval x).mapMatrix ((F.base j).map (phaseDilateLaurent (phaseScale (phaseFrameRank ι) j)))

def H (F : PhaseFrameFactors ι δ) (j : ℕ) (x : UnitAddCircle) : PhaseFrameMatrix ι :=
  conj (F.φ j x) • F.B j x

theorem B_unitary (F : PhaseFrameFactors ι δ) (j : ℕ) (x : UnitAddCircle) :
    PhaseDetOneUnitary (F.B j x) := by
  unfold B
  rw [phaseDilateLaurent_matrix_eval]
  exact F.unitary _ _

theorem φ_norm (F : PhaseFrameFactors ι δ) (j : ℕ) (x : UnitAddCircle) : ‖F.φ j x‖ = 1 :=
  Circle.norm_coe _

theorem φ_pow (F : PhaseFrameFactors ι δ) (j : ℕ) (x : UnitAddCircle) :
    F.φ j x ^ phaseFrameRank ι = 1 := by
  let r := phaseFrameRank ι
  let ξ := concretePhaseRoot r
  have hξ := concretePhaseRoot_pow (r := r) (Nat.succ_ne_zero _)
  have hh : phaseFrameStep r (Nat.succ_ne_zero _) j x ^ r = 1 := by
    induction x using QuotientAddGroup.induction_on
    rename_i x
    change (ξ ^ (⌊(phaseGridSize r j : ℝ) * x⌋ : ℤ)) ^ r = 1
    rw [← zpow_natCast, ← zpow_mul, zpow_mul', zpow_natCast, hξ, one_zpow]
  change Circle.coeHom _ ^ r = 1
  rw [← map_pow, hh, map_one]

theorem H_unitary (F : PhaseFrameFactors ι δ) (j : ℕ) (x : UnitAddCircle) :
    PhaseDetOneUnitary (F.H j x) := by
  have hu := F.B_unitary j x
  have hh := Complex.mul_conj' (F.φ j x)
  rw [F.φ_norm j x] at hh
  have hprod : F.φ j x * conj (F.φ j x) = 1 := by simpa using hh
  have hp := congrArg conj (F.φ_pow j x)
  rw [map_pow, map_one] at hp
  unfold H
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.conjTranspose_smul, Complex.star_def, starRingEnd_self_apply,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hprod, one_smul, hu.1]
  · rw [Matrix.conjTranspose_smul, Complex.star_def, starRingEnd_self_apply,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (conj (F.φ j x)), hprod,
      one_smul, hu.2.1]
  · rw [Matrix.det_smul, Fintype.card_option, ← show phaseFrameRank ι = Fintype.card ι+1 from rfl,
      hp, hu.2.2, mul_one]

theorem H_error_eq (F : PhaseFrameFactors ι δ) (j : ℕ) (x : UnitAddCircle) :
    phaseHS2 (F.H j x - 1) = phaseHS2
      (F.B j x - F.φ j x • 1) := by
  have hp : conj (F.φ j x) * F.φ j x = 1 := by simp [Complex.conj_mul', F.φ_norm]
  have he : F.H j x - 1 = conj (F.φ j x) • (F.B j x - F.φ j x • 1) := by
    simp only [H, smul_sub, smul_smul, hp, one_smul]
  rw [he]
  simp [phaseHS2, Matrix.smul_apply, norm_smul, F.φ_norm]

theorem H_later_invariant (F : PhaseFrameFactors ι δ) {j k : ℕ} (h : j < k) (x : UnitAddCircle) :
    F.H k (haarRotate (phaseStageAngle (phaseFrameRank ι) j) x) = F.H k x := by
  have hh := phaseStageAngle_later_invariant (phaseFrameRank ι) h x
  change phaseDilate _ _ = phaseDilate _ _ at hh
  have hB : F.B k (haarRotate (phaseStageAngle (phaseFrameRank ι) j) x) = F.B k x := by
    simp only [B, phaseDilateLaurent_matrix_eval, hh]
  have hφ : F.φ k (haarRotate (phaseStageAngle (phaseFrameRank ι) j) x) = F.φ k x := by
    unfold φ
    rw [← phaseFrameStep_dilate (phaseFrameRank ι) _ k (haarRotate _ x), hh,
      phaseFrameStep_dilate]
  rw [H, H, hB, hφ]

theorem B_error_as_pullback (F : PhaseFrameFactors ι δ) (j : ℕ) (x : UnitAddCircle) :
    phaseHS2 (F.H j x - 1) =
      phaseHS2 ((phaseLaurentEval (phaseDilate (phaseScale (phaseFrameRank ι) j) x)).mapMatrix (F.base j)
        - F.φ 0 (phaseDilate (phaseScale (phaseFrameRank ι) j) x) • 1) := by
  rw [H_error_eq, B, phaseDilateLaurent_matrix_eval]
  unfold φ
  rw [phaseFrameStep_dilate]

theorem H_error_integrable (F : PhaseFrameFactors ι δ) (j : ℕ) :
    Integrable (fun x => phaseHS2 (F.H j x - 1)) circleHaar := by
  have hh := phaseDilate_measurePreserving (phaseScale_pos (phaseFrameRank ι) j).ne'
  have hb := F.base_integrable j
  have hpre : Integrable (fun x => phaseHS2 ((phaseLaurentEval x).mapMatrix (F.base j)
    - F.φ 0 x • 1)) (Measure.map (phaseDilate (phaseScale (phaseFrameRank ι) j)) circleHaar) := by
    rw [hh.map_eq]
    exact hb
  simpa only [B_error_as_pullback] using hpre.comp_aemeasurable hh.measurable.aemeasurable

theorem H_error (F : PhaseFrameFactors ι δ) (j : ℕ) :
    (∫ x, phaseHS2 (F.H j x - 1) ∂circleHaar) < δ j := by
  simp only [B_error_as_pullback]
  have h := phaseDilate_integral (phaseScale_pos (phaseFrameRank ι) j).ne'
    (F.base_integrable j).aestronglyMeasurable
  exact h.trans_lt (F.base_error j)

end PhaseFrameFactors
end Shifts
