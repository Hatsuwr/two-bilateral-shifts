import Shifts.PhaseIntegratedApprox

noncomputable section

namespace Shifts
open MeasureTheory Set Function Polynomial
open scoped Matrix

local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

def phaseDilate (b : ℕ) (x : UnitAddCircle) : UnitAddCircle := b • x

theorem phaseDilate_continuous (b : ℕ) : Continuous (phaseDilate b) := by
  induction b with
  | zero =>
    change Continuous (fun x : UnitAddCircle => (0 : ℕ) • x)
    simp only [zero_nsmul]; exact continuous_const
  | succ b ih =>
    change Continuous (fun x : UnitAddCircle => (b+1) • x)
    simp only [succ_nsmul]
    exact ih.add continuous_id

theorem phaseDilate_surjective {b : ℕ} (hb : b ≠ 0) : Surjective (phaseDilate b) := by
  intro x
  induction x using QuotientAddGroup.induction_on
  rename_i x
  refine ⟨((x / (b : ℝ) : ℝ) : UnitAddCircle), ?_⟩
  rw [phaseDilate, ← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀]
  exact_mod_cast hb

theorem phaseDilate_measurePreserving {b : ℕ} (hb : b ≠ 0) :
    MeasurePreserving (phaseDilate b) circleHaar circleHaar := by
  have hcont := phaseDilate_continuous b
  haveI : IsProbabilityMeasure ((circleHaar).map (phaseDilate b)) :=
    isProbabilityMeasure_map hcont.measurable.aemeasurable
  let φ : UnitAddCircle →+ UnitAddCircle := nsmulAddMonoidHom b
  haveI : (circleHaar.map (phaseDilate b)).IsAddHaarMeasure :=
    Measure.isAddHaarMeasure_map_of_isFiniteMeasure circleHaar φ hcont (phaseDilate_surjective hb)
  exact ⟨hcont.measurable, ((Measure.addHaarMeasure_eq_iff ⊤ _).2 (by simp)).symm⟩

theorem phaseDilate_integral {b : ℕ} (hb : b ≠ 0) {f : UnitAddCircle → ℝ}
    (hf : AEStronglyMeasurable f circleHaar) :
    (∫ x, f (phaseDilate b x) ∂circleHaar) = ∫ x, f x ∂circleHaar := by
  have h := phaseDilate_measurePreserving hb
  have hm : AEStronglyMeasurable f (Measure.map (phaseDilate b) circleHaar) := by
    rw [h.map_eq]; exact hf
  simpa only [h.map_eq] using (integral_map h.measurable.aemeasurable hm).symm

theorem phaseDilate_fourier (b : ℕ) (n : ℤ) (x : UnitAddCircle) :
    fourier n (phaseDilate b x) = fourier (n * (b : ℤ)) x := by
  simp only [phaseDilate, fourier_apply, ← natCast_zsmul, mul_zsmul]

theorem phaseDilate_step (r b : ℕ) (ξ : Circle) (hξ : ξ ^ r = 1) (x : UnitAddCircle) :
    phaseStep r ξ hξ (phaseDilate b x) =
      phaseStep (r*b) ξ (by simp [pow_mul, hξ]) x := by
  induction x using QuotientAddGroup.induction_on
  rename_i x
  rw [phaseDilate, ← AddCircle.coe_nsmul, nsmul_eq_mul]
  change ξ ^ ⌊(r : ℝ) * ((b : ℝ) * x)⌋ = ξ ^ ⌊((r*b : ℕ) : ℝ) * x⌋
  push_cast
  rw [mul_assoc]


def phaseDilateMap (b : ℕ) : C(UnitAddCircle, ℂ) →⋆ₐ[ℂ] C(UnitAddCircle, ℂ) :=
  ContinuousMap.compStarAlgHom' ℂ ℂ ⟨phaseDilate b, phaseDilate_continuous b⟩

theorem phaseDilateMap_mem (b : ℕ) (p : PhaseLaurent) :
    phaseDilateMap b (p : C(UnitAddCircle, ℂ)) ∈ fourierSubalgebra := by
  have hp : (p : C(UnitAddCircle, ℂ)) ∈ Submodule.span ℂ (range (fourier (T := (1 : ℝ)))) := by
    rw [← fourierSubalgebra_coe]
    exact p.property
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
  · rintro g ⟨n, rfl⟩
    have h : phaseDilateMap b (fourier n) = fourier (n * (b : ℤ)) := by
      ext x
      exact phaseDilate_fourier b n x
    rw [h]
    exact Algebra.subset_adjoin ⟨_, rfl⟩
  · rw [map_zero]
    exact zero_mem _
  · intro f g _ _ hf hg
    rw [map_add]
    exact add_mem hf hg
  · intro a f _ hf
    rw [map_smul]
    exact (fourierSubalgebra (T := (1 : ℝ))).smul_mem hf a

def phaseDilateLaurent (b : ℕ) (p : PhaseLaurent) : PhaseLaurent :=
  ⟨phaseDilateMap b p, phaseDilateMap_mem b p⟩

@[simp] theorem phaseDilateLaurent_eval (b : ℕ) (p : PhaseLaurent) (x : UnitAddCircle) :
    phaseLaurentEval x (phaseDilateLaurent b p) = phaseLaurentEval (phaseDilate b x) p := rfl

theorem phaseDilateLaurent_matrix_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ℕ) (M : Matrix ι ι PhaseLaurent) (x : UnitAddCircle) :
    (phaseLaurentEval x).mapMatrix (M.map (phaseDilateLaurent b)) =
      (phaseLaurentEval (phaseDilate b x)).mapMatrix M := rfl

end Shifts
