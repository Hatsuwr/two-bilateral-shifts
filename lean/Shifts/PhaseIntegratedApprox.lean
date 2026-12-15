import Shifts.PhaseStrictMatrixApprox
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section

namespace Shifts
open MeasureTheory Matrix
open scoped Matrix ENNReal

local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

theorem phaseL2_integral_sq (g : PhaseL2) : (∫ x, ‖g x‖^2 ∂circleHaar) = ‖g‖^2 := by
  have hnon : 0 ≤ ∫ x, ‖g x‖^2 ∂circleHaar := integral_nonneg (fun _ => sq_nonneg _)
  have h := (Lp.memLp g).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
  rw [Lp.norm_def, h]
  norm_num [Real.rpow_two, ENNReal.toReal_ofReal (Real.rpow_nonneg hnon _), ← Real.sqrt_eq_rpow,
    Real.sq_sqrt hnon]

theorem phaseL2_integral_le (g : PhaseL2) : (∫ x, ‖g x‖ ∂circleHaar) ≤ ‖g‖ := by
  have h1 : MemLp g 1 circleHaar := (Lp.memLp g).mono_exponent (by norm_num)
  have h := eLpNorm_le_eLpNorm_of_exponent_le (μ := circleHaar) (p := 1) (q := 2)
    (by norm_num) (Lp.aestronglyMeasurable g)
  have he := h1.eLpNorm_eq_integral_rpow_norm one_ne_zero ENNReal.one_ne_top
  rw [he] at h
  have ht := ENNReal.toReal_mono (Lp.memLp g).eLpNorm_ne_top h
  simpa [Lp.norm_def, ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)] using ht

/-- Integrated squared Hilbert–Schmidt error for a root-valued target in Haar L². -/
theorem phaseLaurent_integrated_matrix_approx {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : PhaseL2) (hf : ∀ᵐ x ∂circleHaar, ‖f x‖ = 1 ∧ f x ^ (Fintype.card ι + 1) = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : Matrix (Option ι) (Option ι) PhaseLaurent,
      (∀ x, PhaseDetOneUnitary ((phaseLaurentEval x).mapMatrix M)) ∧
      Integrable (fun x => phaseHS2 ((phaseLaurentEval x).mapMatrix M - f x • 1)) circleHaar ∧
      (∫ x, phaseHS2 ((phaseLaurentEval x).mapMatrix M - f x • 1) ∂circleHaar) ≤
        2 * (Fintype.card ι : ℝ)^2 * (ε^2 + 2*ε) := by
  obtain ⟨p, hp, hclose⟩ := phaseStrictLaurentApproxL2 f
    (hf.mono fun _ hx => hx.1.le) hε
  obtain ⟨M, hMu, hMb⟩ := phaseLaurent_matrix_factor (ι := ι) p hp
  refine ⟨M, hMu, ?_⟩
  let g : PhaseL2 := phaseContinuousToL2 p - f
  let c : ℝ := 2 * (Fintype.card ι : ℝ)^2
  have h1 : MemLp g 1 circleHaar := (Lp.memLp g).mono_exponent (by norm_num)
  have hi₁ : Integrable (fun x => ‖g x‖) circleHaar := (memLp_one_iff_integrable.mp h1).norm
  have hi₂ : Integrable (fun x => ‖g x‖^2) circleHaar :=
    (Lp.memLp g).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hi : Integrable (fun x => c * (‖g x‖^2 + 2*‖g x‖)) circleHaar :=
    (hi₂.add (hi₁.const_mul 2)).const_mul c
  have hcg : phaseContinuousToL2 p =ᵐ[circleHaar] (fun x => phaseLaurentEval x p) :=
    ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) circleHaar (p : C(UnitAddCircle, ℂ))
  have hAE : ∀ᵐ x ∂circleHaar, phaseHS2 ((phaseLaurentEval x).mapMatrix M - f x • 1) ≤
      c * (‖g x‖^2 + 2*‖g x‖) := by
    filter_upwards [hf, Lp.coeFn_sub (phaseContinuousToL2 p) f, hcg] with x hx hg hpv
    let z : Circle := ⟨f x, mem_sphere_zero_iff_norm.mpr hx.1⟩
    have hz : z ^ (Fintype.card ι + 1) = 1 := by
      apply (Subtype.coe_injective : Function.Injective Circle.coeHom)
      change Circle.coeHom (z ^ (Fintype.card ι + 1)) = Circle.coeHom 1
      rw [map_pow, map_one]
      exact hx.2
    change g x = phaseContinuousToL2 p x - f x at hg
    change phaseHS2 ((phaseLaurentEval x).mapMatrix M - f x • 1) ≤ c * (‖g x‖^2 + 2*‖g x‖)
    rw [hg, hpv]
    exact hMb x z hz
  have hnon (x : UnitAddCircle) :
      0 ≤ phaseHS2 ((phaseLaurentEval x).mapMatrix M - f x • 1) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hme : AEStronglyMeasurable (fun x => phaseHS2
      ((phaseLaurentEval x).mapMatrix M - f x • 1)) circleHaar := by
    unfold phaseHS2
    refine Finset.aestronglyMeasurable_sum _ fun i _ =>
      Finset.aestronglyMeasurable_sum _ fun j _ => ?_
    have hcont : Continuous (fun x : UnitAddCircle => ((M i j : PhaseLaurent) : C(UnitAddCircle, ℂ)) x) :=
      ((M i j : PhaseLaurent) : C(UnitAddCircle, ℂ)).continuous
    have hf' := (Lp.aestronglyMeasurable f).mul
      (aestronglyMeasurable_const (b := (1 : Matrix (Option ι) (Option ι) ℂ) i j))
    exact ((hcont.measurable.aestronglyMeasurable.sub hf').norm).pow 2
  have hInt := hi.mono' hme (hAE.mono fun x hx => by rwa [Real.norm_eq_abs, abs_of_nonneg (hnon x)])
  refine ⟨hInt, (integral_mono_ae hInt hi hAE).trans ?_⟩
  rw [integral_const_mul, integral_add hi₂ (hi₁.const_mul 2), integral_const_mul,
    phaseL2_integral_sq]
  apply mul_le_mul_of_nonneg_left _ (by dsimp [c]; positivity)
  have hgn : ‖g‖ < ε := hclose
  have hsq := pow_le_pow_left₀ (norm_nonneg g) hgn.le 2
  linarith [phaseL2_integral_le g]


/-- Applied to the concrete step used by B1, in its exact ambient dimension.
Any requested integrated squared Hilbert–Schmidt error is attainable. -/
theorem phase_approximate_actual_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    (j : ℕ) {η : ℝ} (hη : 0 < η) :
    let r := Fintype.card ι + 1
    let ξ := concretePhaseRoot r
    let hξ := concretePhaseRoot_pow (r := r) (Nat.succ_ne_zero _)
    let ψ := fun x => (phaseStepStage r ξ hξ j x : ℂ)
    ∃ M : Matrix (Option ι) (Option ι) PhaseLaurent,
      (∀ x, PhaseDetOneUnitary ((phaseLaurentEval x).mapMatrix M)) ∧
      Integrable (fun x => phaseHS2 ((phaseLaurentEval x).mapMatrix M - ψ x • 1)) circleHaar ∧
      (∫ x, phaseHS2 ((phaseLaurentEval x).mapMatrix M - ψ x • 1) ∂circleHaar) < η := by
  dsimp only
  let r := Fintype.card ι + 1
  let ξ := concretePhaseRoot r
  have hξ := concretePhaseRoot_pow (r := r) (Nat.succ_ne_zero _)
  let ψ := fun x => (phaseStepStage r ξ hξ j x : ℂ)
  have hp : MemLp ψ 2 circleHaar := MemLp.of_bound
    (phaseStep_measurable _ ξ _).aestronglyMeasurable 1
    (Filter.Eventually.of_forall (fun x => (Circle.norm_coe (phaseStepStage r ξ hξ j x)).le))
  have hψ (x : UnitAddCircle) : ‖ψ x‖ = 1 ∧ ψ x ^ r = 1 := by
    refine ⟨Circle.norm_coe _, ?_⟩
    have hh : phaseStepStage r ξ hξ j x ^ r = 1 := by
      induction x using QuotientAddGroup.induction_on
      rename_i x
      change (ξ ^ (⌊(phaseGridSize r j : ℝ) * x⌋ : ℤ)) ^ r = 1
      rw [← zpow_natCast, ← zpow_mul, zpow_mul', zpow_natCast, hξ, one_zpow]
    change Circle.coeHom (phaseStepStage r ξ hξ j x) ^ r = 1
    rw [← map_pow, hh, map_one]
  let f := hp.toLp ψ
  have hfp : f =ᵐ[circleHaar] ψ := hp.coeFn_toLp
  have hf : ∀ᵐ x ∂circleHaar, ‖f x‖ = 1 ∧ f x ^ r = 1 :=
    hfp.mono fun x hx => by rw [hx]; exact hψ x
  let c : ℝ := 2 * (Fintype.card ι : ℝ)^2
  let ε : ℝ := min 1 (η / (3*c + 1))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hden : 0 < 3*c+1 := by linarith
  have he : 0 < ε := lt_min zero_lt_one (div_pos hη hden)
  have he₁ : ε ≤ 1 := min_le_left _ _
  have heη : ε * (3*c+1) ≤ η := (le_div_iff₀ hden).mp (min_le_right _ _)
  have herr : c * (ε^2 + 2*ε) < η := by
    have hesq : ε^2 ≤ ε := by nlinarith [mul_nonneg he.le (sub_nonneg.mpr he₁)]
    have hh := mul_le_mul_of_nonneg_left (add_le_add_right hesq (2*ε)) hc
    nlinarith
  obtain ⟨M, hMu, hMi, hMb⟩ := phaseLaurent_integrated_matrix_approx (ι := ι) f hf he
  have hTarget : (fun x => phaseHS2 ((phaseLaurentEval x).mapMatrix M - f x • 1)) =ᵐ[circleHaar]
      (fun x => phaseHS2 ((phaseLaurentEval x).mapMatrix M - ψ x • 1)) := by
    exact hfp.mono (fun x hx => by simp only [hx])
  have hMb' := hMb.trans_lt herr
  rw [integral_congr_ae hTarget] at hMb'
  exact ⟨M, hMu, hMi.congr hTarget, hMb'⟩

end Shifts
