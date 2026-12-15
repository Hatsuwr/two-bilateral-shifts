import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-! Continuous-test separation. Tern #11096 with Flint’s fixes #11098. -/
namespace Shifts.B4

open Filter MeasureTheory
open scoped ENNReal BoundedContinuousFunction

theorem ae_zero_of_integral_boundedContinuous_mul
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [HasOuterApproxClosed X]
    {μ : Measure X} {u : X → ℝ} (hu : Integrable u μ)
    (h : ∀ φ : X →ᵇ ℝ, ∫ x, u x * φ x ∂μ = 0) :
    u =ᵐ[μ] 0 := by
  let p : X → ℝ := fun x => max (u x) 0
  let n : X → ℝ := fun x => max (-u x) 0
  let dp : X → ℝ≥0∞ := fun x => ENNReal.ofReal (p x)
  let dn : X → ℝ≥0∞ := fun x => ENNReal.ofReal (n x)
  have hp : Integrable p μ := hu.pos_part
  have hn : Integrable n μ := hu.neg_part
  have hp0 (x : X) : 0 ≤ p x := le_max_right _ _
  have hn0 (x : X) : 0 ≤ n x := le_max_right _ _
  have hdp : AEMeasurable dp μ :=
    hp.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hdn : AEMeasurable dn μ :=
    hn.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  let νp : FiniteMeasure X :=
    ⟨μ.withDensity dp, isFiniteMeasure_withDensity_ofReal hp.2⟩
  let νn : FiniteMeasure X :=
    ⟨μ.withDensity dn, isFiniteMeasure_withDensity_ofReal hn.2⟩
  have pair_integrable {v : X → ℝ} (hv : Integrable v μ)
      (φ : X →ᵇ ℝ) : Integrable (fun x => v x * φ x) μ := by
    refine (hv.norm.mul_const ‖φ‖).mono'
      (hv.aestronglyMeasurable.mul φ.continuous.measurable.aestronglyMeasurable)
      (Eventually.of_forall ?_)
    intro x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm x) (norm_nonneg _)
  have heq : νp = νn := by
    apply FiniteMeasure.ext_of_forall_integral_eq
    intro φ
    change (∫ x, φ x ∂μ.withDensity dp) = ∫ x, φ x ∂μ.withDensity dn
    rw [integral_withDensity_eq_integral_toReal_smul₀ hdp
          (Eventually.of_forall fun x => ENNReal.ofReal_lt_top),
        integral_withDensity_eq_integral_toReal_smul₀ hdn
          (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
    simp only [dp, dn, ENNReal.toReal_ofReal (hp0 _),
      ENNReal.toReal_ofReal (hn0 _), smul_eq_mul]
    apply sub_eq_zero.mp
    rw [← integral_sub (pair_integrable hp φ) (pair_integrable hn φ)]
    convert h φ using 1
    congr 1
    funext x
    rw [← sub_mul]
    change (max (u x) 0 - max (-u x) 0) * φ x = u x * φ x
    by_cases hx : 0 ≤ u x
    · simp [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
    · have hx' : u x ≤ 0 := le_of_not_ge hx
      simp [max_eq_right hx', max_eq_left (neg_nonneg.mpr hx')]
  have hm : μ.withDensity dp = μ.withDensity dn :=
    congrArg FiniteMeasure.toMeasure heq
  have hn_sign : ∀ᵐ x ∂μ.withDensity dn, u x ≤ 0 :=
    (ae_withDensity_iff' hdn).mpr <| Eventually.of_forall fun x hx => by
      by_cases hh : u x ≤ 0
      · exact hh
      · exact (hx (ENNReal.ofReal_eq_zero.mpr
          (max_le (by linarith [lt_of_not_ge hh]) le_rfl))).elim
  have hp_sign : ∀ᵐ x ∂μ.withDensity dp, 0 ≤ u x :=
    (ae_withDensity_iff' hdp).mpr <| Eventually.of_forall fun x hx => by
      by_cases hh : 0 ≤ u x
      · exact hh
      · exact (hx (ENNReal.ofReal_eq_zero.mpr
          (max_le (le_of_lt (lt_of_not_ge hh)) le_rfl))).elim
  rw [← hm] at hn_sign
  rw [hm] at hp_sign
  filter_upwards [(ae_withDensity_iff' hdp).mp hn_sign,
    (ae_withDensity_iff' hdn).mp hp_sign] with x hle hge
  change u x = 0
  apply le_antisymm
  · by_cases hh : u x ≤ 0
    · exact hh
    · exact hle (ne_of_gt (ENNReal.ofReal_pos.mpr
        ((lt_of_not_ge hh).trans_le (le_max_left _ _))))
  · by_cases hh : 0 ≤ u x
    · exact hh
    · exact hge (ne_of_gt (ENNReal.ofReal_pos.mpr
        ((neg_pos.mpr (lt_of_not_ge hh)).trans_le (le_max_left _ _))))

theorem ae_zero_of_integral_continuous_mul_complex
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [HasOuterApproxClosed X]
    {μ : Measure X} {u : X → ℂ} (hu : Integrable u μ)
    (h : ∀ φ : C(X, ℂ), ∫ x, φ x * u x ∂μ = 0) :
    u =ᵐ[μ] 0 := by
  have hparts (φ : X →ᵇ ℝ) :
      (∫ x, (u x).re * φ x ∂μ) = 0 ∧ (∫ x, (u x).im * φ x ∂μ) = 0 := by
    let ψ : C(X, ℂ) := ⟨fun x => (φ x : ℂ),
      Complex.continuous_ofReal.comp φ.continuous⟩
    have hp : Integrable (fun x => ψ x * u x) μ := by
      apply hu.bdd_mul' ψ.continuous.aestronglyMeasurable
      exact Eventually.of_forall fun x => by
        change ‖(φ x : ℂ)‖ ≤ ‖φ‖
        rw [Complex.norm_real]
        exact φ.norm_coe_le_norm x
    have hre := Complex.reCLM.integral_comp_comm hp
    have him := Complex.imCLM.integral_comp_comm hp
    rw [h ψ] at hre him
    exact ⟨by simpa [ψ, Complex.mul_re, mul_comm] using hre,
      by simpa [ψ, Complex.mul_im, mul_comm] using him⟩
  have hre := ae_zero_of_integral_boundedContinuous_mul
    (u := fun x => (u x).re) hu.re (fun φ => (hparts φ).1)
  have him := ae_zero_of_integral_boundedContinuous_mul
    (u := fun x => (u x).im) hu.im (fun φ => (hparts φ).2)
  filter_upwards [hre, him] with x hx hy
  exact Complex.ext hx hy


end Shifts.B4
