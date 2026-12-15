import Shifts.ConcreteCircle
import Shifts.PhaseRadialClip

noncomputable section

open scoped Topology
open Set MeasureTheory

namespace Shifts

local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

/-- Scale an approximation globally in the sup norm; unlike pointwise clipping,
a scalar multiple preserves the Laurent polynomial structure. -/
theorem phaseUniformLaurentApprox {f : C(UnitAddCircle, ℂ)} (hf : ‖f‖ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ (fourierSubalgebra (T := (1 : ℝ))), ‖g‖ ≤ 1 ∧ ‖g - f‖ < ε := by
  have hfcl : f ∈ closure ((fourierSubalgebra (T := (1 : ℝ))) : Set C(UnitAddCircle, ℂ)) := by
    change f ∈ ((fourierSubalgebra (T := (1 : ℝ))).topologicalClosure :
      Set C(UnitAddCircle, ℂ))
    rw [fourierSubalgebra_closure_eq_top]
    trivial
  obtain ⟨g, hg, hgf⟩ := Metric.mem_closure_iff.mp hfcl (ε / 2) (by positivity)
  let v : C(UnitAddCircle, ℂ) := ((↑((max 1 ‖g‖)⁻¹ : ℝ) : ℂ)) • g
  have hm : 0 < max (1 : ℝ) ‖g‖ := zero_lt_one.trans_le (le_max_left _ _)
  have gv : ‖v‖ ≤ 1 := by
    dsimp only [v]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hm.le),
      inv_mul_eq_div, div_le_one hm]
    exact le_max_right _ _
  refine ⟨v, ?_, gv, ?_⟩
  · change (((↑((max 1 ‖g‖)⁻¹ : ℝ) : ℂ)) • g) ∈ fourierSubalgebra
    exact (fourierSubalgebra (T := (1 : ℝ))).smul_mem hg _
  · have hd : ‖g - f‖ < ε / 2 := by simpa [dist_eq_norm, norm_sub_rev] using hgf
    by_cases hn : ‖g‖ ≤ 1
    · dsimp only [v]
      rw [max_eq_left hn, inv_one, Complex.ofReal_one, one_smul]
      linarith
    · have hp : 0 < ‖g‖ := zero_lt_one.trans (lt_of_not_ge hn)
      have hi : ‖g‖⁻¹ ≤ 1 := (inv_le_one₀ hp).2 (le_of_lt (lt_of_not_ge hn))
      have hv : ‖v-g‖ = ‖g‖ - 1 := by
        dsimp only [v]
        rw [max_eq_right (le_of_lt (lt_of_not_ge hn))]
        calc
          _ = ‖(↑(‖g‖⁻¹ - (1 : ℝ)) : ℂ) • g‖ := by
            rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
          _ = _ := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hi),
            neg_sub, sub_mul, one_mul, inv_mul_cancel₀ hp.ne']
      have ht : ‖v-f‖ ≤ ‖v-g‖ + ‖g-f‖ := by
        calc
          _ = ‖(v-g) + (g-f)‖ := by rw [sub_add_sub_cancel]
          _ ≤ _ := norm_add_le _ _
      rw [hv] at ht
      have hr := norm_sub_norm_le g f
      linarith


abbrev PhaseL2 := Lp ℂ 2 circleHaar

abbrev phaseContinuousToL2 : C(UnitAddCircle, ℂ) →L[ℂ] PhaseL2 :=
  ContinuousMap.toLp 2 circleHaar ℂ

theorem phaseContinuousToL2_contract (f : C(UnitAddCircle, ℂ)) :
    ‖phaseContinuousToL2 f‖ ≤ ‖f‖ := by
  have hm : ‖(phaseContinuousToL2 : C(UnitAddCircle, ℂ) →L[ℂ] PhaseL2)‖ ≤ 1 := by
    simpa [phaseContinuousToL2, measureUnivNNReal] using
      (ContinuousMap.toLp_norm_le (𝕜 := ℂ) (E := ℂ) (p := 2) circleHaar)
  exact (phaseContinuousToL2.le_opNorm f).trans (by simpa using
    (mul_le_mul_of_nonneg_right hm (norm_nonneg f)))

/-- Bounded Laurent approximation in normalized Haar L2. No Fejér kernel is
needed. Scalar Fejér–Riesz for the remaining defect is a separate issue. -/
theorem phaseBoundedLaurentApproxL2 (f : PhaseL2) (hf : ∀ᵐ x ∂circleHaar, ‖f x‖ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ (fourierSubalgebra (T := (1 : ℝ))), ‖g‖ ≤ 1 ∧ ‖phaseContinuousToL2 g - f‖ < ε := by
  have hd : DenseRange phaseContinuousToL2 :=
    ContinuousMap.toLp_denseRange (E := ℂ) (p := 2) circleHaar ℂ (by norm_num)
  obtain ⟨_, ⟨g, rfl⟩, hg⟩ := Metric.mem_closure_iff.mp (hd f) (ε / 4) (by positivity)
  have hgn : ‖phaseContinuousToL2 g - f‖ < ε/4 := by
    simpa [dist_eq_norm, norm_sub_rev] using hg
  let v : C(UnitAddCircle, ℂ) := ⟨fun x => phaseRadialClip (g x),
    phaseRadialClip_continuous.comp g.continuous⟩
  have hvnorm : ‖v‖ ≤ 1 := (ContinuousMap.norm_le v zero_le_one).2
    (fun x => phaseRadialClip_norm_le (g x))
  have hv : ‖phaseContinuousToL2 v - f‖ ≤ 2 * ‖phaseContinuousToL2 g - f‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hf, Lp.coeFn_sub (phaseContinuousToL2 v) f,
      Lp.coeFn_sub (phaseContinuousToL2 g) f, ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) circleHaar v,
      ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) circleHaar g] with x hfx hvx hgx hv' hg'
    rw [hvx, hgx, Pi.sub_apply, Pi.sub_apply, hv', hg']
    exact phaseRadialClip_error (g x) (f x) hfx
  obtain ⟨u, huL, huB, hu⟩ := phaseUniformLaurentApprox hvnorm (show 0 < ε/2 by positivity)
  refine ⟨u, huL, huB, ?_⟩
  have hc := phaseContinuousToL2_contract (u-v)
  rw [map_sub] at hc
  have ht : ‖phaseContinuousToL2 u - f‖ ≤
      ‖phaseContinuousToL2 u - phaseContinuousToL2 v‖ + ‖phaseContinuousToL2 v - f‖ := by
    calc
      _ = ‖(phaseContinuousToL2 u - phaseContinuousToL2 v) + (phaseContinuousToL2 v - f)‖ := by
        rw [sub_add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
  linarith

end Shifts
