import Shifts.PhaseB4UnitaryPatch
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

noncomputable section
namespace Shifts
open MeasureTheory Filter
open scoped Topology ENNReal

theorem phaseHaar_comp_eq_pure (a : UnitAddCircle) (f : PhaseL2) :
    Lp.compMeasurePreserving (haarRotate a) (haarRotate_preserves a) f = pureHaarRotation a f := by
  apply Lp.ext
  exact (Lp.coeFn_compMeasurePreserving f (haarRotate_preserves a)).trans (pureHaarRotation_ae a f).symm

theorem phaseHaar_rotation_continuous (f : PhaseL2) :
    Continuous fun a => pureHaarRotation a f := by
  let R : C(UnitAddCircle, C(UnitAddCircle, UnitAddCircle)) :=
    (⟨fun p : UnitAddCircle × UnitAddCircle => p.1 + p.2, continuous_add⟩ :
      C(UnitAddCircle × UnitAddCircle, UnitAddCircle)).curry
  have h : Continuous fun a => Lp.compMeasurePreserving (R a)
      (haarRotate_preserves a) f :=
    continuous_const.compMeasurePreservingLp R.continuous (fun a => haarRotate_preserves a) (by norm_num)
  exact h.congr fun a => phaseHaar_comp_eq_pure a f

theorem phaseHaar_rotation_zero (f : PhaseL2) : pureHaarRotation 0 f = f := by
  apply Lp.ext
  exact (pureHaarRotation_ae 0 f).mono fun x hx => by simpa [haarRotate] using hx

theorem phaseAngle_tendsto_zero {r : ℕ} (hr : 0 < r) :
    Tendsto (phaseStageAngle r) atTop (𝓝 0) := by
  have hq : Tendsto (phasePeriod r) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop b] with k hk
    have hs := phaseScale_ge_index hr k
    have h₂ : 1 ≤ 2*r := by omega
    have h := Nat.mul_le_mul_right (phaseScale r k) h₂
    unfold phasePeriod
    omega
  have hqr : Tendsto (fun k => (phasePeriod r k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hq
  have hi : Tendsto (fun k => (1 : ℝ) / (phasePeriod r k : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero.comp hqr
  exact (AddCircle.continuous_mk' (1 : ℝ)).continuousAt.tendsto.comp hi

theorem phaseStage_rotation_tendsto {r : ℕ} (hr : 0 < r) (f : PhaseL2) :
    Tendsto (fun k => pureHaarRotation (phaseStageAngle r k) f) atTop (𝓝 f) := by
  simpa only [phaseHaar_rotation_zero] using
    (phaseHaar_rotation_continuous f).continuousAt.tendsto.comp (phaseAngle_tendsto_zero hr)


/-- The exact rotated determinant convergence used by FrameEstimates. -/
theorem phaseStage_rotated_det_tendsto {r : ℕ} (hr : 0 < r)
    (u : UnitAddCircle → ℂ) (hu : AEStronglyMeasurable u circleHaar)
    (hn : ∀ᵐ x ∂circleHaar, ‖u x‖ = 1) :
    Tendsto (fun k => eLpNorm (fun x => u (haarRotate (phaseStageAngle r k) x) - u x)
      2 circleHaar) atTop (𝓝 0) := by
  have hu₂ : MemLp u 2 circleHaar := MemLp.of_bound hu 1 (hn.mono fun _ hx => hx.le)
  let f := hu₂.toLp u
  have hf : (f : UnitAddCircle → ℂ) =ᵐ[circleHaar] u := hu₂.coeFn_toLp
  have he (k : ℕ) : eLpNorm (fun x => u (haarRotate (phaseStageAngle r k) x) - u x) 2 circleHaar =
      ENNReal.ofReal ‖pureHaarRotation (phaseStageAngle r k) f - f‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    apply eLpNorm_congr_ae
    let a := phaseStageAngle r k
    filter_upwards [pureHaarRotation_ae a f, (haarRotate_preserves a).quasiMeasurePreserving.tendsto_ae hf,
      hf, Lp.coeFn_sub (pureHaarRotation a f) f] with x hrx hfx hf0 hsub
    rw [hsub, Pi.sub_apply, hrx, hfx, hf0]
  simp_rw [he]
  have h := ((phaseStage_rotation_tendsto hr f).sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => f) atTop (𝓝 f))).norm
  simpa only [sub_self, norm_zero, ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h

end Shifts
