import Shifts.PhaseB2IntegralData

noncomputable section
namespace Shifts
open MeasureTheory Polynomial

/-- The exact remaining integral estimate, with the exterior product
expanded so that no unverified module is needed to compile this adapter. -/
def PhaseB2HaarKernel (δ ε : ℝ) : Prop :=
  ∀ (f : UnitAddCircle → ℂ), AEStronglyMeasurable f circleHaar →
    (∀ x, ‖f x‖ ≤ 1) → 0 < δ →
    ∀ (P : ℂ[X]), (∫ x, ‖f x - P.eval (circleCoord x)‖^2 ∂circleHaar) ≤ (2 * ε)^2 →
    ∀ (R : UnitAddCircle → ℝ), Integrable R circleHaar →
    (∀ x, max 1 (‖P.eval (circleCoord x)‖^2) ≤ R x) →
    (∀ x, R x ≤ max 1 (‖P.eval (circleCoord x)‖^2) + ε) →
    ∀ (c : ℝ), 0 < c → ∀ (roots : List ℂ), (∀ a ∈ roots, 1 < ‖a‖) →
    let b := C (c : ℂ) * (roots.map fun a => (1 : ℂ[X]) - C a⁻¹ * X).prod
    (∀ x, ‖b.eval (circleCoord x)‖^2 = R x) →
    (∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ ‖b.eval z‖) →
    ∃ Q : ℂ[X], (∀ z : ℂ, ‖z‖ = 1 → ‖Q.eval z‖ ≤ 1) ∧
      Real.sqrt (∫ x, ‖f x - Q.eval (circleCoord x)‖^2 ∂circleHaar) ≤ δ

theorem phaseB2_approx_from_kernel {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (kernel : PhaseB2HaarKernel δ ε)
    (f : PhaseL2) (hf : ∀ᵐ x ∂circleHaar, ‖f x‖ ≤ 1)
    (P : ℂ[X]) (hP : dist f (phaseAnalyticEvalLp P) ≤ 2 * ε) :
    ∃ Q : ℂ[X], (∀ z : ℂ, ‖z‖ = 1 → ‖Q.eval z‖ ≤ 1) ∧
      (∀ᵐ x ∂circleHaar, ‖phaseAnalyticEvalLp Q x‖ ≤ 1) ∧
      dist f (phaseAnalyticEvalLp Q) ≤ δ := by
  have hsq : (∫ x, ‖phaseRadialClip (f x) - P.eval (circleCoord x)‖^2 ∂circleHaar)
      ≤ (2*ε)^2 := by
    rw [phaseL2_clip_eval_sq f hf P]
    exact pow_le_pow_left₀ dist_nonneg hP _
  obtain ⟨c, roots, hc, hr, hR, hlow, hhigh, hdom⟩ := phaseB2_integral_data P hε
  obtain ⟨Q, hQ, herr⟩ := kernel (fun x => phaseRadialClip (f x)) (phaseL2_clip_aestronglyMeasurable f)
    (fun x => phaseRadialClip_norm_le (f x)) hδ P hsq _ hR hlow hhigh c hc roots hr (fun _ => rfl) hdom
  refine ⟨Q, hQ, (phaseAnalyticEvalLp_ae Q).mono (fun x hx => by rw [hx]; exact hQ _ (circleCoord_norm x)), ?_⟩
  rw [phaseL2_clip_eval_sq f hf Q, Real.sqrt_sq dist_nonneg] at herr
  exact herr

end Shifts
