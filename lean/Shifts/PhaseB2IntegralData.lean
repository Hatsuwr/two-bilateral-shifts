import Shifts.PhaseB2Majorant
import Shifts.PhaseCircleHaarMoments

noncomputable section
namespace Shifts
open MeasureTheory Polynomial
open scoped Topology

theorem phaseB2_integral_data (P : ℂ[X]) {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : ℝ) (roots : List ℂ), 0 < c ∧ (∀ a ∈ roots, 1 < ‖a‖) ∧
      let b := C (c : ℂ) * (roots.map fun a => (1 : ℂ[X]) - C a⁻¹ * X).prod
      let R := fun x : UnitAddCircle => ‖b.eval (circleCoord x)‖^2
      Integrable R circleHaar ∧
      (∀ x, max 1 (‖P.eval (circleCoord x)‖^2) ≤ R x) ∧
      (∀ x, R x ≤ max 1 (‖P.eval (circleCoord x)‖^2) + ε) ∧
      ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ ‖b.eval z‖ := by
  obtain ⟨c, roots, hc, hr, h⟩ := phaseB2_exterior_majorant P hε
  refine ⟨c, roots, hc, hr, ?_⟩
  dsimp only
  let b := C (c : ℂ) * (roots.map fun a => (1 : ℂ[X]) - C a⁻¹ * X).prod
  have hi : Integrable (fun x => ‖b.eval (circleCoord x)‖^2) circleHaar :=
    (((b.continuous.comp circleCoord.continuous).norm).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine ⟨hi, fun x => (h _ (circleCoord_norm x)).1, fun x => (h _ (circleCoord_norm x)).2, ?_⟩
  intro z hz
  have hh := (le_max_right (1 : ℝ) (‖P.eval z‖^2)).trans (h z hz).1
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hh

end Shifts
