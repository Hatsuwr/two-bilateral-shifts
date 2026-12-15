import Shifts.PhaseRealMajorant
import Shifts.PhaseExteriorProduct

noncomputable section
namespace Shifts
open Polynomial
open scoped Topology

/-- One direct input for Gemini's concrete bounded-analytic approximation:
an exterior-list polynomial whose square norm is a one-sided approximation
to the required real trigonometric majorant. -/
theorem phaseB2_exterior_majorant (A : ℂ[X]) {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : ℝ) (roots : List ℂ), 0 < c ∧ (∀ a ∈ roots, 1 < ‖a‖) ∧
      ∀ z : ℂ, ‖z‖ = 1 →
        let b := C (c : ℂ) * (roots.map fun a => (1 : ℂ[X]) - C a⁻¹ * X).prod
        max 1 (‖A.eval z‖^2) ≤ ‖b.eval z‖^2 ∧
          ‖b.eval z‖^2 ≤ max 1 (‖A.eval z‖^2) + ε := by
  let f : C(UnitAddCircle, ℝ) :=
    ⟨fun x => max 1 (‖A.eval (circleCoord x)‖^2),
      continuous_const.max ((A.continuous.comp circleCoord.continuous).norm.pow 2)⟩
  obtain ⟨N, P, hN, hP, hp⟩ := phaseRealLaurent_cleared_majorant f hε
  have hpos (z : ℂ) (hz : ‖z‖ = 1) : 0 < (P.eval z / z^N).re := by
    obtain ⟨x, rfl⟩ := phaseCoord_surj_unit z hz
    exact zero_lt_one.trans_le ((le_max_left _ _).trans (hp x).1)
  obtain ⟨c, roots, hc, hr, hnorm⟩ := phaseExteriorFactor_list P hN hP hpos
  refine ⟨c, roots, hc, hr, ?_⟩
  intro z hz
  dsimp only
  rw [hnorm z hz]
  obtain ⟨x, rfl⟩ := phaseCoord_surj_unit z hz
  exact hp x

end Shifts
