import Shifts.PhaseHardyAnalyticDensity
import Shifts.Wandering

noncomputable section
namespace Shifts
open Polynomial
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Once a coordinate extracts the signed wandering coefficients,
forward invariance forces its values on M into scalar H². -/
theorem phaseHardy_of_wandering_coordinate
    (Y : E ≃ₗᵢ[ℂ] E) (M : Submodule ℂ E) (hi : ∀ x ∈ M, Y x ∈ M)
    {w : E} (hw : w ∈ Wold.wander Y M)
    (L : E → PhaseL2)
    (hL : ∀ k v, ⟪circleFourierBasis k, L v⟫_ℂ = ⟪(Y^k) w, v⟫_ℂ)
    {v : E} (hv : v ∈ M) : L v ∈ haarHardyLevel 0 := by
  intro k hk
  rw [hL]
  have h := Wold.inner_translate_zero_of_lt Y M hi hw hv hk
  simpa [zpow_zero] using h

/-- Convert the recovered-operator error in a contractive wandering
coordinate directly into the polynomial-distance hypothesis of B2. -/
theorem phaseWandering_coordinate_analytic_near
    (Y : E ≃ₗᵢ[ℂ] E) (M : Submodule ℂ E) (hi : ∀ x ∈ M, Y x ∈ M)
    {w : E} (hw : w ∈ Wold.wander Y M) (L : E → PhaseL2)
    (hL : ∀ k v, ⟪circleFourierBasis k, L v⟫_ℂ = ⟪(Y^k) w, v⟫_ℂ)
    (hlip : LipschitzWith 1 L) {v u : E} (hu : u ∈ M) {ε : ℝ} (hε : 0 < ε)
    (hvu : dist v u ≤ ε) :
    ∃ P : ℂ[X], dist (L v) (phaseAnalyticEvalLp P) ≤ 2*ε := by
  apply phaseB2_near_analytic_of_near_hardy (L v) (L u)
    (phaseHardy_of_wandering_coordinate Y M hi hw L hL hu) hε
  have h := hlip.dist_le_mul v u
  simpa only [NNReal.coe_one, one_mul] using h.trans (by simpa using hvu)

end Shifts
