import Shifts.A2PackedTower
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000
namespace Shifts.A2AdaptiveMotionScale
open Shifts.A2PackedStage Shifts.A2PackedTower Shifts.A2ConcreteStage

variable {r : ℕ} {s : Packed r} {γ : ℝ}

def scale (t : Shrinks s.stage γ) (ε : ℝ) : ℝ :=
  ε / (1 + Real.sqrt r * ‖t.U‖ + Real.sqrt r * ‖t.V‖)

theorem scale_pos (t : Shrinks s.stage γ) {ε : ℝ} (hε : 0 < ε) : 0 < scale t ε := by
  unfold scale
  exact div_pos hε (by positivity)

theorem scale_controls (t : Shrinks s.stage γ) {ε : ℝ} (hε : 0 ≤ ε) :
    scale t ε * (Real.sqrt r * ‖t.U‖) ≤ ε ∧
    scale t ε * (Real.sqrt r * ‖t.V‖) ≤ ε := by
  let a := Real.sqrt r * ‖t.U‖
  let b := Real.sqrt r * ‖t.V‖
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hd : 0 < 1+a+b := by linarith
  change ε / (1+a+b) * a ≤ ε ∧ ε / (1+a+b) * b ≤ ε
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ hd]
    exact mul_le_mul_of_nonneg_left (by linarith) hε
  · rw [div_mul_eq_mul_div, div_le_iff₀ hd]
    exact mul_le_mul_of_nonneg_left (by linarith) hε

/-- The positive scale is chosen only after the same shrink package used
by the successor. These are bounds for the chosen-frame projection
estimates, not movement of a whole complementary subspace. -/
def params (s : Packed r) (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    StepParameters where
  gamma := γ
  gamma_pos := hγ
  gamma_le := hγ1
  scale := ((scale (Classical.choice (shrinks_nonempty s.stage γ hγ hγ1)) ε : ℝ) : ℂ)
  scale_ne := by
    exact_mod_cast (scale_pos _ hε).ne'

theorem params_same_shrinks (s : Packed r) (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    let p := params s γ hγ hγ1 ε hε
    let t := chosen s p
    ‖p.scale‖ * (Real.sqrt r * ‖t.U‖) ≤ ε ∧
      ‖p.scale‖ * (Real.sqrt r * ‖t.V‖) ≤ ε := by
  dsimp only
  let t := Classical.choice (shrinks_nonempty s.stage γ hγ hγ1)
  change ‖(scale t ε : ℂ)‖ * (Real.sqrt r * ‖t.U‖) ≤ ε ∧
    ‖(scale t ε : ℂ)‖ * (Real.sqrt r * ‖t.V‖) ≤ ε
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (scale_pos t hε).le]
  exact scale_controls t hε.le

end Shifts.A2AdaptiveMotionScale

#print axioms Shifts.A2AdaptiveMotionScale.scale_pos
#print axioms Shifts.A2AdaptiveMotionScale.scale_controls
#print axioms Shifts.A2AdaptiveMotionScale.params_same_shrinks
