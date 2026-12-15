import A2A3AdaptiveDetectorWitness
import A2A3MotionPaths
import Shifts.A2PackedAmbientExtension

noncomputable section
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 180000
namespace Shifts.A2A3ConfiguredTower
open Shifts.A2PackedStage Shifts.A2PackedTower Shifts.A2ConcreteStage
open Shifts.A2AdaptiveMotionScale Shifts.A2AdaptiveTowerRecursion Shifts.A2A3AdaptiveDetectorWitness
open Shifts.A2A3MotionPaths
open scoped InnerProductSpace
universe u
variable {r : ℕ} (s : Packed.{u} r)
variable (weight : ℝ) (hw : 1 ≤ weight) (ε : ℕ → ℝ) (hε : ∀ j, 0 < ε j)
local notation "Q" => schedule weight hw ε hε
local notation "P" => policy Q s
local notation "K" => (fun n => Packed.H (stage s P n))
local notation "S" => (fun n => Stage.A (Packed.stage (stage s P n)))

theorem actual_margin (j : ℕ) :
    Good (stage s P j) (P j (stage s P j)) (fixedMargin Q s j) := by
  rw [policy_recovers_history]
  exact scheduled_margin_good weight hw ε hε s j

theorem configured_ambient_motion (d : s.stage.D) (e : s.stage.Dᗮ) (j : ℕ) :
    dist (ambientTuple s P j (left s P d j))
      (ambientTuple s P (j+1) (left s P d (j+1))) ≤ ε j * ‖d‖ ∧
    dist (ambientTuple s P j (right s P e j))
      (ambientTuple s P (j+1) (right s P e (j+1))) ≤ ε j * ‖e‖ := by
  apply ambient_motion s P d e ε (fun n => (hε n).le)
  · intro n
    exact (params_same_shrinks (stage s P n) _ _ _ _ (hε n)).1
  · intro n
    exact (params_same_shrinks (stage s P n) _ _ _ _ (hε n)).2

end Shifts.A2A3ConfiguredTower

#print axioms Shifts.A2A3ConfiguredTower.actual_margin
#print axioms Shifts.A2A3ConfiguredTower.configured_ambient_motion
