import A2A3ChosenStageMotion
import Shifts.A2ActualAmbientExhaustion
import Shifts.A3TerminalFrames

noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 180000
namespace Shifts.A2A3MotionPaths
open Shifts.A2PackedStage Shifts.A2PackedTower Shifts.A2ConcreteStage
open Shifts.A2InvariantFamily Shifts.A2ActualDiagonal Shifts.A2InstalledDiagonal
open Shifts.A2ActualLeftPath Shifts.A2ActualAmbientExhaustion Shifts.A2A3ChosenStageMotion
open scoped InnerProductSpace

universe u
variable {r : ℕ} (s : Packed.{u} r) (policy : ℕ → Packed.{u} r → StepParameters)
local notation "K" => (fun n => Packed.H (stage s policy n))
local notation "G" => (fun n => Stage.D (Packed.stage (stage s policy n)))
local notation "p" => (fun n => policy n (stage s policy n))

def left (d : s.stage.D) : ∀ j, G j
  | 0 => d
  | j+1 => moveLeft (stage s policy j) (p j) (left d j)

def right (e : s.stage.Dᗮ) : ∀ j, (G j)ᗮ
  | 0 => e
  | j+1 => moveRight (stage s policy j) (p j) (right e j)

theorem left_norm (d : s.stage.D) (j : ℕ) : ‖left s policy d j‖ ≤ ‖d‖ := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    let x := left s policy d j
    let old := stage s policy j
    let pp := p j
    have hI : ‖carry old pp x‖ = ‖x‖ :=
      (tupleIso (r := r) (Shifts.A2PackedStage.inclusion old (chosen old pp) pp.scale
        Shifts.A2ActualTerminalLeaves.coeff Shifts.A2ActualTerminalLeaves.coeff_ok)).norm_map x
    exact (A3DescendantEnergy.terminal_projection_norm_le _ (carry old pp x)).trans (hI.le.trans ih)

theorem right_norm (e : s.stage.Dᗮ) (j : ℕ) : ‖right s policy e j‖ ≤ ‖e‖ := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    let x := right s policy e j
    let old := stage s policy j
    let pp := p j
    have hI : ‖carry old pp x‖ = ‖x‖ :=
      (tupleIso (r := r) (Shifts.A2PackedStage.inclusion old (chosen old pp) pp.scale
        Shifts.A2ActualTerminalLeaves.coeff Shifts.A2ActualTerminalLeaves.coeff_ok)).norm_map x
    exact (A3DescendantEnergy.terminal_projection_norm_le _ (carry old pp x)).trans (hI.le.trans ih)

def ambientTuple (j : ℕ) := tupleIso (r := r) (place s policy j)

theorem ambientTuple_step (j : ℕ) (z : Tuples r (K j)) :
    ambientTuple s policy (j+1) (carry (stage s policy j) (p j) z) =
      ambientTuple s policy j z := by
  apply (WithLp.equiv 2 _).injective
  funext i
  exact Shifts.A2AmbientCoordinates.ambient_step _ j (z i)

theorem ambient_motion
    (d : s.stage.D) (e : s.stage.Dᗮ) (ε : ℕ → ℝ) (hε : ∀ j, 0 ≤ ε j)
    (hU : ∀ j, ‖(p j).scale‖ * (Real.sqrt r * ‖(chosen (stage s policy j) (p j)).U‖) ≤ ε j)
    (hV : ∀ j, ‖(p j).scale‖ * (Real.sqrt r * ‖(chosen (stage s policy j) (p j)).V‖) ≤ ε j)
    (j : ℕ) :
    dist (ambientTuple s policy j (left s policy d j))
      (ambientTuple s policy (j+1) (left s policy d (j+1))) ≤ ε j * ‖d‖ ∧
    dist (ambientTuple s policy j (right s policy e j))
      (ambientTuple s policy (j+1) (right s policy e (j+1))) ≤ ε j * ‖e‖ := by
  obtain ⟨hd,he⟩ := pair_motion (stage s policy j) (p j) (ε j) (hU j) (hV j)
    (left s policy d j) (right s policy e j)
  constructor
  · rw [← ambientTuple_step s policy j (left s policy d j)]
    rw [(ambientTuple s policy (j+1)).isometry.dist_eq, dist_eq_norm]
    exact hd.trans (mul_le_mul_of_nonneg_left (left_norm s policy d j) (hε j))
  · rw [← ambientTuple_step s policy j (right s policy e j)]
    rw [(ambientTuple s policy (j+1)).isometry.dist_eq, dist_eq_norm]
    exact he.trans (mul_le_mul_of_nonneg_left (right_norm s policy e j) (hε j))

end Shifts.A2A3MotionPaths

#print axioms Shifts.A2A3MotionPaths.left_norm
#print axioms Shifts.A2A3MotionPaths.right_norm
#print axioms Shifts.A2A3MotionPaths.ambient_motion
