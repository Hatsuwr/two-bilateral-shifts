import Shifts.A2AdaptiveTowerRecursion
import Shifts.A2ActualRightPath
import Shifts.A2ActualTerminalLeaves

noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
namespace Shifts.A2A3ChosenStageMotion
open Shifts.A2PackedStage Shifts.A2PackedTower Shifts.A2ConcreteStage
open Shifts.A2InvariantFamily Shifts.A2ActualDiagonal Shifts.A2InstalledDiagonal Shifts.A2CrossGlue
open Shifts.A2ActualLeftPath Shifts.A2ActualRightPath Shifts.A2AdaptiveMotionScale
open scoped InnerProductSpace

universe u
variable {r : ℕ} (s : Packed.{u} r) (p : StepParameters)
local notation "N" => next s (chosen s p) p.scale
local notation "c" => Shifts.A2ActualTerminalLeaves.coeff

def carry : Tuples r s.H →ₗ[ℂ] Tuples r (Packed.H N) :=
  tupleMap (Shifts.A2PackedStage.inclusion s (chosen s p) p.scale c Shifts.A2ActualTerminalLeaves.coeff_ok).toLinearMap

instance : CompleteSpace (Tuples r (Packed.H N)) := FiniteDimensional.complete ℂ _
instance : CompleteSpace (Stage.D (Packed.stage N)) := FiniteDimensional.complete ℂ _
instance : CompleteSpace (Stage.D (Packed.stage N))ᗮ := FiniteDimensional.complete ℂ _

/-- Only the two selected paths are transported: the successor candidates
are genuine projections into the actual next graph and its perpendicular. -/
def moveLeft (d : s.stage.D) : (Stage.D (Packed.stage N)) :=
  (Stage.D (Packed.stage N)).orthogonalProjection (carry s p d)

def moveRight (e : s.stage.Dᗮ) : (Stage.D (Packed.stage N))ᗮ :=
  (Stage.D (Packed.stage N))ᗮ.orthogonalProjection (carry s p e)

private theorem relative_bound {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (T : B →L[ℂ] B) (x : B) (δ : ℂ) (ε : ℝ)
    (h : ‖δ‖ * (Real.sqrt r * ‖T‖) ≤ ε) :
    ‖c‖ * (Real.sqrt r * (‖δ‖ * ‖T x‖)) ≤ ε * ‖x‖ := by
  have hc := Shifts.A2ActualTerminalLeaves.coeff_ok
  have hc1 : ‖c‖ ≤ 1 := by nlinarith [norm_nonneg c]
  calc
    _ ≤ 1 * (Real.sqrt r * (‖δ‖ * ‖T x‖)) :=
      mul_le_mul_of_nonneg_right hc1 (by positivity)
    _ = (‖δ‖ * Real.sqrt r) * ‖T x‖ := by ring
    _ ≤ (‖δ‖ * Real.sqrt r) * (‖T‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left (T.le_opNorm x) (by positivity)
    _ = (‖δ‖ * (Real.sqrt r * ‖T‖)) * ‖x‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h (norm_nonneg _)

theorem pair_motion (ε : ℝ)
    (hU : ‖p.scale‖ * (Real.sqrt r * ‖(chosen s p).U‖) ≤ ε)
    (hV : ‖p.scale‖ * (Real.sqrt r * ‖(chosen s p).V‖) ≤ ε)
    (d : s.stage.D) (e : s.stage.Dᗮ) :
    ‖carry s p d - (moveLeft s p d : Tuples r (Packed.H N))‖ ≤ ε * ‖d‖ ∧
    ‖carry s p e - (moveRight s p e : Tuples r (Packed.H N))‖ ≤ ε * ‖e‖ := by
  let t := chosen s p
  have hd : (d : Tuples r s.H) ∈ (s.stage.Dᗮ)ᗮ := s.stage.D.le_orthogonal_orthogonal d.property
  have hl := actual_left_projection s.stage.D s.stage.Dᗮ t.U.toLinearMap t.V.toLinearMap p.scale
    c Shifts.A2ActualTerminalLeaves.coeff_ok d hd
  have hr := actual_right_projection s.stage.D s.stage.Dᗮ t.U.toLinearMap t.V.toLinearMap p.scale
    c Shifts.A2ActualTerminalLeaves.coeff_ok e e.property
  exact ⟨hl.trans (relative_bound t.U d _ _ hU),hr.trans (relative_bound t.V e _ _ hV)⟩

theorem configured_motion (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (ε : ℝ) (hε : 0 < ε) (d : s.stage.D) (e : s.stage.Dᗮ) :
    let p := params s γ hγ hγ1 ε hε
    ‖carry s p d - (moveLeft s p d : Tuples r (next s (chosen s p) p.scale).H)‖ ≤ ε * ‖d‖ ∧
    ‖carry s p e - (moveRight s p e : Tuples r (next s (chosen s p) p.scale).H)‖ ≤ ε * ‖e‖ := by
  let p := params s γ hγ hγ1 ε hε
  obtain ⟨hU,hV⟩ := params_same_shrinks s γ hγ hγ1 ε hε
  exact pair_motion s p ε hU hV d e

end Shifts.A2A3ChosenStageMotion

#print axioms Shifts.A2A3ChosenStageMotion.pair_motion
#print axioms Shifts.A2A3ChosenStageMotion.configured_motion
