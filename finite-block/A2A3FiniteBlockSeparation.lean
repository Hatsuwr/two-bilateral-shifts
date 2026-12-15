import A2A3ConfiguredAmbientTest
import A2A3ConfiguredUpperTest
import Shifts.A2ConcreteInitialWitness

noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 200000
namespace Shifts.A2A3FiniteBlockSeparation
open Shifts Shifts.A2PackedStage Shifts.A2PackedTower Shifts.A2ConcreteStage
open Shifts.A2AdaptiveTowerRecursion Shifts.A2A3AdaptiveDetectorWitness
open Shifts.A2ActualAmbientExhaustion Shifts.A2AmbientCoordinates Shifts.A2A3CarrierAdapter
open Shifts.A2HilbertTowerCarrier Shifts.A2PackedAmbientExtension
open Shifts.A2A3ConfiguredAmbientTest Shifts.A2A3ConfiguredUpperTest
open scoped InnerProductSpace Topology
open Filter

universe u
section Configured
variable {r k : ℕ} (s : Packed.{u} r)
variable (weight : ℝ) (hw : 1 ≤ weight) (ε : ℕ → ℝ) (hε : ∀ j, 0 < ε j)
local notation "Q" => schedule weight hw ε hε
local notation "P" => policy Q s
local notation "J" => (fun n => stepInclusion s P n Shifts.A2ActualTerminalLeaves.coeff Shifts.A2ActualTerminalLeaves.coeff_ok)
local notation "C" => (Carrier s P)
local notation "Kamb" => (ambientStage (V J))

theorem configured_separation (hk : k < r) (hweight : Real.sqrt k ≤ weight)
    (d : s.stage.D) (e : s.stage.Dᗮ)
    (ho : Orthonormal ℂ (fun i => d.val i))
    (hsum : Summable ε) (hd : (∑' j, ε j * ‖d‖) < 1)
    (he : (∑' j, ε j * ‖e‖) < ‖e‖) :
    ∃ W : Subalgebra ℂ (C →L[ℂ] C),
      wotClosure (W : Set (C →L[ℂ] C)) = W ∧
      TransitiveAt (W : Set (C →L[ℂ] C)) k ∧ ¬ TransitiveAt (W : Set (C →L[ℂ] C)) r := by
  let L := ambientAlg s P
  let d' := leftAt s weight hw ε hε d
  let e' := rightAt s weight hw ε hε e
  refine A2NonUnitalCarrierEndpoint.separation Kamb (ambientStage_mono _) (dense_stageUnion _)
    L (ambientStep s P) ?_ ?_ d' e' (fun j => ε j * ‖d‖) (fun j => ε j * ‖e‖)
    (hsum.mul_right _) (hsum.mul_right _) hd ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro j a x
    exact (ambientStep_controls s P j a).2 x
  · intro j a
    exact (ambientStep_controls s P j a).1
  · exact he.trans_eq (rightAt_norm_zero s weight hw ε hε e).symm
  · exact leftAt_orthonormal s weight hw ε hε d ho
  · intro j
    exact (chosen_motion s weight hw ε hε d e j).1
  · intro j
    exact (chosen_motion s weight hw ε hε d e j).2
  · exact chosen_orthogonal s weight hw ε hε d e
  · exact chosen_annihilation s weight hw ε hε d e
  · intro m n hm X Y hX hY w hW
    subst m
    exact ambient_tests s weight hw ε hε hk hweight X Y hX hY w hW

end Configured

open Shifts.A2ConcreteInitialWitness in
theorem finite_block_separation (k : ℕ) :
    let r := k+1
    let s := initial r
    let P := policy (schedule (weight r) (weight_ge r) (motion r) (motion_pos r)) s
    let C := Carrier s P
    ∃ W : Subalgebra ℂ (C →L[ℂ] C), wotClosure (W : Set (C →L[ℂ] C)) = W ∧
      TransitiveAt (W : Set (C →L[ℂ] C)) k ∧ ¬ TransitiveAt (W : Set (C →L[ℂ] C)) r := by
  let r := k+1
  have hr : 0 < r := Nat.succ_pos _
  have hk : k < r := Nat.lt_succ_self k
  have hweight : Real.sqrt k ≤ weight r :=
    (Real.sqrt_le_sqrt (by exact_mod_cast hk.le)).trans (le_max_right _ _)
  have hs : (1 : ℝ) ≤ Real.sqrt r := by
    have h1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    simpa using Real.sqrt_le_sqrt h1
  refine configured_separation (initial r) (weight r) (weight_ge r) (motion r) (motion_pos r)
    hk hweight (left₀ r) (right₀ r) (ortho r).1 (motion_summable r) ?_ ?_
  · rw [left_norm]
    exact (absolute_total r).trans_lt (by norm_num)
  · rw [right_norm]
    exact (absolute_total r).trans_lt ((by norm_num : (1/32 : ℝ) < 1).trans_le hs)

end Shifts.A2A3FiniteBlockSeparation

#print axioms Shifts.A2A3FiniteBlockSeparation.configured_separation
#print axioms Shifts.A2A3FiniteBlockSeparation.finite_block_separation
