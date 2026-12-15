import A2A3ConfiguredTower
import Shifts.A2NonUnitalCarrierEndpoint

noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 180000
namespace Shifts.A2A3ConfiguredUpperTest
open Shifts Shifts.A2PackedStage Shifts.A2PackedTower Shifts.A2ConcreteStage
open Shifts.A2AdaptiveTowerRecursion Shifts.A2A3AdaptiveDetectorWitness Shifts.A2A3ConfiguredTower
open Shifts.A2A3MotionPaths Shifts.A2InvariantFamily Shifts.A2ActualAmbientExhaustion
open Shifts.A2AmbientCoordinates Shifts.A2A3CarrierAdapter Shifts.A2PackedAmbientExtension
open Shifts.A2CoordinatedStageLifts Shifts.A2TransportStep Shifts.A2TransportAlgebra
open scoped InnerProductSpace

universe u
variable {r : ℕ} (s : Packed.{u} r)
variable (weight : ℝ) (hw : 1 ≤ weight) (ε : ℕ → ℝ) (hε : ∀ j, 0 < ε j)
local notation "Q" => schedule weight hw ε hε
local notation "P" => policy Q s
local notation "K" => (fun n => Packed.H (stage s P n))
local notation "S" => (fun n => Stage.A (Packed.stage (stage s P n)))
local notation "J" => (fun n => stepInclusion s P n Shifts.A2ActualTerminalLeaves.coeff Shifts.A2ActualTerminalLeaves.coeff_ok)
local notation "Kamb" => (ambientStage (V J))

def leftAt (d : s.stage.D) (j : ℕ) (i : Fin r) : Kamb j :=
  into J j ((left s P d j : Tuples r (K j)) i)

def rightAt (e : s.stage.Dᗮ) (j : ℕ) (i : Fin r) : Kamb j :=
  into J j ((right s P e j : Tuples r (K j)) i)

theorem leftAt_tuple (d : s.stage.D) (j : ℕ) :
    a3StageTuple (leftAt s weight hw ε hε d j) = ambientTuple s P j (left s P d j) := by
  apply (WithLp.equiv 2 _).injective
  funext i
  rfl

theorem rightAt_tuple (e : s.stage.Dᗮ) (j : ℕ) :
    a3StageTuple (rightAt s weight hw ε hε e j) = ambientTuple s P j (right s P e j) := by
  apply (WithLp.equiv 2 _).injective
  funext i
  rfl

theorem leftAt_orthonormal (d : s.stage.D) (h : Orthonormal ℂ (fun i => (d : Tuples r s.H) i)) :
    Orthonormal ℂ (fun i => (leftAt s weight hw ε hε d 0 i : Carrier s P)) :=
  h.comp_linearIsometry (place s P 0)

theorem rightAt_norm_zero (e : s.stage.Dᗮ) :
    ‖a3StageTuple (rightAt s weight hw ε hε e 0)‖ = ‖e‖ := by
  rw [rightAt_tuple]
  exact (ambientTuple s P 0).norm_map e.val

theorem chosen_motion (d : s.stage.D) (e : s.stage.Dᗮ) (j : ℕ) :
    dist (a3StageTuple (leftAt s weight hw ε hε d j))
        (a3StageTuple (leftAt s weight hw ε hε d (j+1))) ≤ ε j * ‖d‖ ∧
    dist (a3StageTuple (rightAt s weight hw ε hε e j))
        (a3StageTuple (rightAt s weight hw ε hε e (j+1))) ≤ ε j * ‖e‖ := by
  rw [leftAt_tuple,leftAt_tuple,rightAt_tuple,rightAt_tuple]
  exact configured_ambient_motion s weight hw ε hε d e j

theorem chosen_orthogonal (d : s.stage.D) (e : s.stage.Dᗮ) (j : ℕ) :
    (∑ i, ⟪leftAt s weight hw ε hε d j i,rightAt s weight hw ε hε e j i⟫_ℂ) = 0 := by
  have h := (Submodule.mem_orthogonal _ _).mp (right s P e j).property _ (left s P d j).property
  rw [PiLp.inner_apply] at h
  simpa only [leftAt,rightAt,LinearIsometryEquiv.inner_map_map] using h

theorem chosen_annihilation (d : s.stage.D) (e : s.stage.Dᗮ) (j : ℕ)
    (B : Kamb j →L[ℂ] Kamb j) (hB : B ∈ ambientAlg s P j) :
    (∑ i, ⟪B (leftAt s weight hw ε hε d j i),rightAt s weight hw ε hε e j i⟫_ℂ) = 0 := by
  let b : Image (S j) (into J j) := ⟨B,hB⟩
  let a := pre (S j) (into J j) b
  have hab : push (S j) (into J j) a = B := push_pre (S j) (into J j) b
  rw [← hab]
  have hm := (stage s P j).stage.invariant _ a.property _ (left s P d j).property
  have h := (Submodule.mem_orthogonal _ _).mp (right s P e j).property _ hm
  rw [PiLp.inner_apply] at h
  change (∑ i, ⟪conj (into J j) (a : K j →L[ℂ] K j)
    (into J j ((left s P d j : Tuples r (K j)) i)),
    into J j ((right s P e j : Tuples r (K j)) i)⟫_ℂ) = 0
  simpa only [conj_apply, LinearIsometryEquiv.inner_map_map, tupleAction_apply] using h

end Shifts.A2A3ConfiguredUpperTest

#print axioms Shifts.A2A3ConfiguredUpperTest.chosen_motion
#print axioms Shifts.A2A3ConfiguredUpperTest.chosen_orthogonal
#print axioms Shifts.A2A3ConfiguredUpperTest.chosen_annihilation
