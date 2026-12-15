import A2A3ConfiguredLowerTest

noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 180000
namespace Shifts.A2A3ConfiguredAmbientTest
open Shifts Shifts.A2PackedStage Shifts.A2PackedTower Shifts.A2ConcreteStage
open Shifts.A2AdaptiveTowerRecursion Shifts.A2A3AdaptiveDetectorWitness Shifts.A2A3ConfiguredLowerTest
open Shifts.A2ActualAmbientExhaustion Shifts.A2AdjointProjectionCoordinates Shifts.A2PackedAmbientExtension
open Shifts.A2CoordinatedStageLifts Shifts.A2TransportStep Shifts.A2TransportAlgebra
open Shifts.A2A3CarrierAdapter Shifts.A2AmbientCoordinates Filter
open scoped InnerProductSpace Topology

universe u
variable {r : ℕ} (s : Packed.{u} r)
variable (weight : ℝ) (hw : 1 ≤ weight) (ε : ℕ → ℝ) (hε : ∀ j, 0 < ε j)
local notation "Q" => schedule weight hw ε hε
local notation "P" => policy Q s
local notation "K" => (fun n => Packed.H (stage s P n))
local notation "S" => (fun n => Stage.A (Packed.stage (stage s P n)))
local notation "J" => (fun n => stepInclusion s P n Shifts.A2ActualTerminalLeaves.coeff Shifts.A2ActualTerminalLeaves.coeff_ok)
local notation "C" => (Carrier s P)
local notation "Kamb" => (ambientStage (V J))

theorem projection_into (n : ℕ) (x : C) :
    into J n ((place s P n).toContinuousLinearMap.adjoint x) = (Kamb n).orthogonalProjection x :=
  Subtype.ext (project_range (place s P n) (Kamb n) (ambient_ranges J n) x)

theorem weighted_into {m n : ℕ} (j : ℕ) (B : K j →L[ℂ] K j)
    (w : Fin m × Fin n → ℂ) (X : Fin m → C) (Y : Fin n → C) :
    a3WeightedPair w (conj (into J j) B) (fun i => (Kamb j).orthogonalProjection (X i))
      (fun i => (Kamb j).orthogonalProjection (Y i)) =
    a3WeightedPair w B (fun i => (place s P j).toContinuousLinearMap.adjoint (X i))
      (fun i => (place s P j).toContinuousLinearMap.adjoint (Y i)) := by
  unfold a3WeightedPair
  apply Finset.sum_congr rfl
  intro ij _
  dsimp only
  rw [← projection_into s weight hw ε hε j (X ij.1), ← projection_into s weight hw ε hε j (Y ij.2),
    conj_apply, (into J j).inner_map_map]

theorem ambient_tests {m n : ℕ} (hm : m < r) (hmw : Real.sqrt m ≤ weight)
    (X : Fin m → C) (Y : Fin n → C)
    (hX : Orthonormal ℂ X) (hY : Orthonormal ℂ Y) (w : Fin m × Fin n → ℂ)
    (hwgt : (∑ p, ‖w p‖^2) = 1) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ᶠ j in atTop,
      ∃ B ∈ ambientAlg s P j, ‖B‖ ≤ 1 ∧
        μ ≤ (a3WeightedPair w B (fun i => (Kamb j).orthogonalProjection (X i))
           (fun i => (Kamb j).orthogonalProjection (Y i))).re := by
  obtain ⟨μ,hμ,hT⟩ := terminal_tests s weight hw ε hε hm hmw X Y hX hY w hwgt
  refine ⟨μ,hμ,?_⟩
  filter_upwards [hT] with j hj
  obtain ⟨D,hD,hpay⟩ := hj
  refine ⟨conj (into J j) D,?_,?_,?_⟩
  · exact NonUnitalAlgHom.mem_range_self (R := ℂ) (push (S j) (into J j)) D
  · rwa [conj_norm]
  · rw [weighted_into]
    exact hpay

end Shifts.A2A3ConfiguredAmbientTest

#print axioms Shifts.A2A3ConfiguredAmbientTest.projection_into
#print axioms Shifts.A2A3ConfiguredAmbientTest.ambient_tests
