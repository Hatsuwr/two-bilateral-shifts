import Shifts.A2CoordinatedStageLifts
import Shifts.A2ActualAmbientExhaustion

noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000
namespace Shifts.A2PackedAmbientExtension
open Shifts Shifts.A2PackedStage Shifts.A2PackedTower Shifts.A2ConcreteStage
open Shifts.A2AmbientCoordinates Shifts.A2ActualAmbientExhaustion Shifts.A2A3CarrierAdapter
open Shifts.A2CoordinatedStageLifts

universe u
variable {r : ℕ} (s : Packed.{u} r) (policy : ℕ → Packed.{u} r → StepParameters)
local notation "K" => (fun n => Packed.H (stage s policy n))
local notation "S" => (fun n => Stage.A (Packed.stage (stage s policy n)))
local notation "J" => (fun n => stepInclusion s policy n Shifts.A2ActualTerminalLeaves.coeff Shifts.A2ActualTerminalLeaves.coeff_ok)
local notation "P" => (ambientStage (V J))

def equalLift (n : ℕ) : S n →ₙₐ[ℂ] S (n+1) :=
  Shifts.A2PackedStage.algebraMap (stage s policy n)
    (chosen _ (policy n (stage s policy n))) (policy n (stage s policy n)).scale

theorem equalLift_exact (n : ℕ) (a : S n) :
    ‖(equalLift s policy n a : K (n+1) →L[ℂ] K (n+1))‖ = ‖(a : K n →L[ℂ] K n)‖ ∧
      ∀ x : K n, (equalLift s policy n a : K (n+1) →L[ℂ] K (n+1)) (J n x) =
        J n ((a : K n →L[ℂ] K n) x) := by
  let p := policy n (stage s policy n)
  obtain ⟨hn,h⟩ := embedAlgebra_exact (chosen (stage s policy n) p) p.scale a p.gamma_le
    Shifts.A2ActualTerminalLeaves.coeff Shifts.A2ActualTerminalLeaves.coeff_ok
  exact ⟨hn,fun x => (h x).1⟩

def ambientAlg (n : ℕ) : NonUnitalSubalgebra ℂ (P n →L[ℂ] P n) := localAlg J S n

def ambientStep (n : ℕ) : ambientAlg s policy n → ambientAlg s policy (n+1) :=
  extend J S (fun j a => equalLift s policy j a) n

theorem ambientStep_controls (n : ℕ) (a : ambientAlg s policy n) :
    ‖(ambientStep s policy n a : P (n+1) →L[ℂ] P (n+1))‖ ≤ ‖(a : P n →L[ℂ] P n)‖ ∧
    ∀ z : P n, ((ambientStep s policy n a : P (n+1) →L[ℂ] P (n+1))
       (inc J n z) : Carrier s policy) = ((a : P n →L[ℂ] P n) z : Carrier s policy) :=
  ⟨extend_norm J S _ (fun j C => (equalLift_exact s policy j C).1.le) n a,
   extend_restrict J S _ (fun j C => (equalLift_exact s policy j C).2) n a⟩

theorem ambientDetectorLift (n : ℕ) (a : P n →L[ℂ] P n) (hA : a ∈ ambientAlg s policy n)
    (hn : ‖a‖ ≤ 1) :
    ∃ T ∈ a2NonUnitalEventuallyRestricted P (ambientAlg s policy), ‖T‖ ≤ 1 ∧
      ∀ z : P n, T z = (a z : Carrier s policy) :=
  ambient_lift J S _ (fun j C => (equalLift_exact s policy j C).1.le)
    (fun j C => (equalLift_exact s policy j C).2) n a hA hn

end Shifts.A2PackedAmbientExtension

#print axioms Shifts.A2PackedAmbientExtension.equalLift_exact
#print axioms Shifts.A2PackedAmbientExtension.ambientStep_controls
#print axioms Shifts.A2PackedAmbientExtension.ambientDetectorLift
