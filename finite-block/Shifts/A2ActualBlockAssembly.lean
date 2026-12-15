import Shifts.A2ActualTerminalLeaves
import Shifts.A2PackedSiblingOperator
import Shifts.A2BranchBlockControl

noncomputable section
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 200000
namespace Shifts.A2ActualBlockAssembly
open Shifts.A2PackedStage Shifts.A2PackedTower Shifts.A2BranchRecursion
open Shifts.A2ConcreteStage
open Shifts.A2ActualTerminalLeaves Shifts.A2PackedSiblingOperator A3DescendantEnergy

universe u
variable {r : ℕ} (s : Packed.{u} r) (policy : ℕ → Packed.{u} r → StepParameters)
local notation "K" => (fun n => Packed.H (stage s policy n))
local notation "S" => (fun n => Stage.A (Packed.stage (stage s policy n)))
local notation "G" => (fun n => StepParameters.gamma (policy n (stage s policy n)))

def assemble (n d : ℕ) (a : Leaf d → S n) : S (n+d) :=
  Shifts.A2BranchBlockControl.assemble S (lift s policy) n d a

theorem assemble_controls (n d : ℕ) (a : Leaf d → S n)
    (ha : ∀ j, ‖(a j : K n →L[ℂ] K n)‖ ≤ 1) :
    let T := (assemble s policy n d a : K (n+d) →L[ℂ] K (n+d))
    ‖T‖ ≤ 1 ∧
      ‖T - copyBlock (terminal s policy n d) (fun j => (a j : K n →L[ℂ] K n))‖ ≤
        ∑ k ∈ Finset.range d, G (n+k) := by
  exact Shifts.A2BranchBlockControl.assemble_controls S (branch s policy) (lift s policy) G
    (fun j => (policy j (stage s policy j)).gamma_pos.le) (lift_error s policy) n d a ha

end Shifts.A2ActualBlockAssembly

#print axioms Shifts.A2ActualBlockAssembly.assemble
#print axioms Shifts.A2ActualBlockAssembly.assemble_controls
