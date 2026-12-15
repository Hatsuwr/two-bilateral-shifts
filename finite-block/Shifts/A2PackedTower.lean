import Shifts.A2PackedStage
import Shifts.A2BranchRecursion

noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 180000
namespace Shifts.A2PackedTower
open Shifts.A2PackedStage Shifts.A2ConcreteStage A3DescendantEnergy
universe u

structure StepParameters where
  gamma : ℝ
  gamma_pos : 0 < gamma
  gamma_le : gamma ≤ 1
  scale : ℂ
  scale_ne : scale ≠ 0

variable {r : ℕ}

def chosen (s : Packed.{u} r) (p : StepParameters) : Shrinks s.stage p.gamma :=
  Classical.choice (shrinks_nonempty s.stage p.gamma p.gamma_pos p.gamma_le)

/-- Build actual packed successor types. A policy can read the already
completed stage; this alone does not assert it meets a global tail bound. -/
def stage (s : Packed.{u} r) (policy : ℕ → Packed.{u} r → StepParameters) : ℕ → Packed.{u} r
  | 0 => s
  | n+1 =>
    let old := stage s policy n
    let p := policy n old
    next old (chosen old p) p.scale

variable (s : Packed.{u} r) (policy : ℕ → Packed.{u} r → StepParameters)

local notation "K" => (fun n => Packed.H (stage s policy n))

def branch (n : ℕ) (i : Fin 2) : K n →ₗᵢ[ℂ] K (n+1) :=
  branches (stage s policy n) (chosen _ (policy n (stage s policy n))) (policy n (stage s policy n)).scale i

def stepInclusion (n : ℕ) (c : ℂ) (hc : ‖c‖^2 * (2 : ℝ) = 1) : K n →ₗᵢ[ℂ] K (n+1) :=
  inclusion (stage s policy n) (chosen _ (policy n (stage s policy n))) (policy n (stage s policy n)).scale c hc

theorem branch_orthogonal (n : ℕ) : OrthogonalFamily ℂ (fun _ : Fin 2 => K n) (branch s policy n) :=
  branches_orthogonal _ _ _

theorem step_sum (n : ℕ) (c : ℂ) (hc : ‖c‖^2 * (2 : ℝ) = 1) (x : K n) :
    stepInclusion s policy n c hc x = c • ∑ i, branch s policy n i x :=
  inclusion_uses_branches _ _ _ c hc x

end Shifts.A2PackedTower

#print axioms Shifts.A2PackedTower.stage
#print axioms Shifts.A2PackedTower.branch_orthogonal
#print axioms Shifts.A2PackedTower.step_sum
