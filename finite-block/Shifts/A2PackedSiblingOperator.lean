import Shifts.A2PackedTower
import Shifts.A2ActualSiblingError

noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
namespace Shifts.A2PackedSiblingOperator
open Shifts.A2PackedStage Shifts.A2ConcreteStage Shifts.A2PackedTower
open Shifts.A2SuccessorMap Shifts.A2ActualSiblingError A3DescendantEnergy

universe u
variable {r : ℕ} (s : Packed.{u} r) (policy : ℕ → Packed.{u} r → StepParameters)
local notation "K" => (fun n => Packed.H (stage s policy n))
local notation "S" => (fun n => Stage.A (Packed.stage (stage s policy n)))
local notation "p" => (fun n => policy n (stage s policy n))

local instance tupleComplete (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [FiniteDimensional ℂ X] (k : ℕ) : CompleteSpace (Shifts.A2InvariantFamily.Tuples k X) :=
  FiniteDimensional.complete ℂ _

/-- Exact independently selected siblings in the genuine successor algebra. -/
def lift (n : ℕ) (a b : S n) : S (n+1) := by
  let old := (stage s policy n).stage
  let t := chosen (stage s policy n) (p n)
  exact independentLift old.A old.D old.Dᗮ t.U t.Ui t.V t.Vi
    t.hUi t.hIu t.hVi t.hIv old.invariant (complement_invariant old) (p n).scale a b

theorem lift_error (n : ℕ) (a b : S n) (ha : ‖(a : K n →L[ℂ] K n)‖ ≤ 1)
    (hb : ‖(b : K n →L[ℂ] K n)‖ ≤ 1) (R : Fin 2 → K n →L[ℂ] K n)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hR : ∀ i : Fin 2, ‖(if i = 0 then (a : K n →L[ℂ] K n) else (b : K n →L[ℂ] K n)) - R i‖ ≤ ε) :
    let T := (lift s policy n a b : K (n+1) →L[ℂ] K (n+1))
    ‖T‖ ≤ 1 ∧ ‖T - copyBlock (branch s policy n) R‖ ≤ (p n).gamma + ε := by
  let old := (stage s policy n).stage
  let t := chosen (stage s policy n) (p n)
  exact actual_sibling_error old.A old.D old.Dᗮ t.U t.Ui t.V t.Vi
    t.hUi t.hIu t.hVi t.hIv old.invariant (complement_invariant old) (p n).scale
    a b ha hb (p n).gamma (p n).gamma_pos.le (p n).gamma_le
    (t.bounds a a.property).1 (t.bounds b b.property).2 R ε hε hR

end Shifts.A2PackedSiblingOperator

#print axioms Shifts.A2PackedSiblingOperator.lift
#print axioms Shifts.A2PackedSiblingOperator.lift_error
