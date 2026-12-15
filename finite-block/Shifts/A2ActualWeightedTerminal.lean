import Shifts.A2ActualBlockAssembly
import Shifts.A3BlockDetection

noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 150000
namespace Shifts.A2ActualWeightedTerminal
open Shifts Shifts.A2PackedStage Shifts.A2PackedTower Shifts.A2ConcreteStage
open Shifts.A2BranchRecursion Shifts.A2ActualTerminalLeaves Shifts.A2ActualBlockAssembly A3DescendantEnergy
universe u
variable {r : ℕ} (s : Packed.{u} r) (policy : ℕ → Packed.{u} r → StepParameters)
local notation "K" => (fun n => Packed.H (stage s policy n))
local notation "S" => (fun n => Stage.A (Packed.stage (stage s policy n)))
local notation "γ" => (fun n => StepParameters.gamma (policy n (stage s policy n)))

/-- Turn actual good-leaf witnesses in the base nonunital algebra into
one bounded operator in the terminal nonunital algebra with fixed payoff. -/
theorem weighted_terminal {m l : ℕ} (n d : ℕ) (w : Fin m × Fin l → ℂ)
    (x : Fin m → K (n+d)) (y : Fin l → K (n+d))
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : A3Bessel y) (hw : (∑ p, ‖w p‖^2) = 1)
    (good : Finset (Leaf d)) (μ : ℝ) (hμ : 0 ≤ μ)
    (hcard : (Fintype.card (Leaf d) : ℝ)/2 ≤ (good.card : ℝ))
    (hloc : ∀ p ∈ good, ∃ a : S n, ‖(a : K n →L[ℂ] K n)‖ ≤ 1 ∧
      μ ≤ (a3WeightedPair w (a : K n →L[ℂ] K n)
        (fun i => (Shifts.A2ActualTerminalLeaves.coeff^d)⁻¹ •
          (terminal s policy n d p).toContinuousLinearMap.adjoint (x i))
        (fun i => (Shifts.A2ActualTerminalLeaves.coeff^d)⁻¹ •
          (terminal s policy n d p).toContinuousLinearMap.adjoint (y i))).re)
    (hbudget : (∑ j ∈ Finset.range d, γ (n+j)) * Real.sqrt (m : ℝ) ≤ μ/32) :
    ∃ B : S (n+d), ‖(B : K (n+d) →L[ℂ] K (n+d))‖ ≤ 1 ∧
        15*μ/32 ≤ (a3WeightedPair w (B : K (n+d) →L[ℂ] K (n+d)) x y).re := by
  classical
  letI : Nonempty (Leaf d) := Fintype.card_pos_iff.mp (by rw [leaf_card]; positivity)
  let c := Shifts.A2ActualTerminalLeaves.coeff^d
  let A (p : Leaf d) : S n := if h : p ∈ good then (hloc p h).choose else 0
  have hA : ∀ p, ‖(A p : K n →L[ℂ] K n)‖ ≤ 1 := by
    intro p
    by_cases hp : p ∈ good
    · simpa only [A,dif_pos hp] using (hloc p hp).choose_spec.1
    · simp [A,hp]
  let payoff (p : Leaf d) := (a3WeightedPair w (A p : K n →L[ℂ] K n)
    (fun i => c⁻¹ • (terminal s policy n d p).toContinuousLinearMap.adjoint (x i))
    (fun i => c⁻¹ • (terminal s policy n d p).toContinuousLinearMap.adjoint (y i))).re
  have hG : ∀ p ∈ good, μ ≤ payoff p := by
    intro p hp
    simpa only [payoff,A,dif_pos hp,c] using (hloc p hp).choose_spec.2
  have hB : ∀ p ∉ good, 0 ≤ payoff p := by
    intro p hp
    simp [payoff,A,hp,a3WeightedPair]
  let B := assemble s policy n d A
  obtain ⟨hn,he⟩ := assemble_controls s policy n d A hA
  exact ⟨B,hn,a3_lifted_block_detection (terminal s policy n d)
    (fun i => (A i : K n →L[ℂ] K n)) B c (pow_ne_zero _ coeff_ne)
    (a3_balanced_payoff_factor c (Fintype.card (Leaf d)) (normalization d))
    w x y hx hy hw good μ hμ hcard payoff (fun i => rfl) hG hB
    ((mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _)).trans hbudget)⟩

end Shifts.A2ActualWeightedTerminal

#print axioms Shifts.A2ActualWeightedTerminal.weighted_terminal
