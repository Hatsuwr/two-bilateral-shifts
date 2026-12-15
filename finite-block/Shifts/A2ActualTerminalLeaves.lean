import Shifts.A2PackedTower
import Shifts.A3SimultaneousDescendantsRectangular

noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000
namespace Shifts.A2ActualTerminalLeaves
open Shifts.A2PackedStage Shifts.A2PackedTower Shifts.A2BranchRecursion A3DescendantEnergy

def coeff : ℂ := balancedScalar (Fin 2)

theorem coeff_ok : ‖coeff‖^2 * (2 : ℝ) = 1 := by
  simpa [coeff] using (balancedScalar_norm (ι := Fin 2))

theorem coeff_ne : coeff ≠ 0 := by
  intro h
  have := coeff_ok
  simp [h] at this

theorem normalization (d : ℕ) : ‖(coeff^d)⁻¹‖^2 = (Fintype.card (Leaf d) : ℝ) := by
  have h2 : ‖coeff⁻¹‖^2 = (2 : ℝ) := by
    simpa [coeff] using balancedScalar_inverse_norm (ι := Fin 2)
  rw [← inv_pow, norm_pow, ← pow_mul, mul_comm d 2, pow_mul, h2, leaf_card]
  norm_num

universe u
variable {r : ℕ} (s : Packed.{u} r) (policy : ℕ → Packed.{u} r → StepParameters)
local notation "K" => (fun n => Packed.H (stage s policy n))

def terminal (n d : ℕ) : Leaf d → K n →ₗᵢ[ℂ] K (n+d) := copies (branch s policy) n d

def carried (n d : ℕ) : K n →ₗᵢ[ℂ] K (n+d) :=
  Shifts.A2BranchRecursion.inclusion (fun j => stepInclusion s policy j coeff coeff_ok) n d

theorem terminal_orthogonal (n d : ℕ) :
    OrthogonalFamily ℂ (fun _ : Leaf d => K n) (terminal s policy n d) :=
  orthogonal_copies _ (branch_orthogonal s policy) n d

theorem carried_eq (n d : ℕ) (x : K n) :
    carried s policy n d x = coeff^d • ∑ i : Leaf d, terminal s policy n d i x :=
  inclusion_sum _ _ coeff (fun j => step_sum s policy j coeff coeff_ok) n d x

/-- Terminal frames of the real packed succession, with the actual
iterated inclusion in the hypothesis, not independent postulated copies.
The ambient projection/exhaustion input remains a separate obligation. -/
theorem simultaneous_actual_leaves {ι κ : Type*} [Fintype ι] [Fintype κ] (n d : ℕ)
    (x : ι → K (n+d)) (y : κ → K (n+d)) (a : ι → K n) (b : κ → K n)
    (hclose : (∑ i, ‖x i - carried s policy n d (a i)‖^2) +
        (∑ i, ‖y i - carried s policy n d (b i)‖^2) < 1/4096) :
    (Fintype.card (Leaf d) : ℝ)/2 ≤
      ((Finset.univ.filter fun p : Leaf d =>
        (∑ i, ‖(coeff^d)⁻¹ • (terminal s policy n d p).toContinuousLinearMap.adjoint (x i) - a i‖^2) < 1/256 ∧
        (∑ i, ‖(coeff^d)⁻¹ • (terminal s policy n d p).toContinuousLinearMap.adjoint (y i) - b i‖^2) < 1/256
      ).card : ℝ) := by
  exact simultaneous_good_descendants_rectangular _ (terminal_orthogonal s policy n d)
    _ (pow_ne_zero _ coeff_ne) (normalization d) x y a b
    (by simpa only [carried_eq] using hclose)

end Shifts.A2ActualTerminalLeaves

#print axioms Shifts.A2ActualTerminalLeaves.normalization
#print axioms Shifts.A2ActualTerminalLeaves.terminal_orthogonal
#print axioms Shifts.A2ActualTerminalLeaves.carried_eq
#print axioms Shifts.A2ActualTerminalLeaves.simultaneous_actual_leaves
