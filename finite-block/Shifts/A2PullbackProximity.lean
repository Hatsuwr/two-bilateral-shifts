import Shifts.A2ActualTerminalLeaves

noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 160000
namespace Shifts.A2PullbackProximity
open Shifts.A2PackedStage Shifts.A2PackedTower Shifts.A2BranchRecursion Shifts.A2ActualTerminalLeaves
open scoped InnerProductSpace

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Pulling an ambient vector back to a finite Hilbert subspace cannot magnify
its approximation error to a vector already on that subspace. -/
theorem adjoint_error_le (V : E →ₗᵢ[ℂ] H) (x : H) (a : E) :
    ‖V.toContinuousLinearMap.adjoint x - a‖ ≤ ‖x - V a‖ := by
  have hV : V.toContinuousLinearMap.adjoint (V a) = a := by
    apply ext_inner_left (𝕜 := ℂ)
    intro y
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact V.inner_map_map y a
  have hv : ‖V.toContinuousLinearMap.adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact V.norm_toContinuousLinearMap_le
  calc
    _ = ‖V.toContinuousLinearMap.adjoint (x - V a)‖ := by rw [map_sub, hV]
    _ ≤ _ := ((V.toContinuousLinearMap.adjoint).le_opNorm _).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hv (norm_nonneg (x - V a)))

universe u
variable {r : ℕ} (s : Packed.{u} r) (policy : ℕ → Packed.{u} r → StepParameters)
local notation "K" => (fun n => Packed.H (stage s policy n))

/-- A common carrier supplies the finite proximity premise by compatibility
and contraction, with bounds on ambient initial approximants only. -/
theorem terminal_proximity_of_ambient {ι κ : Type*} [Fintype ι] [Fintype κ] (n d : ℕ)
    (J : K n →ₗᵢ[ℂ] H) (V : K (n+d) →ₗᵢ[ℂ] H)
    (hJ : ∀ z, V (carried s policy n d z) = J z)
    (x : ι → H) (y : κ → H) (a : ι → K n) (b : κ → K n)
    (h : (∑ i, ‖x i - J (a i)‖^2) + (∑ i, ‖y i - J (b i)‖^2) < 1/4096) :
    (∑ i, ‖V.toContinuousLinearMap.adjoint (x i) - carried s policy n d (a i)‖^2) +
      (∑ i, ‖V.toContinuousLinearMap.adjoint (y i) - carried s policy n d (b i)‖^2) < 1/4096 := by
  apply lt_of_le_of_lt (add_le_add (Finset.sum_le_sum ?_) (Finset.sum_le_sum ?_)) h
  · intro i hi
    rw [← hJ]
    exact pow_le_pow_left₀ (norm_nonneg _) (adjoint_error_le V _ _) 2
  · intro i hi
    rw [← hJ]
    exact pow_le_pow_left₀ (norm_nonneg _) (adjoint_error_le V _ _) 2

end Shifts.A2PullbackProximity

#print axioms Shifts.A2PullbackProximity.adjoint_error_le
#print axioms Shifts.A2PullbackProximity.terminal_proximity_of_ambient
