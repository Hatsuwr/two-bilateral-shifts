import Shifts.A3StageSeparation
import Mathlib.Tactic.NormNum

noncomputable section
namespace Shifts
open scoped InnerProductSpace

def a3ProjectionBudget (r j : ℕ) : ℝ :=
  ((1/16 : ℝ) / Real.sqrt (r : ℝ)) / 2 / 2 ^ j

theorem a3_projection_budget_nonneg (r j : ℕ) : 0 ≤ a3ProjectionBudget r j := by
  unfold a3ProjectionBudget
  positivity

theorem a3_projection_budget_summable (r : ℕ) : Summable (a3ProjectionBudget r) :=
  summable_geometric_two' ((1/16 : ℝ) / Real.sqrt (r : ℝ))

theorem a3_projection_budget_tsum (r : ℕ) :
    (∑' j, a3ProjectionBudget r j) = (1/16 : ℝ) / Real.sqrt (r : ℝ) :=
  tsum_geometric_two' ((1/16 : ℝ) / Real.sqrt (r : ℝ))

theorem a3_projection_budget_sum_lt_one {r : ℕ} (hr : 0 < r) :
    (∑' j, a3ProjectionBudget r j) < 1 := by
  rw [a3_projection_budget_tsum]
  have h1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hs : Real.sqrt (r : ℝ) ^ 2 = (r : ℝ) := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ Real.sqrt (r : ℝ) := Real.sqrt_nonneg _
  have hs1 : 1 ≤ Real.sqrt (r : ℝ) := by nlinarith
  exact (div_lt_iff₀ (by linarith : 0 < Real.sqrt (r : ℝ))).2 (by linarith)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {r : ℕ}

theorem a3_projection_budget_seed {d : A3TupleSpace E r}
    (hr : 0 < r) (horth : Orthonormal ℂ (fun i => d i)) :
    (∑' j, a3ProjectionBudget r j) * ‖d‖ = 1/16 := by
  have hd2 : ‖d‖ ^ 2 = (r : ℝ) := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hh (i : Fin r) : ‖d i‖ = 1 := horth.1 i
    simp only [hh, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
  have hd : ‖d‖ = Real.sqrt (r : ℝ) := by
    rw [← hd2, Real.sqrt_sq (norm_nonneg _)]
  rw [a3_projection_budget_tsum, hd, div_mul_cancel₀]
  exact ne_of_gt (Real.sqrt_pos.2 (by exact_mod_cast hr))

end Shifts

#print axioms Shifts.a3_projection_budget_sum_lt_one
#print axioms Shifts.a3_projection_budget_seed
