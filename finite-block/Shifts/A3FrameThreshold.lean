import Shifts.A3MatrixEnergy

noncomputable section
namespace A3MatrixEnergy
open scoped Matrix

variable {E F ι κ : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Norm bounds used at the two primary coordinate copies. The proof does
not assume a singular gap or use a particular SVD choice. -/
theorem good_descendant_norm_bounds (P V : E → F)
    (hP_lo : ∀ z, (11/16 : ℝ) * ‖z‖ ≤ ‖P z‖)
    (hP_hi : ∀ z, ‖P z‖ ≤ ‖z‖)
    (hclose : ∀ z, ‖V z - P z‖ ≤ (1/16 : ℝ) * ‖z‖) (z : E) :
    (5/8 : ℝ) * ‖z‖ ≤ ‖V z‖ ∧ ‖V z‖ ≤ (17/16 : ℝ) * ‖z‖ := by
  have hlo := norm_sub_norm_le (P z) (V z)
  rw [norm_sub_rev (P z) (V z)] at hlo
  have hhi := norm_sub_norm_le (V z) (P z)
  have hδ := hclose z
  have hp₀ := hP_lo z
  have hp₁ := hP_hi z
  constructor <;> linarith

theorem diagonal_copy_lower_numeric : (11/16 : ℝ) ≤ (63/64 : ℝ) / Real.sqrt 2 := by
  have hpos : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  apply (le_div_iff₀ hpos).mpr
  have hs : (Real.sqrt (2 : ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [sq_nonneg (Real.sqrt (2 : ℝ) - 63/44)]

end A3MatrixEnergy

#print axioms A3MatrixEnergy.good_descendant_norm_bounds
#print axioms A3MatrixEnergy.diagonal_copy_lower_numeric
