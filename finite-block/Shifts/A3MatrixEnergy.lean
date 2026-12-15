import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.ConjTranspose

noncomputable section
namespace A3MatrixEnergy
open scoped Matrix

variable {ι κ α β : Type*} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]

def energy (M : Matrix ι κ ℂ) : ℝ := ∑ i, ∑ j, ‖M i j‖^2

/-- Lower Euclidean action bound for every column vector. -/
def Lower (V : Matrix α ι ℂ) (a : ℝ) : Prop :=
  ∀ x : ι → ℂ, a^2 * (∑ i, ‖x i‖^2) ≤ ∑ j, ‖V.mulVec x j‖^2

theorem energy_conjTranspose (M : Matrix ι κ ℂ) : energy M.conjTranspose = energy M := by
  unfold energy
  simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.norm_conj]
  exact Finset.sum_comm (f := fun j : κ => fun i : ι => ‖M i j‖^2)

theorem energy_left_lower (V : Matrix α ι ℂ) (M : Matrix ι κ ℂ) {a : ℝ}
    (hV : Lower V a) : a^2 * energy M ≤ energy (V * M) := by
  unfold energy
  rw [Finset.sum_comm (s := (Finset.univ : Finset ι)), Finset.mul_sum,
    Finset.sum_comm (s := (Finset.univ : Finset α))]
  apply Finset.sum_le_sum
  intro j _
  exact hV (fun i => M i j)

theorem energy_right_lower (W : Matrix β κ ℂ) (M : Matrix ι κ ℂ) {b : ℝ}
    (hW : Lower W b) : b^2 * energy M ≤ energy (M * W.conjTranspose) := by
  have h := energy_left_lower W M.conjTranspose hW
  rwa [energy_conjTranspose, ← Matrix.conjTranspose_conjTranspose W,
    ← Matrix.conjTranspose_mul, energy_conjTranspose] at h

/-- A two-sided lower bound on HS energy uses just the two Euclidean
lower bounds, not a gap between any singular values of the test. -/
theorem energy_two_sided (V : Matrix α ι ℂ) (M : Matrix ι κ ℂ) (W : Matrix β κ ℂ)
    {a b : ℝ} (hV : Lower V a) (hW : Lower W b) :
    a^2 * b^2 * energy M ≤ energy ((V * M) * W.conjTranspose) := by
  calc
    _ = b^2 * (a^2 * energy M) := by ring
    _ ≤ b^2 * energy (V * M) := mul_le_mul_of_nonneg_left (energy_left_lower V M hV) (sq_nonneg _)
    _ ≤ _ := energy_right_lower W (V * M) hW

theorem cross_energy_gt_sixteenth (V : Matrix α ι ℂ) (M : Matrix ι κ ℂ) (W : Matrix β κ ℂ)
    {a b : ℝ} (hV : Lower V a) (hW : Lower W b)
    (ha : 1/2 < a) (hb : 1/2 < b) (hM : energy M = 1) :
    1/16 < energy ((V * M) * W.conjTranspose) := by
  have ha' : 1/4 < a^2 := by nlinarith
  have hb' : 1/4 < b^2 := by nlinarith
  have hh := energy_two_sided V M W hV hW
  rw [hM,mul_one] at hh
  exact (show (1/16 : ℝ) < a^2 * b^2 by
    calc
      _ = (1/4 : ℝ)*(1/4) := by norm_num
      _ < a^2*(1/4) := mul_lt_mul_of_pos_right ha' (by norm_num)
      _ < _ := mul_lt_mul_of_pos_left hb' (by linarith)).trans_le hh

def Upper (V : Matrix α ι ℂ) (a : ℝ) : Prop :=
  ∀ x : ι → ℂ, (∑ j, ‖V.mulVec x j‖^2) ≤ a^2 * ∑ i, ‖x i‖^2

theorem energy_left_upper (V : Matrix α ι ℂ) (M : Matrix ι κ ℂ) {a : ℝ}
    (hV : Upper V a) : energy (V * M) ≤ a^2 * energy M := by
  unfold energy
  rw [Finset.sum_comm (s := (Finset.univ : Finset ι)), Finset.mul_sum,
    Finset.sum_comm (s := (Finset.univ : Finset α))]
  apply Finset.sum_le_sum
  intro j _
  exact hV (fun i => M i j)

theorem energy_right_upper (W : Matrix β κ ℂ) (M : Matrix ι κ ℂ) {b : ℝ}
    (hW : Upper W b) : energy (M * W.conjTranspose) ≤ b^2 * energy M := by
  have h := energy_left_upper W M.conjTranspose hW
  rwa [energy_conjTranspose, ← Matrix.conjTranspose_conjTranspose W,
    ← Matrix.conjTranspose_mul, energy_conjTranspose] at h

theorem normalized_pair_energy_lt_four (V : Matrix α ι ℂ)
    (M : Matrix ι κ ℂ) (W : Matrix β κ ℂ)
    (hV : Upper V (17/16)) (hW : Upper W (17/16)) (hM : energy M = 1) :
    energy ((V * M) * W.conjTranspose) < 4 := by
  have hh := (energy_right_upper W (V*M) hW).trans
    (mul_le_mul_of_nonneg_left (energy_left_upper V M hV) (sq_nonneg _))
  rw [hM,mul_one] at hh
  exact hh.trans_lt (by norm_num)

end A3MatrixEnergy

#print axioms A3MatrixEnergy.energy_conjTranspose
#print axioms A3MatrixEnergy.energy_left_lower
#print axioms A3MatrixEnergy.energy_right_lower
#print axioms A3MatrixEnergy.energy_two_sided
#print axioms A3MatrixEnergy.cross_energy_gt_sixteenth

#print axioms A3MatrixEnergy.normalized_pair_energy_lt_four
