import Shifts.A3FixedStageBudget

noncomputable section
namespace Shifts.A2AdaptiveBudget

/-- Store the running positive minimum of constants already obtained.
The next shrink never uses a future stage's detector constant. -/
def clearance (μ : ℕ → ℝ) : ℕ → ℝ
  | 0 => min 1 (μ 0)
  | n+1 => min (clearance μ n) (μ (n+1))

theorem clearance_pos (μ : ℕ → ℝ) (hμ : ∀ n, 0 < μ n) :
    ∀ n, 0 < clearance μ n := by
  intro n
  induction n with
  | zero => exact lt_min (by norm_num) (hμ 0)
  | succ n ih => exact lt_min ih (hμ (n+1))

theorem clearance_le_one (μ : ℕ → ℝ) (n : ℕ) :
    clearance μ n ≤ 1 := by
  induction n with
  | zero => exact min_le_left _ _
  | succ n ih => exact (min_le_left _ _).trans ih

theorem clearance_le (μ : ℕ → ℝ) {i j : ℕ} (hij : i ≤ j) :
    clearance μ j ≤ μ i := by
  induction j with
  | zero =>
    have hi : i = 0 := Nat.eq_zero_of_le_zero hij
    subst i
    exact min_le_right _ _
  | succ j ih =>
    by_cases hi : i = j+1
    · subst i
      exact min_le_right _ _
    · exact (min_le_left _ _).trans (ih (by omega))

theorem clearance_prefix_congr {μ ν : ℕ → ℝ} {j : ℕ}
    (h : ∀ i ≤ j, μ i = ν i) : clearance μ j = clearance ν j := by
  induction j with
  | zero => simp [clearance, h 0 le_rfl]
  | succ j ih =>
    have hprev := ih (fun i hi => h i (hi.trans (Nat.le_succ _)))
    simp [clearance, hprev, h (j+1) le_rfl]

/-- j is the source stage index, so this is the shrink chosen for j+1. -/
def shrink (μ : ℕ → ℝ) (m : ℝ) (j : ℕ) : ℝ :=
  ((1/2 : ℝ)^j * clearance μ j) / (64*m)

theorem shrink_prefix_congr {μ ν : ℕ → ℝ} {m : ℝ} {j : ℕ}
    (h : ∀ i ≤ j, μ i = ν i) : shrink μ m j = shrink ν m j := by
  unfold shrink
  rw [clearance_prefix_congr h]

theorem shrink_pos (μ : ℕ → ℝ) (hμ : ∀ n, 0 < μ n) {m : ℝ} (hm : 0 < m) (j : ℕ) :
    0 < shrink μ m j := by
  exact div_pos (mul_pos (pow_pos (by norm_num) _) (clearance_pos μ hμ j)) (by positivity)

theorem shrink_le_one (μ : ℕ → ℝ) {m : ℝ} (hm : 1 ≤ m) (j : ℕ) :
    shrink μ m j ≤ 1 := by
  have hp : (1/2 : ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold shrink
  apply (div_le_iff₀ (by positivity)).2
  calc
    (1/2 : ℝ)^j * clearance μ j ≤ (1/2 : ℝ)^j * 1 :=
      mul_le_mul_of_nonneg_left (clearance_le_one μ j) (by positivity)
    _ ≤ 1 := by simpa using hp
    _ ≤ 1 * (64 * m) := by linarith

theorem fixed_detector_loss (μ : ℕ → ℝ) (hμ : ∀ n, 0 < μ n)
    {m : ℝ} (hm : 0 < m) (i : ℕ) :
    Summable (fun k => m * shrink μ m (i+k)) ∧
      (∑' k, m * shrink μ m (i+k)) ≤ μ i/32 := by
  apply A3FixedStageBudget.fixed_stage_tail
  · intro k
    exact mul_nonneg hm.le (shrink_pos μ hμ hm _).le
  · intro k
    have hp : (1/2 : ℝ)^i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hclear : clearance μ (i+k) ≤ μ i := clearance_le μ (Nat.le_add_right _ _)
    have hf : m * shrink μ m (i+k) = ((1/2 : ℝ)^(i+k) * clearance μ (i+k)) / 64 := by
      unfold shrink
      field_simp [hm.ne'] <;> ring
    rw [hf, pow_add]
    calc
      _ ≤ ((1/2 : ℝ)^i * (1/2 : ℝ)^k * μ i)/64 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hclear (by positivity)) (by norm_num)
      _ ≤ (1 * (1/2 : ℝ)^k * μ i)/64 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (by positivity)) (hμ i).le)
          (by norm_num)
      _ = μ i / 64 * (1/2 : ℝ)^k := by ring

end Shifts.A2AdaptiveBudget

#print axioms Shifts.A2AdaptiveBudget.clearance_pos
#print axioms Shifts.A2AdaptiveBudget.clearance_le
#print axioms Shifts.A2AdaptiveBudget.shrink_pos
#print axioms Shifts.A2AdaptiveBudget.shrink_le_one
#print axioms Shifts.A2AdaptiveBudget.fixed_detector_loss

#print axioms Shifts.A2AdaptiveBudget.clearance_prefix_congr
#print axioms Shifts.A2AdaptiveBudget.shrink_prefix_congr
