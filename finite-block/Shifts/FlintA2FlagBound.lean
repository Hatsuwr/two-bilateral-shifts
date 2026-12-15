import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

open scoped BigOperators
namespace FlintA2

theorem flag_weight (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1)
    {i j : ℕ} (h : j < i) : ‖((s ^ i * (s ^ j)⁻¹ : ℝ) : ℂ)‖ ≤ s := by
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (pow_nonneg hs.le _) (inv_nonneg.mpr (pow_nonneg hs.le _)))]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
  rw [hk, pow_add, pow_succ', mul_assoc]
  have h0 : s ^ j ≠ 0 := pow_ne_zero _ hs.ne'
  calc
    s * s ^ j * (s ^ k * (s ^ j)⁻¹) = s * s ^ k := by field_simp; ring
    _ ≤ s := by
      simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ hs.le hs1 (n := k)) hs.le

/-- Norm bound for a rescaled strictly forward block sum. -/
theorem norm_flag_block_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {N : ℕ} (B : Fin N → Fin N → E →L[ℂ] E)
    (s M : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) (hM : 0 ≤ M)
    (hB : ∀ i j, ‖B i j‖ ≤ M) :
    ‖∑ i : Fin N, ∑ j : Fin N, if j < i then
      (((s ^ i.val * (s ^ j.val)⁻¹ : ℝ) : ℂ) • B i j) else 0‖ ≤
      (N : ℝ)^2 * s * M := by
  classical
  have hterm (i j : Fin N) : ‖if j < i then
      (((s ^ i.val * (s ^ j.val)⁻¹ : ℝ) : ℂ) • B i j) else 0‖ ≤ s * M := by
    split_ifs with h
    · refine (norm_smul_le (((s ^ i.val * (s ^ j.val)⁻¹ : ℝ) : ℂ)) (B i j)).trans ?_
      exact mul_le_mul (flag_weight s hs hs1 h) (hB i j) (norm_nonneg _) hs.le
    · simpa using mul_nonneg hs.le hM
  calc
    _ ≤ ∑ i : Fin N, ∑ j : Fin N, ‖if j < i then
      (((s ^ i.val * (s ^ j.val)⁻¹ : ℝ) : ℂ) • B i j) else 0‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _)
    _ ≤ ∑ _i : Fin N, ∑ _j : Fin N, s * M :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- The finite orthogonal layer scaling has an explicit inverse. -/
theorem flag_scale_inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {N : ℕ} (P : Fin N → E →L[ℂ] E) (w : Fin N → ℂ)
    (h₀ : ∀ i, w i ≠ 0) (hI : ∑ i, P i = 1)
    (hP : ∀ i j, P i * P j = if i = j then P i else 0) :
    (∑ i, w i • P i) * (∑ j, (w j)⁻¹ • P j) = 1 := by
  classical
  rw [Finset.sum_mul, ← hI]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · rw [smul_mul_assoc, mul_smul_comm, hP]
    simp [smul_smul, h₀]
  · intro j _ hj
    rw [smul_mul_assoc, mul_smul_comm, hP]
    simp [Ne.symm hj]
  · simp

/-- Conditional contraction of a strictly forward operator for a given layer family. -/
theorem norm_scaled_flag {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {N : ℕ} (P : Fin N → E →L[ℂ] E) (A : E →L[ℂ] E)
    (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1)
    (hP : ∀ i, ‖P i‖ ≤ 1)
    (hzero : ∀ i j, ¬ j < i → (P i * A) * P j = 0) :
    ‖(∑ i : Fin N, ((s ^ i.val : ℝ) : ℂ) • P i) * A *
      (∑ j : Fin N, (((s ^ j.val)⁻¹ : ℝ) : ℂ) • P j)‖ ≤
      (N : ℝ)^2 * s * ‖A‖ := by
  classical
  rw [Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hb (i j : Fin N) : ‖(P i * A) * P j‖ ≤ ‖A‖ := by
    exact (norm_mul_le _ _).trans <|
      calc
        ‖P i * A‖ * ‖P j‖ ≤ (‖P i‖ * ‖A‖) * ‖P j‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ ‖A‖ * 1 := mul_le_mul
          (by simpa using mul_le_mul_of_nonneg_right (hP i) (norm_nonneg A))
          (hP j) (norm_nonneg _) (norm_nonneg _)
        _ = _ := mul_one _
  convert norm_flag_block_sum (fun i j => (P i * A) * P j) s ‖A‖ hs hs1
    (norm_nonneg A) hb using 2
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]
  by_cases h : j < i
  · simp only [h, if_true, Complex.ofReal_mul]
  · simp [h, hzero i j h]

theorem flag_scale_inverse_reverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {N : ℕ} (P : Fin N → E →L[ℂ] E) (w : Fin N → ℂ)
    (h₀ : ∀ i, w i ≠ 0) (hI : ∑ i, P i = 1)
    (hP : ∀ i j, P i * P j = if i = j then P i else 0) :
    (∑ i, (w i)⁻¹ • P i) * (∑ j, w j • P j) = 1 := by
  simpa only [inv_inv] using
    flag_scale_inverse P (fun i => (w i)⁻¹) (fun i => inv_ne_zero (h₀ i)) hI hP

end FlintA2
#print axioms FlintA2.flag_weight
#print axioms FlintA2.norm_flag_block_sum
#print axioms FlintA2.flag_scale_inverse
#print axioms FlintA2.norm_scaled_flag
#print axioms FlintA2.flag_scale_inverse_reverse
