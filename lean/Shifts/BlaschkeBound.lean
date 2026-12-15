import Shifts.Controlled
import Shifts.Models

/-! A direct estimate on Blaschke increments by averaging distinct
translates of the Fourier generator. -/

noncomputable section
namespace Shifts
open scoped InnerProductSpace
open Finset
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {S U V : E ≃ₗᵢ[ℂ] E} {e : E} {q d : ℕ} {c t : ℂ}

theorem period_iterate (h : ∀ x, (U ^ q) x = c • (S ^ d) x) (k : ℕ) (x : E) :
    (U ^ (q * k)) x = c ^ k • (S ^ (d * k)) x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Nat.mul_succ, add_comm (q * k), add_comm (d * k), pow_add U,
      pow_add S, LinearIsometryEquiv.coe_mul, LinearIsometryEquiv.coe_mul,
      Function.comp_apply, Function.comp_apply, h, ih, map_smul, smul_smul, pow_succ']

theorem period_sum_bound (he : FourierGenerator S e) (hu : ‖e‖ = 1)
    (h : ∀ x, (U ^ q) x = c • (S ^ d) x) (hd : 0 < d)
    (N : ℕ) (B : shiftCommutant S) :
    ‖∑ k ∈ range N, (U ^ (q * k)) (B.val e)‖ ≤ Real.sqrt N * ‖B‖ := by
  let a (k : ℕ) := (U ^ (q * k)) e
  have hzero (k l : ℕ) (hne : k ≠ l) : ⟪a k, a l⟫_ℂ = 0 := by
    have hij : ((d * k : ℕ) : ℤ) ≠ ((d * l : ℕ) : ℤ) := by
      exact_mod_cast (show d * k ≠ d * l from fun h' => hne (Nat.eq_of_mul_eq_mul_left hd h'))
    have hh := (he.orthonormal hu).inner_eq_zero hij
    simp only [zpow_natCast] at hh
    simp only [a, period_iterate h, inner_smul_left, inner_smul_right, hh, mul_zero]
  have hn : ‖∑ k ∈ range N, a k‖ = Real.sqrt N := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner]
    have hsum (k : ℕ) (hk : k ∈ range N) : ⟪a k, ∑ l ∈ range N, a l⟫_ℂ = 1 := by
      rw [inner_sum, sum_eq_single_of_mem k hk, inner_self_eq_norm_sq_to_K]
      · simp [a, hu]
      · exact fun l _ hl => hzero k l (Ne.symm hl)
    rw [sum_congr rfl hsum]
    simp
  have heq (k : ℕ) : (U ^ (q * k)) (B.val e) = B.val (a k) := by
    have hh := commute_integer (S := S) (B := B.val) B.property ((d * k : ℕ) : ℤ) e
    rw [zpow_natCast] at hh
    simp only [a, period_iterate h, map_smul, hh]
  simp only [heq, ← map_sum]
  rw [mul_comm, ← hn]
  exact B.val.le_opNorm _

theorem blaschke_variation
    (hv : op V * (1 - t • op U) = t • (1 : E →L[ℂ] E) - op U) (x : E) :
    ‖(op V - 1) x - (op V - 1) (U x)‖ ≤ 2 * ‖t - 1‖ * ‖x‖ := by
  have h : V x - t • V (U x) = t • x - U x := by
    have hh := congrArg (fun A : E →L[ℂ] E => A x) hv
    change V (x - t • U x) = t • x - U x at hh
    rwa [map_sub, map_smul] at hh
  have hh : (op V - 1) x - (op V - 1) (U x) = (t-1) • (x + V (U x)) := by
    change V x - x - (V (U x) - U x) = _
    rw [sub_smul, smul_add, one_smul, sub_eq_iff_eq_add.mp h]
    abel
  rw [hh, norm_smul, mul_comm 2, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (norm_add_le _ _).trans (by rw [V.norm_map, U.norm_map, two_mul])

theorem blaschke_iterate_bound
    (hv : op V * (1 - t • op U) = t • (1 : E →L[ℂ] E) - op U) (x : E) (k : ℕ) :
    ‖(op V - 1) x - (op V - 1) ((U ^ k) x)‖ ≤ k * (2 * ‖t - 1‖ * ‖x‖) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply,
      Nat.cast_succ, add_mul, one_mul]
    have h := blaschke_variation hv ((U ^ k) x)
    rw [LinearIsometryEquiv.norm_map] at h
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ih h)

theorem blaschke_small (he : FourierGenerator S e) (hu : ‖e‖ = 1)
    (h : ∀ x, (U ^ q) x = c • (S ^ d) x) (hd : 0 < d)
    (hv : op V * (1 - t • op U) = t • (1 : E →L[ℂ] E) - op U)
    (N : ℕ) (hN : 0 < N) :
    multiplierSeminorm S e (op V - 1) ≤ 2 * Real.sqrt N / N + q * (N : ℝ) * (2 * ‖t - 1‖) := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  apply multiplier_le S e _ (by positivity)
  intro B
  let x := B.val e
  let F : E →L[ℂ] E := op V - 1
  let y (k : ℕ) := (U ^ (q * k)) x
  have h1 : ‖F (∑ k ∈ range N, y k)‖ ≤ 2 * Real.sqrt N * ‖B‖ := by
    let z := ∑ k ∈ range N, y k
    change ‖V z - z‖ ≤ _
    refine (norm_sub_le _ _).trans ?_
    rw [V.norm_map, ← two_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (period_sum_bound he hu h hd N B) (by norm_num)
  have h2 (k : ℕ) (hk : k ∈ range N) :
      ‖F x - F (y k)‖ ≤ q * (N : ℝ) * (2 * ‖t - 1‖) * ‖B‖ := by
    have hx : ‖x‖ ≤ ‖B‖ := (B.val.le_opNorm e).trans (by rw [hu, mul_one]; exact le_rfl)
    refine (blaschke_iterate_bound hv x (q * k)).trans ?_
    rw [Nat.cast_mul, mul_assoc (q * (N : ℝ))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.le_of_lt (mem_range.mp hk))) (by positivity))
      (mul_le_mul_of_nonneg_left hx (by positivity)) (by positivity) (by positivity)
  have h3 := (norm_sum_le (range N) (fun k => F x - F (y k))).trans (sum_le_sum h2)
  rw [sum_sub_distrib, sum_const, ← map_sum, sum_const, card_range,
    nsmul_eq_mul] at h3
  have h4 := (norm_add_le (F (∑ k ∈ range N, y k))
    (N • F x - F (∑ k ∈ range N, y k))).trans (add_le_add h1 h3)
  rw [add_sub_cancel, ← Nat.cast_smul_eq_nsmul ℂ, norm_smul, Complex.norm_natCast] at h4
  apply le_of_mul_le_mul_left _ hN'
  refine h4.trans_eq ?_
  conv_rhs => rw [← mul_assoc, mul_add, mul_div_cancel₀ _ hN'.ne', add_mul, mul_assoc (N : ℝ)]

theorem multiplier_inverse_difference (S : E ≃ₗᵢ[ℂ] E) (e : E) (V : E ≃ₗᵢ[ℂ] E) :
    multiplierSeminorm S e (op V.symm - 1) = multiplierSeminorm S e (op V - 1) := by
  have h : op V * op V.symm = 1 := by
    ext x
    exact V.apply_symm_apply x
  rw [← multiplier_left_isometry S e V (op V.symm - 1), mul_sub, h, mul_one,
    ← neg_sub, map_neg_eq_map]

/-- The same choice of parameter controls the factor and its inverse. -/
theorem blaschke_small_eps (he : FourierGenerator S e) (hu : ‖e‖ = 1)
    (h : ∀ x, (U ^ q) x = c • (S ^ d) x) (hd : 0 < d)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℂ, ‖t - 1‖ < δ → ∀ V : E ≃ₗᵢ[ℂ] E,
      op V * (1 - t • op U) = t • (1 : E →L[ℂ] E) - op U →
      multiplierSeminorm S e (op V - 1) < ε ∧
      multiplierSeminorm S e (op V.symm - 1) < ε := by
  obtain ⟨m, hm⟩ := exists_nat_gt (4 / ε)
  have hm' : 0 < (m : ℝ) := lt_trans (by positivity) hm
  have hm0 : 0 < m := by exact_mod_cast hm'
  let N := m ^ 2
  have hN : 0 < N := pow_pos hm0 _
  have h1 : 2 * Real.sqrt N / N < ε / 2 := by
    simp only [N, Nat.cast_pow, Real.sqrt_sq hm'.le]
    apply (div_lt_iff₀ (by positivity : 0 < (m : ℝ) ^ 2)).mpr
    have hh := mul_lt_mul_of_pos_right ((div_lt_iff₀ hε).mp hm) hm'
    linarith
  refine ⟨ε / (4 * (q * (N : ℝ) + 1)), by positivity, fun t ht V hv => ?_⟩
  have h2 : q * (N : ℝ) * (2 * ‖t - 1‖) < ε / 2 := by
    have hh := (lt_div_iff₀ (by positivity : 0 < 4 * (q * (N : ℝ) + 1))).mp ht
    linarith [norm_nonneg (t-1)]
  rw [multiplier_inverse_difference, and_self]
  exact (blaschke_small he hu h hd hv N hN).trans_lt ((add_lt_add h1 h2).trans_eq (add_halves ε))

end Shifts
