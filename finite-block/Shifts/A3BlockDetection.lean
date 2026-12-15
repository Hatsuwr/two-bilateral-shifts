import Shifts.A3ProjectionLoss
import Shifts.A3CopyGlue
import Shifts.A3FixedStageBudget
import Mathlib.Data.Complex.BigOperators

noncomputable section
namespace Shifts
open scoped InnerProductSpace

variable {E H ι : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype ι] [Nonempty ι] {m n : ℕ}

/-- Unit Frobenius weights, norm-bounded input columns, and a Bessel output
frame give the square-root rank operator-error bound. -/
theorem a3_pair_le_sqrt_card_mul_norm
    (w : Fin m × Fin n → ℂ) (B : H →L[ℂ] H)
    (X : Fin m → H) (Y : Fin n → H) (hX : ∀ i, ‖X i‖ ≤ 1) (hY : A3Bessel Y)
    (hw : (∑ p, ‖w p‖ ^ 2) = 1) :
    ‖a3WeightedPair w B X Y‖ ≤ ‖B‖ * Real.sqrt (m : ℝ) := by
  have hzero : A3Bessel (fun _ : Fin m => (0 : H)) := by
    intro z
    simp
  have hsum : (∑ i, ‖X i - (0 : H)‖ ^ 2) ≤ (Real.sqrt (m : ℝ)) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    simp only [sub_zero]
    calc
      _ ≤ ∑ i : Fin m, (1 : ℝ) ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hX i) _
      _ = _ := by simp
  have hy : (∑ i, ‖Y i - Y i‖ ^ 2) ≤ (0 : ℝ) ^ 2 := by simp
  simpa [a3WeightedPair] using
    a3_weighted_pair_sub_le w B X (fun _ => 0) Y Y hzero hY hw
      (Real.sqrt (m : ℝ)) 0 (Real.sqrt_nonneg _) le_rfl hsum hy

theorem a3_pair_operator_sub (w : Fin m × Fin n → ℂ) (B C : H →L[ℂ] H)
    (X : Fin m → H) (Y : Fin n → H) :
    a3WeightedPair w (B - C) X Y =
      a3WeightedPair w B X Y - a3WeightedPair w C X Y := by
  simp only [a3WeightedPair, ContinuousLinearMap.sub_apply, inner_sub_left, mul_sub,
    Finset.sum_sub_distrib]

/-- The inverse squared norm normalization determines the scalar payoff. -/
theorem a3_balanced_payoff_factor (c : ℂ) (N : ℕ)
    (h : ‖c⁻¹‖ ^ 2 = (N : ℝ)) :
    (starRingEnd ℂ) c * c = (((N : ℝ)⁻¹) : ℂ) := by
  have h' : (‖c‖ ^ 2)⁻¹ = (N : ℝ) := by
    simpa only [norm_inv, inv_pow] using h
  have h'' : ‖c‖ ^ 2 = (N : ℝ)⁻¹ := by rw [← h', inv_inv]
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h'']
  exact Complex.ofReal_inv _

/-- One terminal stage: exact balanced block payoffs plus a small original
operator-norm error retain a fixed positive detector margin on projected frames. -/
theorem a3_lifted_block_detection
    (U : ι → E →ₗᵢ[ℂ] H) (L : ι → E →L[ℂ] E) (B : H →L[ℂ] H)
    (c : ℂ) (hc : c ≠ 0)
    (hcscale : (starRingEnd ℂ) c * c = (((Fintype.card ι : ℝ)⁻¹) : ℂ))
    (w : Fin m × Fin n → ℂ) (X : Fin m → H) (Y : Fin n → H)
    (hX : ∀ i, ‖X i‖ ≤ 1) (hY : A3Bessel Y) (hw : (∑ p, ‖w p‖ ^ 2) = 1)
    (good : Finset ι) (μ : ℝ) (hμ : 0 ≤ μ)
    (hcard : (Fintype.card ι : ℝ)/2 ≤ (good.card : ℝ))
    (p : ι → ℝ)
    (hp : ∀ i, p i = (a3WeightedPair w (L i)
      (fun j => c⁻¹ • ContinuousLinearMap.adjoint (U i).toContinuousLinearMap (X j))
      (fun j => c⁻¹ • ContinuousLinearMap.adjoint (U i).toContinuousLinearMap (Y j))).re)
    (hg : ∀ i ∈ good, μ ≤ p i) (hb : ∀ i ∉ good, 0 ≤ p i)
    (he : ‖B - A3DescendantEnergy.copyBlock U L‖ * Real.sqrt (m : ℝ) ≤ μ/32) :
    15 * μ/32 ≤ (a3WeightedPair w B X Y).re := by
  let Q := A3DescendantEnergy.copyBlock U L
  have hq := A3DescendantEnergy.copyBlock_weighted_pair_scaled U L c hc w
    (fun j => X j.1) (fun j => Y j.2)
  have hq' : (a3WeightedPair w Q X Y).re = (∑ i, p i) / (Fintype.card ι : ℝ) := by
    change (∑ j, w j * ⟪Q (X j.1), Y j.2⟫_ℂ).re = _
    have hcr : (((starRingEnd ℂ) c * c)).re = (Fintype.card ι : ℝ)⁻¹ := by
      rw [hcscale, ← Complex.ofReal_inv, Complex.ofReal_re]
    have hci : (((starRingEnd ℂ) c * c)).im = 0 := by
      rw [hcscale, ← Complex.ofReal_inv, Complex.ofReal_im]
    rw [hq, Complex.mul_re, hcr, hci, zero_mul, sub_zero]
    simp only [hp, a3WeightedPair, Complex.re_sum, div_eq_mul_inv, mul_comm]
  have hgood := A3FixedStageBudget.average_good_pairings good hμ hcard p hg hb
  rw [← hq'] at hgood
  have hs := a3_pair_le_sqrt_card_mul_norm w (B - Q) X Y hX hY hw
  rw [a3_pair_operator_sub] at hs
  have hre := Complex.abs_re_le_norm (a3WeightedPair w B X Y - a3WeightedPair w Q X Y)
  rw [Complex.sub_re] at hre
  rcases abs_le.mp (hre.trans (hs.trans he)) with ⟨hl, _⟩
  linarith

/-- Select local tests only on good leaves, use zero on the others, and
invoke the actual tower lift once. -/
theorem a3_lifted_detection_of_leaf_exists
    (U : ι → E →ₗᵢ[ℂ] H) (A : Set (H →L[ℂ] H))
    (c : ℂ) (hc : c ≠ 0)
    (hcscale : (starRingEnd ℂ) c * c = (((Fintype.card ι : ℝ)⁻¹) : ℂ))
    (w : Fin m × Fin n → ℂ) (X : Fin m → H) (Y : Fin n → H)
    (hX : ∀ i, ‖X i‖ ≤ 1) (hY : A3Bessel Y) (hw : (∑ p, ‖w p‖ ^ 2) = 1)
    (good : Finset ι) (μ : ℝ) (hμ : 0 ≤ μ)
    (hcard : (Fintype.card ι : ℝ)/2 ≤ (good.card : ℝ))
    (hgood : ∀ i ∈ good, ∃ B : E →L[ℂ] E, ‖B‖ ≤ 1 ∧
      μ ≤ (a3WeightedPair w B
        (fun j => c⁻¹ • ContinuousLinearMap.adjoint (U i).toContinuousLinearMap (X j))
        (fun j => c⁻¹ • ContinuousLinearMap.adjoint (U i).toContinuousLinearMap (Y j))).re)
    (hlift : ∀ L : ι → E →L[ℂ] E, (∀ i, ‖L i‖ ≤ 1) →
      ∃ B ∈ A, ‖B‖ ≤ 1 ∧
        ‖B - A3DescendantEnergy.copyBlock U L‖ * Real.sqrt (m : ℝ) ≤ μ/32) :
    ∃ B ∈ A, ‖B‖ ≤ 1 ∧ 15 * μ/32 ≤ (a3WeightedPair w B X Y).re := by
  classical
  let L (i : ι) : E →L[ℂ] E := if hi : i ∈ good then (hgood i hi).choose else 0
  have hL (i : ι) : ‖L i‖ ≤ 1 := by
    by_cases hi : i ∈ good
    · simpa only [L, dif_pos hi] using (hgood i hi).choose_spec.1
    · simp [L, hi]
  let p (i : ι) : ℝ := (a3WeightedPair w (L i)
      (fun j => c⁻¹ • ContinuousLinearMap.adjoint (U i).toContinuousLinearMap (X j))
      (fun j => c⁻¹ • ContinuousLinearMap.adjoint (U i).toContinuousLinearMap (Y j))).re
  have hpG (i : ι) (hi : i ∈ good) : μ ≤ p i := by
    simpa only [p, L, dif_pos hi] using (hgood i hi).choose_spec.2
  have hpB (i : ι) (hi : i ∉ good) : 0 ≤ p i := by
    simp [p, L, hi, a3WeightedPair]
  obtain ⟨B, hBA, hB, he⟩ := hlift L hL
  exact ⟨B, hBA, hB,
    a3_lifted_block_detection U L B c hc hcscale w X Y hX hY hw
      good μ hμ hcard p (fun _ => rfl) hpG hpB he⟩

end Shifts

#print axioms Shifts.a3_pair_le_sqrt_card_mul_norm
#print axioms Shifts.a3_pair_operator_sub
#print axioms Shifts.a3_lifted_block_detection

#print axioms Shifts.a3_lifted_detection_of_leaf_exists

#print axioms Shifts.a3_balanced_payoff_factor
