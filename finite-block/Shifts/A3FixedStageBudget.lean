import Mathlib.Analysis.SpecificLimits.Normed

namespace A3FixedStageBudget

/-- Scalar tail after the detection stage is fixed. -/
theorem fixed_stage_tail {μ : ℝ} (loss : ℕ → ℝ)
    (h0 : ∀ k, 0 ≤ loss k)
    (h : ∀ k, loss k ≤ (μ / 64) * (1 / 2 : ℝ)^k) :
    Summable loss ∧ (∑' k, loss k) ≤ μ / 32 := by
  have hgeo : Summable (fun k : ℕ => (1/2 : ℝ)^k) :=
    summable_geometric_of_norm_lt_one (by norm_num)
  have hbound := hgeo.mul_left (μ/64)
  have hs := Summable.of_nonneg_of_le h0 h hbound
  refine ⟨hs, ?_⟩
  calc
    (∑' k, loss k) ≤ ∑' k, (μ / 64) * (1 / 2 : ℝ)^k := hs.tsum_le_tsum h hbound
    _ = μ / 32 := by
      rw [tsum_mul_left, tsum_geometric_of_norm_lt_one (by norm_num)]
      ring

theorem fixed_stage_positive {μ good blockLoss tailLoss out : ℝ} (hμ : 0 < μ)
    (hg : μ/2 ≤ good) (hb : blockLoss ≤ μ/32) (ht : tailLoss ≤ μ/8)
    (ho : good - blockLoss - tailLoss ≤ out) : 0 < out := by
  linarith

/-- The average of the two squared frame deviations bounds the entire
bad set; one pass discards a descendant if either deviation is too large. -/
theorem good_descendants {ι : Type*} [Fintype ι] (x y : ι → ℝ)
    (h : (∑ j : ι, ((x j)^2 + (y j)^2)) < (Fintype.card ι : ℝ) / 4096) :
    (Fintype.card ι : ℝ) / 2 ≤
      ((Finset.univ.filter (fun j => x j < 1/16 ∧ y j < 1/16)).card : ℝ) := by
  classical
  let good := Finset.univ.filter (fun j : ι => x j < 1/16 ∧ y j < 1/16)
  let bad := Finset.univ.filter (fun j : ι => ¬ (x j < 1/16 ∧ y j < 1/16))
  have hbad (j : ι) (hj : j ∈ bad) : (1/256 : ℝ) ≤ (x j)^2+(y j)^2 := by
    have hh := (Finset.mem_filter.mp hj).2
    push_neg at hh
    by_cases hx : x j < 1/16
    · have hy := hh hx
      nlinarith [sq_nonneg (x j),sq_nonneg (y j - 1/16)]
    · have hx' := le_of_not_gt hx
      nlinarith [sq_nonneg (y j),sq_nonneg (x j - 1/16)]
  have hsum : (bad.card : ℝ) * (1/256 : ℝ) ≤ ∑ j : ι, ((x j)^2+(y j)^2) := by
    calc
      _ = ∑ _j ∈ bad, (1/256 : ℝ) := by simp
      _ ≤ ∑ j ∈ bad, ((x j)^2+(y j)^2) := Finset.sum_le_sum hbad
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ =>
        add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hcards : good.card + bad.card = Fintype.card ι := by
    simpa only [good,bad,Finset.card_univ] using
      (Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset ι))
        (p := fun j => x j < 1/16 ∧ y j < 1/16))
  have hcards' : (good.card : ℝ) + (bad.card : ℝ) = Fintype.card ι := by exact_mod_cast hcards
  change (Fintype.card ι : ℝ)/2 ≤ (good.card : ℝ)
  linarith

/-- The good descendants yield the fixed detection constant in the
averaged ideal pairing. The hypothesis on omitted descendants is only
nonnegativity; taking a zero witness is the intended instance. -/
theorem average_good_pairings {ι : Type*} [Fintype ι] [Nonempty ι]
    (good : Finset ι) {μ : ℝ} (hμ : 0 ≤ μ)
    (hcard : (Fintype.card ι : ℝ)/2 ≤ (good.card : ℝ)) (p : ι → ℝ)
    (hg : ∀ i ∈ good, μ ≤ p i) (hb : ∀ i ∉ good, 0 ≤ p i) :
    μ/2 ≤ (∑ i, p i) / (Fintype.card ι : ℝ) := by
  classical
  have hc : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (le_div_iff₀ hc).mpr
  calc
    μ/2 * (Fintype.card ι : ℝ) = ((Fintype.card ι : ℝ)/2) * μ := by ring
    _ ≤ (good.card : ℝ) * μ := mul_le_mul_of_nonneg_right hcard hμ
    _ = ∑ _i ∈ good, μ := by simp
    _ ≤ ∑ i ∈ good, p i := Finset.sum_le_sum hg
    _ ≤ ∑ i, p i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ hi => hb i hi)

end A3FixedStageBudget

#print axioms A3FixedStageBudget.fixed_stage_tail
#print axioms A3FixedStageBudget.fixed_stage_positive

#print axioms A3FixedStageBudget.good_descendants

#print axioms A3FixedStageBudget.average_good_pairings
