import Shifts.A3DescendantEnergy
import Shifts.A3FixedStageBudget

/-! Uncompiled two-index generalization of the pinned #11142 good-descendant proof. -/

noncomputable section
namespace A3DescendantEnergy
open scoped InnerProductSpace

variable {E H ι κ κ' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype ι] [Fintype κ] [Fintype κ']

/-- A single set of good descendants works for both frames simultaneously.
Only the orthogonal-copy and normalization inputs of the tower are used. -/
theorem simultaneous_good_descendants_rectangular (U : ι → E →ₗᵢ[ℂ] H)
    (hU : OrthogonalFamily ℂ (fun _ : ι => E) U) (c : ℂ) (hc : c ≠ 0)
    (hn : ‖c⁻¹‖^2 = Fintype.card ι) (x : κ → H) (y : κ' → H) (a : κ → E) (b : κ' → E)
    (hclose : ((∑ j, ‖x j - c • ∑ i, U i (a j)‖^2) +
        ∑ j, ‖y j - c • ∑ i, U i (b j)‖^2) < 1/4096) :
    (Fintype.card ι : ℝ)/2 ≤
      ((Finset.univ.filter fun i : ι =>
        (∑ j, ‖c⁻¹ • ContinuousLinearMap.adjoint (U i).toContinuousLinearMap (x j) - a j‖^2) < 1/256 ∧
        (∑ j, ‖c⁻¹ • ContinuousLinearMap.adjoint (U i).toContinuousLinearMap (y j) - b j‖^2) < 1/256
        ).card : ℝ) := by
  classical
  let ex (i : ι) (j : κ) := ‖c⁻¹ • ContinuousLinearMap.adjoint (U i).toContinuousLinearMap (x j) - a j‖^2
  let ey (i : ι) (j : κ') := ‖c⁻¹ • ContinuousLinearMap.adjoint (U i).toContinuousLinearMap (y j) - b j‖^2
  let X (i : ι) := ∑ j, ex i j
  let Y (i : ι) := ∑ j, ey i j
  have hX (i : ι) : 0 ≤ X i := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hY (i : ι) : 0 ≤ Y i := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hsumX : (∑ i, X i) ≤ (Fintype.card ι : ℝ) *
      ∑ j, ‖x j - c • ∑ i, U i (a j)‖^2 := by
    change (∑ i, ∑ j, ex i j) ≤ _
    rw [Finset.sum_comm, Finset.mul_sum, ← hn]
    exact Finset.sum_le_sum fun j _ => scaled_descendant_deviations U hU c hc (x j) (a j)
  have hsumY : (∑ i, Y i) ≤ (Fintype.card ι : ℝ) *
      ∑ j, ‖y j - c • ∑ i, U i (b j)‖^2 := by
    change (∑ i, ∑ j, ey i j) ≤ _
    rw [Finset.sum_comm, Finset.mul_sum, ← hn]
    exact Finset.sum_le_sum fun j _ => scaled_descendant_deviations U hU c hc (y j) (b j)
  have hsum : (∑ i, (X i+Y i)) ≤ (Fintype.card ι : ℝ) *
      ((∑ j, ‖x j - c • ∑ i, U i (a j)‖^2) +
        ∑ j, ‖y j - c • ∑ i, U i (b j)‖^2) := by
    simpa only [Finset.sum_add_distrib, mul_add] using add_le_add hsumX hsumY
  have hcard : 0 < (Fintype.card ι : ℝ) := by
    rw [← hn]
    exact pow_pos (norm_pos_iff.mpr (inv_ne_zero hc)) _
  have hsmall : ∑ i, (X i+Y i) < (Fintype.card ι : ℝ) / 4096 :=
    hsum.trans_lt (by
      have hh := mul_lt_mul_of_pos_left hclose hcard
      simpa only [mul_one_div] using hh)
  have hs (i : ι) : (Real.sqrt (X i))^2 + (Real.sqrt (Y i))^2 = X i+Y i := by
    rw [Real.sq_sqrt (hX i),Real.sq_sqrt (hY i)]
  have hsmall' : (∑ i, ((Real.sqrt (X i))^2 + (Real.sqrt (Y i))^2)) <
      (Fintype.card ι : ℝ) / 4096 := by simpa only [hs] using hsmall
  have hb := A3FixedStageBudget.good_descendants (fun i => Real.sqrt (X i)) (fun i => Real.sqrt (Y i)) hsmall'
  have hlt (w : ℝ) (hw : 0 ≤ w) : Real.sqrt w < 1/16 ↔ w < 1/256 := by
    have hs := Real.sq_sqrt hw
    have hn := Real.sqrt_nonneg w
    constructor <;> intro h <;> nlinarith
  change (Fintype.card ι : ℝ)/2 ≤ ((Finset.univ.filter fun i => X i < 1/256 ∧ Y i < 1/256).card : ℝ)
  simpa only [hlt _ (hX _),hlt _ (hY _)] using hb

end A3DescendantEnergy


