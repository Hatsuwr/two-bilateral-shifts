import Shifts.A3DescendantEnergy
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-! UNCOMPILED: one-step orthogonal-copy composition and common block pairing.
This does not construct the graph-stage lift or the actual tower. -/
noncomputable section
namespace A3DescendantEnergy
open scoped InnerProductSpace

variable {E H G ι β : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [Fintype ι] [Fintype β]

/-- Descendant copies compose along a finite level, with two orthogonality cases. -/
theorem orthogonal_composite
    (U : ι → E →ₗᵢ[ℂ] H) (V : β → H →ₗᵢ[ℂ] G)
    (hU : OrthogonalFamily ℂ (fun _ : ι => E) U)
    (hV : OrthogonalFamily ℂ (fun _ : β => H) V) :
    OrthogonalFamily ℂ (fun _ : β × ι => E) (fun p => (V p.1).comp (U p.2)) := by
  rintro ⟨b, i⟩ ⟨b', j⟩ hne x y
  change ⟪V b (U i x), V b' (U j y)⟫_ℂ = 0
  by_cases hb : b = b'
  · subst b'
    rw [(V b).inner_map_map]
    exact hU (fun h => hne (congrArg (Prod.mk b) h)) x y
  · exact hV hb (U i x) (U j y)

/-- Balanced levels concatenate their scalar normalizations. -/
theorem balanced_composite
    (U : ι → E →ₗᵢ[ℂ] H) (V : β → H →ₗᵢ[ℂ] G)
    (J : E →ₗᵢ[ℂ] H) (K : H →ₗᵢ[ℂ] G) (c d : ℂ)
    (hJ : ∀ x, J x = c • ∑ i, U i x)
    (hK : ∀ y, K y = d • ∑ b, V b y) (x : E) :
    K (J x) = (d * c) • ∑ p : β × ι, V p.1 (U p.2 x) := by
  rw [hK, hJ, Fintype.sum_prod_type]
  simp only [map_smul, map_sum, ← Finset.smul_sum, smul_smul]

/-- Scalar normalization evolves exactly with the product index. -/
theorem balanced_inverse_norm (c d : ℂ)
    (hc : ‖c⁻¹‖ ^ 2 = (Fintype.card ι : ℝ))
    (hd : ‖d⁻¹‖ ^ 2 = (Fintype.card β : ℝ)) :
    ‖(d * c)⁻¹‖ ^ 2 = (Fintype.card (β × ι) : ℝ) := by
  rw [mul_inv_rev, norm_mul, mul_pow, hc, hd, Fintype.card_prod, Nat.cast_mul, mul_comm]

/-- The block operator is zero on the orthogonal complement of the copies. -/
def copyBlock (U : ι → E →ₗᵢ[ℂ] H) (L : ι → E →L[ℂ] E) : H →L[ℂ] H :=
  ∑ i, (U i).toContinuousLinearMap.comp
    ((L i).comp (ContinuousLinearMap.adjoint (U i).toContinuousLinearMap))

theorem copyBlock_apply (U : ι → E →ₗᵢ[ℂ] H) (L : ι → E →L[ℂ] E) (x : H) :
    copyBlock U L x = ∑ i, U i (L i (ContinuousLinearMap.adjoint (U i).toContinuousLinearMap x)) := by
  simp [copyBlock, ContinuousLinearMap.sum_apply]

theorem copyBlock_norm_le (U : ι → E →ₗᵢ[ℂ] H)
    (hU : OrthogonalFamily ℂ (fun _ : ι => E) U) (L : ι → E →L[ℂ] E)
    (M : ℝ) (hM : 0 ≤ M) (hL : ∀ i, ‖L i‖ ≤ M) : ‖copyBlock U L‖ ≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro x
  let a := fun i => ContinuousLinearMap.adjoint (U i).toContinuousLinearMap x
  have hs : ‖copyBlock U L x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
    rw [copyBlock_apply, mul_pow]
    calc
      _ = ∑ i, ‖L i (a i)‖ ^ 2 := hU.norm_sum (fun i => L i (a i)) Finset.univ
      _ ≤ ∑ i, M ^ 2 * ‖a i‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (((L i).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hL i) (norm_nonneg _))) 2
      _ = M ^ 2 * ∑ i, ‖a i‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (adjoint_energy U hU x) (sq_nonneg _)
  by_contra! h
  have hh : 0 < (‖copyBlock U L x‖ - M * ‖x‖) *
      (‖copyBlock U L x‖ + M * ‖x‖) := by
    apply mul_pos (sub_pos.mpr h)
    have hm : 0 ≤ M * ‖x‖ := mul_nonneg hM (norm_nonneg _)
    linarith
  nlinarith only [hs, hh]

theorem copyBlock_sub (U : ι → E →ₗᵢ[ℂ] H) (L R : ι → E →L[ℂ] E) :
    copyBlock U L - copyBlock U R = copyBlock U (fun i => L i - R i) := by
  ext x
  simp only [ContinuousLinearMap.sub_apply, copyBlock_apply, ← Finset.sum_sub_distrib, map_sub]

/-- Flattening two levels of ideal blocks gives exactly the block on the composite copies. -/
theorem copyBlock_nested
    (U : ι → E →ₗᵢ[ℂ] H) (V : β → H →ₗᵢ[ℂ] G)
    [CompleteSpace G] (L : β → ι → E →L[ℂ] E) :
    copyBlock V (fun b => copyBlock U (L b)) =
      copyBlock (fun p : β × ι => (V p.1).comp (U p.2)) (fun p => L p.1 p.2) := by
  ext x
  rw [copyBlock_apply, copyBlock_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b hb
  rw [copyBlock_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  change V b (U i (L b i (ContinuousLinearMap.adjoint (U i).toContinuousLinearMap
      (ContinuousLinearMap.adjoint (V b).toContinuousLinearMap x)))) =
    V b (U i (L b i (ContinuousLinearMap.adjoint
      ((V b).toContinuousLinearMap.comp (U i).toContinuousLinearMap) x)))
  simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply]

/-- Max previous error plus new lift error, not the sum of the sibling errors. -/
theorem copyBlock_lift_error (U : ι → E →ₗᵢ[ℂ] H)
    (hU : OrthogonalFamily ℂ (fun _ : ι => E) U)
    (L R : ι → E →L[ℂ] E) (lift : H →L[ℂ] H) (δ γ : ℝ) (hδ : 0 ≤ δ)
    (hLR : ∀ i, ‖L i - R i‖ ≤ δ) (hlift : ‖lift - copyBlock U L‖ ≤ γ) :
    ‖lift - copyBlock U R‖ ≤ γ + δ := by
  calc
    _ = ‖(lift - copyBlock U L) + (copyBlock U L - copyBlock U R)‖ := by
      rw [sub_add_sub_cancel]
    _ ≤ ‖lift - copyBlock U L‖ + ‖copyBlock U L - copyBlock U R‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hlift (by
      rw [copyBlock_sub]
      exact copyBlock_norm_le U hU _ δ hδ hLR)

theorem copyBlock_inner (U : ι → E →ₗᵢ[ℂ] H) (L : ι → E →L[ℂ] E) (x y : H) :
    ⟪copyBlock U L x, y⟫_ℂ =
      ∑ i, ⟪L i (ContinuousLinearMap.adjoint (U i).toContinuousLinearMap x),
        ContinuousLinearMap.adjoint (U i).toContinuousLinearMap y⟫_ℂ := by
  rw [copyBlock_apply, sum_inner]
  apply Finset.sum_congr rfl
  intro i hi
  exact (ContinuousLinearMap.adjoint_inner_right (U i).toContinuousLinearMap _ _).symm

/-- Entrywise exact payoff for the balanced scaled pullbacks. The common
factor becomes 1/card ι for the balanced tower weight. -/
theorem copyBlock_inner_scaled (U : ι → E →ₗᵢ[ℂ] H) (L : ι → E →L[ℂ] E)
    (c : ℂ) (hc : c ≠ 0) (x y : H) :
    ⟪copyBlock U L x, y⟫_ℂ =
      ((starRingEnd ℂ) c * c) * ∑ i,
        ⟪L i (c⁻¹ • ContinuousLinearMap.adjoint (U i).toContinuousLinearMap x),
          c⁻¹ • ContinuousLinearMap.adjoint (U i).toContinuousLinearMap y⟫_ℂ := by
  rw [copyBlock_inner, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  let a := ContinuousLinearMap.adjoint (U i).toContinuousLinearMap x
  let b := ContinuousLinearMap.adjoint (U i).toContinuousLinearMap y
  have hs (v : E) : c • (c⁻¹ • v) = v := by rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
  change ⟪L i a,b⟫_ℂ =
    ((starRingEnd ℂ) c * c) * ⟪L i (c⁻¹ • a),c⁻¹ • b⟫_ℂ
  conv_lhs => rw [← hs a, ← hs b, map_smul, inner_smul_left, inner_smul_right]
  rw [mul_assoc]

/-- A whole family of weighted matrix coefficients inherits the same
common scaling. This is the exact block payoff identity before taking Re. -/
theorem copyBlock_weighted_pair_scaled {κ : Type*} [Fintype κ]
    (U : ι → E →ₗᵢ[ℂ] H) (L : ι → E →L[ℂ] E)
    (c : ℂ) (hc : c ≠ 0) (a : κ → ℂ) (x y : κ → H) :
    (∑ j, a j * ⟪copyBlock U L (x j), y j⟫_ℂ) =
      ((starRingEnd ℂ) c * c) * ∑ i, ∑ j, a j *
        ⟪L i (c⁻¹ • ContinuousLinearMap.adjoint (U i).toContinuousLinearMap (x j)),
          c⁻¹ • ContinuousLinearMap.adjoint (U i).toContinuousLinearMap (y j)⟫_ℂ := by
  let q (i : ι) (j : κ) :=
    ⟪L i (c⁻¹ • ContinuousLinearMap.adjoint (U i).toContinuousLinearMap (x j)),
      c⁻¹ • ContinuousLinearMap.adjoint (U i).toContinuousLinearMap (y j)⟫_ℂ
  let m : ℂ := (starRingEnd ℂ) c * c
  calc
    _ = ∑ j, a j * (m * ∑ i, q i j) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact congrArg (fun z : ℂ => a j * z) (copyBlock_inner_scaled U L c hc (x j) (y j))
    _ = m * ∑ j, ∑ i, a j * q i j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [← mul_assoc, mul_comm (a j) m, mul_assoc, Finset.mul_sum]
    _ = _ := by rw [Finset.sum_comm]

end A3DescendantEnergy

