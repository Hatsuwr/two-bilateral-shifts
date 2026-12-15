import Shifts.B5ProjectionField

noncomputable section
namespace Shifts
open Set Filter MeasureTheory
open scoped InnerProductSpace

abbrev B5FibreOp := B6CountableFibre →L[ℂ] B6CountableFibre

def b5_unitaryOperator (U : B6CircleL2 ≃ₗᵢ[ℂ] B6CircleL2) :
    B6CircleL2 →L[ℂ] B6CircleL2 := U.toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem b5_unitaryOperator_apply (U : B6CircleL2 ≃ₗᵢ[ℂ] B6CircleL2) (g : B6CircleL2) :
    b5_unitaryOperator U g = U g := rfl

theorem b5_unitaryOperator_adjoint (U : B6CircleL2 ≃ₗᵢ[ℂ] B6CircleL2) :
    ContinuousLinearMap.adjoint (b5_unitaryOperator U) = b5_unitaryOperator U.symm :=
  U.adjoint_eq_symm

theorem b5_unitary_inverse_commute (Z U : B6CircleL2 ≃ₗᵢ[ℂ] B6CircleL2)
    (h : ∀ g, U (Z g) = Z (U g)) (g : B6CircleL2) :
    U.symm (Z g) = Z (U.symm g) := by
  apply U.injective
  rw [U.apply_symm_apply, h, U.apply_symm_apply]

theorem b5_unitary_columns_gram
    (Z U : B6CircleL2 ≃ₗᵢ[ℂ] B6CircleL2)
    (hZ : ∀ g : B6CircleL2, Z g =ᵐ[circleHaar] fun y => circleCoord y • g y)
    (hU : ∀ g, U (Z g) = Z (U g)) :
    ∀ᵐ y ∂circleHaar, ∀ i j, ⟪U (b5_constBasis i) y,U (b5_constBasis j) y⟫_ℂ =
      ⟪b5_fibreBasis i,b5_fibreBasis j⟫_ℂ := by
  have hh (i j : ℕ) : ∀ᵐ y ∂circleHaar,
      ⟪U (b5_constBasis i) y,U (b5_constBasis j) y⟫_ℂ = ⟪b5_fibreBasis i,b5_fibreBasis j⟫_ℂ := by
    have h := b5_ae_adjoint_pairing_of_circle_commute Z hZ (b5_unitaryOperator U)
      (fun g => hU g) (U (b5_constBasis i)) (b5_constBasis j)
    rw [b5_unitaryOperator_adjoint] at h
    simp only [b5_unitaryOperator_apply, LinearIsometryEquiv.symm_apply_apply] at h
    filter_upwards [h,b5_constBasis_ae i,b5_constBasis_ae j] with y h1 h2 h3
    exact h1.trans (congrArg₂ (fun v w : B6CountableFibre => ⟪v,w⟫_ℂ) h2 h3)
  exact ae_all_iff.mpr (fun i => ae_all_iff.mpr (hh i))

theorem b5_orthonormal_columns_extend (b : HilbertBasis ℕ ℂ B6CountableFibre)
    (p : ℕ → B6CountableFibre) (h : ∀ i j, ⟪p i,p j⟫_ℂ = ⟪b i,b j⟫_ℂ) :
    ∃ A : B5FibreOp, ‖A‖ ≤ 1 ∧ ∀ j, A (b j) = p j := by
  apply b5_columns_extend_of_bound b p
  intro c
  have hh : ⟪Finsupp.linearCombination ℂ p c,Finsupp.linearCombination ℂ p c⟫_ℂ =
      ⟪Finsupp.linearCombination ℂ b c,Finsupp.linearCombination ℂ b c⟫_ℂ := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, h]
  have hn := congrArg (RCLike.re (K := ℂ)) hh
  rw [← norm_sq_eq_re_inner (𝕜 := ℂ), ← norm_sq_eq_re_inner (𝕜 := ℂ)] at hn
  nlinarith [norm_nonneg (Finsupp.linearCombination ℂ p c), norm_nonneg (Finsupp.linearCombination ℂ b c)]

theorem b5_operator_adj_by_columns (b : HilbertBasis ℕ ℂ B6CountableFibre) (A B : B5FibreOp)
    (h : ∀ i j, ⟪b i,A (b j)⟫_ℂ = ⟪B (b i),b j⟫_ℂ) :
    ContinuousLinearMap.adjoint A = B := by
  apply ContinuousLinearMap.ext_on (b5_hilbertBasis_dense_span b)
  rintro _ ⟨i,rfl⟩
  apply b.repr.injective
  ext j
  rw [b.repr_apply_apply, b.repr_apply_apply]
  have hh : ⟪ContinuousLinearMap.adjoint A (b i), b j⟫_ℂ = ⟪B (b i), b j⟫_ℂ := by
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact h i j
  calc
    _ = starRingEnd ℂ ⟪ContinuousLinearMap.adjoint A (b i), b j⟫_ℂ := (inner_conj_symm _ _).symm
    _ = starRingEnd ℂ ⟪B (b i), b j⟫_ℂ := congrArg (starRingEnd ℂ) hh
    _ = _ := inner_conj_symm _ _

theorem b5_orthonormal_operator_leftInverse (b : HilbertBasis ℕ ℂ B6CountableFibre)
    (A B : B5FibreOp) (ha : ContinuousLinearMap.adjoint A = B)
    (h : ∀ i j, ⟪A (b i),A (b j)⟫_ℂ = ⟪b i,b j⟫_ℂ) :
    B.comp A = ContinuousLinearMap.id ℂ B6CountableFibre := by
  apply ContinuousLinearMap.ext_on (b5_hilbertBasis_dense_span b)
  rintro _ ⟨j,rfl⟩
  apply b.repr.injective
  ext i
  rw [b.repr_apply_apply, b.repr_apply_apply]
  change ⟪b i,B (A (b j))⟫_ℂ = ⟪b i,b j⟫_ℂ
  rw [← ha, ContinuousLinearMap.adjoint_inner_right, h]

/-- A commuting unitary and its inverse act through mutually inverse
pointwise bounded maps. Both maps agree with actual L² representatives
on every L² vector, with an a.e. exceptional set per vector. -/
theorem b5_unitary_field
    (Z U : B6CircleL2 ≃ₗᵢ[ℂ] B6CircleL2)
    (hZ : ∀ g : B6CircleL2, Z g =ᵐ[circleHaar] fun y => circleCoord y • g y)
    (hU : ∀ g, U (Z g) = Z (U g)) :
    ∃ A R : UnitAddCircle → B5FibreOp,
      (∀ᵐ y ∂circleHaar, (R y).comp (A y) = ContinuousLinearMap.id ℂ B6CountableFibre ∧
        (A y).comp (R y) = ContinuousLinearMap.id ℂ B6CountableFibre) ∧
      (∀ g : B6CircleL2, ∀ᵐ y ∂circleHaar, U g y = A y (g y)) ∧
      (∀ g : B6CircleL2, ∀ᵐ y ∂circleHaar, U.symm g y = R y (g y)) := by
  classical
  let b := b5_fibreBasis
  let q (y : UnitAddCircle) (j : ℕ) := U (b5_constBasis j) y
  let t (y : UnitAddCircle) (j : ℕ) := U.symm (b5_constBasis j) y
  let Gq (y : UnitAddCircle) : Prop := ∀ i j, ⟪q y i,q y j⟫_ℂ = ⟪b i,b j⟫_ℂ
  let Gt (y : UnitAddCircle) : Prop := ∀ i j, ⟪t y i,t y j⟫_ℂ = ⟪b i,b j⟫_ℂ
  let A (y : UnitAddCircle) : B5FibreOp :=
    if h : Gq y then (b5_orthonormal_columns_extend b (q y) h).choose else 0
  let R (y : UnitAddCircle) : B5FibreOp :=
    if h : Gt y then (b5_orthonormal_columns_extend b (t y) h).choose else 0
  have hq : ∀ᵐ y ∂circleHaar, Gq y := b5_unitary_columns_gram Z U hZ hU
  have ht : ∀ᵐ y ∂circleHaar, Gt y :=
    b5_unitary_columns_gram Z U.symm hZ (b5_unitary_inverse_commute Z U hU)
  have hA (y : UnitAddCircle) (h : Gq y) (j : ℕ) : A y (b j) = q y j := by
    dsimp only [A]
    rw [dif_pos h]
    exact (b5_orthonormal_columns_extend b (q y) h).choose_spec.2 j
  have hR (y : UnitAddCircle) (h : Gt y) (j : ℕ) : R y (b j) = t y j := by
    dsimp only [R]
    rw [dif_pos h]
    exact (b5_orthonormal_columns_extend b (t y) h).choose_spec.2 j
  have hp (f g : B6CircleL2) : ∀ᵐ y ∂circleHaar, ⟪f y,U g y⟫_ℂ = ⟪U.symm f y,g y⟫_ℂ := by
    have h := b5_ae_adjoint_pairing_of_circle_commute Z hZ (b5_unitaryOperator U)
      (fun g => hU g) f g
    rw [b5_unitaryOperator_adjoint] at h
    exact h
  have hp' (f g : B6CircleL2) : ∀ᵐ y ∂circleHaar, ⟪f y,U.symm g y⟫_ℂ = ⟪U f y,g y⟫_ℂ := by
    have h := b5_ae_adjoint_pairing_of_circle_commute Z hZ (b5_unitaryOperator U.symm)
      (fun g => b5_unitary_inverse_commute Z U hU g) f g
    rw [b5_unitaryOperator_adjoint, LinearIsometryEquiv.symm_symm] at h
    exact h
  have hadj : ∀ᵐ y ∂circleHaar, ContinuousLinearMap.adjoint (A y) = R y := by
    have h (i j : ℕ) : ∀ᵐ y ∂circleHaar, ⟪b i,q y j⟫_ℂ = ⟪t y i,b j⟫_ℂ := by
      filter_upwards [hp (b5_constBasis i) (b5_constBasis j),
        b5_constBasis_ae i, b5_constBasis_ae j] with y h1 h2 h3
      calc
        _ = ⟪b5_constBasis i y,q y j⟫_ℂ :=
          (congrArg (fun z : B6CountableFibre => ⟪z,q y j⟫_ℂ) h2).symm
        _ = ⟪t y i,b5_constBasis j y⟫_ℂ := h1
        _ = _ := congrArg (fun z : B6CountableFibre => ⟪t y i,z⟫_ℂ) h3
    filter_upwards [hq,ht,ae_all_iff.mpr (fun i => ae_all_iff.mpr (h i))] with y hqy hty hy
    apply b5_operator_adj_by_columns b
    intro i j
    rw [hA y hqy, hR y hty]
    exact hy i j
  have hback : ∀ᵐ y ∂circleHaar, ContinuousLinearMap.adjoint (R y) = A y := by
    filter_upwards [hadj] with y hy
    rw [← hy, ContinuousLinearMap.adjoint_adjoint]
  refine ⟨A,R,?_,?_,?_⟩
  · filter_upwards [hq,ht,hadj,hback] with y hqy hty hy hz
    refine ⟨b5_orthonormal_operator_leftInverse b _ _ hy ?_,
      b5_orthonormal_operator_leftInverse b _ _ hz ?_⟩
    · intro i j
      rw [hA y hqy, hA y hqy]
      exact hqy i j
    · intro i j
      rw [hR y hty, hR y hty]
      exact hty i j
  · intro g
    have h (j : ℕ) : ∀ᵐ y ∂circleHaar, ⟪b j,U g y⟫_ℂ = ⟪t y j,g y⟫_ℂ := by
      filter_upwards [hp (b5_constBasis j) g, b5_constBasis_ae j] with y h1 h2
      exact (congrArg (fun z : B6CountableFibre => ⟪z,U g y⟫_ℂ) h2).symm.trans h1
    filter_upwards [ht,hadj,ae_all_iff.mpr h] with y hty hy hz
    apply b.repr.injective
    ext j
    rw [b.repr_apply_apply,b.repr_apply_apply,hz j,← ContinuousLinearMap.adjoint_inner_left,hy,hR y hty]
  · intro g
    have h (j : ℕ) : ∀ᵐ y ∂circleHaar, ⟪b j,U.symm g y⟫_ℂ = ⟪q y j,g y⟫_ℂ := by
      filter_upwards [hp' (b5_constBasis j) g, b5_constBasis_ae j] with y h1 h2
      exact (congrArg (fun z : B6CountableFibre => ⟪z,U.symm g y⟫_ℂ) h2).symm.trans h1
    filter_upwards [hq,hback,ae_all_iff.mpr h] with y hqy hy hz
    apply b.repr.injective
    ext j
    rw [b.repr_apply_apply,b.repr_apply_apply,hz j,← ContinuousLinearMap.adjoint_inner_left,hy,hA y hqy]

end Shifts
