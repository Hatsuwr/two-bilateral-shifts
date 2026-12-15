import Shifts.B5GramColumnExtension

noncomputable section
namespace Shifts
open Set Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

theorem b5_hilbertBasis_dense_span {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {ι : Type*} (b : HilbertBasis ι ℂ F) : Dense (Submodule.span ℂ (range b) : Set F) :=
  dense_iff_closure_eq.mpr (by rw [← Submodule.topologicalClosure_coe, b.dense_span]; rfl)

/-- A bounded operator with projection-type column Gram identities is
self-adjoint and idempotent on the whole fibre. -/
theorem b5_gram_operator_projection
    (b : HilbertBasis ℕ ℂ B6CountableFibre) (P : B6CountableFibre →L[ℂ] B6CountableFibre)
    (h : ∀ i j, ⟪P (b i), P (b j)⟫_ℂ = ⟪b i, P (b j)⟫_ℂ) :
    ContinuousLinearMap.adjoint P = P ∧ P.comp P = P := by
  have hd := b5_hilbertBasis_dense_span b
  have ha : ContinuousLinearMap.adjoint P = P := by
    apply ContinuousLinearMap.ext_on hd
    rintro _ ⟨j,rfl⟩
    apply b.repr.injective
    ext i
    rw [b.repr_apply_apply, b.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right]
    calc
      ⟪P (b i), b j⟫_ℂ = conj ⟪b j, P (b i)⟫_ℂ := (inner_conj_symm _ _).symm
      _ = conj ⟪P (b j), P (b i)⟫_ℂ := congrArg conj (h j i).symm
      _ = ⟪P (b i), P (b j)⟫_ℂ := inner_conj_symm _ _
      _ = ⟪b i, P (b j)⟫_ℂ := h i j
  refine ⟨ha, ?_⟩
  apply ContinuousLinearMap.ext_on hd
  rintro _ ⟨j,rfl⟩
  apply b.repr.injective
  ext i
  rw [b.repr_apply_apply, b.repr_apply_apply]
  change ⟪b i, P (P (b j))⟫_ℂ = ⟪b i, P (b j)⟫_ℂ
  calc
    _ = ⟪ContinuousLinearMap.adjoint P (b i), P (b j)⟫_ℂ :=
      (ContinuousLinearMap.adjoint_inner_left P _ _).symm
    _ = _ := by rw [ha, h]

/-- Pointwise realization for each transported projection, including
strong a.e. measurability on every fixed vector. -/
theorem b5_projection_field {r : ℕ} {a₀ : Fin r} (M : B6CircleSplit r a₀) (a : Fin r) :
    ∃ A : UnitAddCircle → (B6CountableFibre →L[ℂ] B6CountableFibre),
      (∀ᵐ y ∂circleHaar, ‖A y‖ ≤ 1 ∧ ContinuousLinearMap.adjoint (A y) = A y ∧
        (A y).comp (A y) = A y) ∧
      (∀ g : B6CircleL2, ∀ᵐ y ∂circleHaar, M.P a g y = A y (g y)) ∧
      (∀ v : B6CountableFibre, AEStronglyMeasurable (fun y => A y v) circleHaar) := by
  classical
  let b := b5_fibreBasis
  let p (y : UnitAddCircle) (j : ℕ) := M.P a (b5_constBasis j) y
  let good (y : UnitAddCircle) : Prop := ∀ i j, ⟪p y i,p y j⟫_ℂ = ⟪b i,p y j⟫_ℂ
  let A (y : UnitAddCircle) : B6CountableFibre →L[ℂ] B6CountableFibre :=
    if h : good y then (b5_gram_columns_extend b (p y) h).choose else 0
  have hg : ∀ᵐ y ∂circleHaar, good y := (b5_projected_columns_gram M).mono (fun y hy => hy a)
  have hA (y : UnitAddCircle) (h : good y) : ‖A y‖ ≤ 1 ∧ ∀ j, A y (b j) = p y j := by
    dsimp only [A]
    rw [dif_pos h]
    exact (b5_gram_columns_extend b (p y) h).choose_spec
  have hproj (y : UnitAddCircle) (h : good y) :
      ContinuousLinearMap.adjoint (A y) = A y ∧ (A y).comp (A y) = A y := by
    apply b5_gram_operator_projection b
    intro i j
    rw [(hA y h).2 i, (hA y h).2 j, h i j]
  have hrep (g : B6CircleL2) : ∀ᵐ y ∂circleHaar, M.P a g y = A y (g y) := by
    have hc (j : ℕ) : ∀ᵐ y ∂circleHaar, ⟪b j, M.P a g y⟫_ℂ = ⟪p y j, g y⟫_ℂ := by
      have hp := b5_ae_adjoint_pairing_of_circle_commute M.Z M.z_apply (M.P a)
        (M.p_commute a) (b5_constBasis j) g
      rw [b5_projection_adjoint] at hp
      filter_upwards [hp, b5_constBasis_ae j] with y hy hconst
      exact (congrArg (fun z : B6CountableFibre => ⟪z,M.P a g y⟫_ℂ) hconst).symm.trans hy
    filter_upwards [hg, ae_all_iff.mpr hc] with y hy hcy
    apply b.repr.injective
    ext j
    rw [b.repr_apply_apply, b.repr_apply_apply, hcy j]
    rw [← ContinuousLinearMap.adjoint_inner_left, (hproj y hy).1, (hA y hy).2 j]
  refine ⟨A, hg.mono (fun y hy => ⟨(hA y hy).1, hproj y hy⟩), hrep, ?_⟩
  intro v
  let g : B6CircleL2 := Lp.const 2 circleHaar v
  have heq : (fun y => M.P a g y) =ᵐ[circleHaar] fun y => A y v := by
    filter_upwards [hrep g, Lp.coeFn_const 2 circleHaar v] with y h1 h2
    exact h1.trans (congrArg (A y) h2)
  exact (Lp.aestronglyMeasurable (M.P a g)).congr heq

end Shifts
