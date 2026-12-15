import Shifts.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uncompiled A3 projection-loss draft. Flat sums are over Fin m × Fin n. -/
noncomputable section
namespace Shifts
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {m n : ℕ}

def A3Bessel {ι : Type*} [Fintype ι] (v : ι → E) : Prop :=
  ∀ z : E, (∑ i, ‖⟪v i, z⟫_ℂ‖ ^ 2) ≤ ‖z‖ ^ 2

theorem a3_bessel_orthonormal {ι : Type*} [Fintype ι] {v : ι → E}
    (hv : Orthonormal ℂ v) : A3Bessel v := by
  intro z
  exact hv.sum_inner_products_le (s := Finset.univ) z

/-- A self-adjoint contraction maps a Bessel family of bound one to another. -/
theorem a3_bessel_of_selfAdjoint_contraction {ι : Type*} [Fintype ι] {v : ι → E}
    (h : A3Bessel v) (Q : E →L[ℂ] E) (hQ : ContinuousLinearMap.adjoint Q = Q)
    (hc : ∀ z, ‖Q z‖ ≤ ‖z‖) : A3Bessel (fun i => Q (v i)) := by
  intro z
  calc
    _ = ∑ i, ‖⟪v i, Q z⟫_ℂ‖ ^ 2 := by
      simp only [← ContinuousLinearMap.adjoint_inner_right Q, hQ]
    _ ≤ ‖Q z‖ ^ 2 := h _
    _ ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hc _) 2

/-- Weighted Cauchy–Schwarz, using bounds on squared sums without a square root. -/
private theorem a3_weighted_pair_bound {ι : Type*} [Fintype ι] (w a : ι → ℂ)
    (hw : (∑ i, ‖w i‖ ^ 2) = 1) (δ : ℝ) (hδ : 0 ≤ δ)
    (ha : (∑ i, ‖a i‖ ^ 2) ≤ δ ^ 2) :
    ‖∑ i, w i * a i‖ ≤ δ := by
  let q : ℝ := ∑ i, ‖w i‖ * ‖a i‖
  have htri : ‖∑ i, w i * a i‖ ≤ q := by
    simpa only [q, norm_mul] using (norm_sum_le Finset.univ fun i => w i * a i)
  have hq0 : 0 ≤ q := Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hq : q ^ 2 ≤ δ ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖w i‖) (fun i => ‖a i‖)
    rw [hw, one_mul] at h
    exact h.trans ha
  refine htri.trans ?_
  by_contra! hlt
  have hp : 0 < (q - δ) * (q + δ) :=
    mul_pos (sub_pos.mpr hlt) (by linarith)
  nlinarith only [hp, hq]

/-- Bessel in the right frame bounds the full rectangular entry energy. -/
private theorem a3_matrix_bessel_right (B : E →L[ℂ] E)
    (X : Fin m → E) {Y : Fin n → E} (hY : A3Bessel Y) :
    (∑ p : Fin m × Fin n, ‖⟪B (X p.1), Y p.2⟫_ℂ‖ ^ 2) ≤
      ‖B‖ ^ 2 * ∑ j, ‖X j‖ ^ 2 := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  calc
    _ = ∑ l, ‖⟪Y l, B (X j)⟫_ℂ‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [norm_inner_symm (𝕜 := ℂ) (B (X j)) (Y l)]
    _ ≤ ‖B (X j)‖ ^ 2 := hY _
    _ ≤ (‖B‖ * ‖X j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm _) 2
    _ = _ := mul_pow _ _ _

/-- Bessel in the left frame gives the same bound using the adjoint. -/
private theorem a3_matrix_bessel_left (B : E →L[ℂ] E)
    {X : Fin m → E} (Y : Fin n → E) (hX : A3Bessel X) :
    (∑ p : Fin m × Fin n, ‖⟪B (X p.1), Y p.2⟫_ℂ‖ ^ 2) ≤
      ‖B‖ ^ 2 * ∑ l, ‖Y l‖ ^ 2 := by
  rw [Fintype.sum_prod_type_right, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l hl
  calc
    _ = ∑ j, ‖⟪X j, ContinuousLinearMap.adjoint B (Y l)⟫_ℂ‖ ^ 2 := by
      simp only [ContinuousLinearMap.adjoint_inner_right]
    _ ≤ ‖ContinuousLinearMap.adjoint B (Y l)‖ ^ 2 := hX _
    _ ≤ (‖ContinuousLinearMap.adjoint B‖ * ‖Y l‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((ContinuousLinearMap.adjoint B).le_opNorm _) 2
    _ = _ := by rw [LinearIsometryEquiv.norm_map, mul_pow]

def a3WeightedPair (w : Fin m × Fin n → ℂ) (B : E →L[ℂ] E)
    (X : Fin m → E) (Y : Fin n → E) : ℂ :=
  ∑ p, w p * ⟪B (X p.1), Y p.2⟫_ℂ

/-- Uniform error under simultaneous frame perturbation.
For projections, Bessel is used only on Y and the projected frame X'. -/
theorem a3_weighted_pair_sub_le (w : Fin m × Fin n → ℂ) (B : E →L[ℂ] E)
    (X X' : Fin m → E) (Y Y' : Fin n → E) (hX' : A3Bessel X') (hY : A3Bessel Y)
    (hw : (∑ p, ‖w p‖ ^ 2) = 1) (δX δY : ℝ) (hδX : 0 ≤ δX) (hδY : 0 ≤ δY)
    (hx : (∑ j, ‖X j - X' j‖ ^ 2) ≤ δX ^ 2)
    (hy : (∑ l, ‖Y l - Y' l‖ ^ 2) ≤ δY ^ 2) :
    ‖a3WeightedPair w B X Y - a3WeightedPair w B X' Y'‖ ≤ ‖B‖ * (δX + δY) := by
  let a : Fin m × Fin n → ℂ := fun p => ⟪B (X p.1 - X' p.1), Y p.2⟫_ℂ
  let b : Fin m × Fin n → ℂ := fun p => ⟪B (X' p.1), Y p.2 - Y' p.2⟫_ℂ
  have ha : (∑ p, ‖a p‖ ^ 2) ≤ (‖B‖ * δX) ^ 2 := by
    rw [mul_pow]
    exact (a3_matrix_bessel_right B (fun j => X j - X' j) hY).trans
      (mul_le_mul_of_nonneg_left hx (sq_nonneg _))
  have hb : (∑ p, ‖b p‖ ^ 2) ≤ (‖B‖ * δY) ^ 2 := by
    rw [mul_pow]
    exact (a3_matrix_bessel_left B (fun l => Y l - Y' l) hX').trans
      (mul_le_mul_of_nonneg_left hy (sq_nonneg _))
  have he : a3WeightedPair w B X Y - a3WeightedPair w B X' Y' =
      (∑ p, w p * a p) + ∑ p, w p * b p := by
    rw [a3WeightedPair, a3WeightedPair, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    simp only [a, b, map_sub, inner_sub_left, inner_sub_right]
    ring
  rw [he, mul_add]
  exact (norm_add_le _ _).trans (add_le_add
    (a3_weighted_pair_bound w a hw _ (mul_nonneg (norm_nonneg _) hδX) ha)
    (a3_weighted_pair_bound w b hw _ (mul_nonneg (norm_nonneg _) hδY) hb))

/-- The concrete ambient orthogonal projection version used at level N. -/
theorem a3_projected_pair_sub_le (w : Fin m × Fin n → ℂ) (B : E →L[ℂ] E)
    (X : Fin m → E) (Y : Fin n → E) (hX : Orthonormal ℂ X) (hY : Orthonormal ℂ Y)
    (hw : (∑ p, ‖w p‖ ^ 2) = 1) (K : Submodule ℂ E) [CompleteSpace K] :
    let X' : Fin m → E := fun i => ↑(K.orthogonalProjection (X i))
    let Y' : Fin n → E := fun i => ↑(K.orthogonalProjection (Y i))
    ‖a3WeightedPair w B X Y - a3WeightedPair w B X' Y'‖ ≤
      ‖B‖ * (Real.sqrt (∑ j, ‖X j - X' j‖ ^ 2) + Real.sqrt (∑ l, ‖Y l - Y' l‖ ^ 2)) := by
  let Q : E →L[ℂ] E := K.subtypeL.comp K.orthogonalProjection
  have hQ : ContinuousLinearMap.adjoint Q = Q :=
    ((ContinuousLinearMap.eq_adjoint_iff Q Q).mpr
      (fun a b => K.inner_orthogonalProjection_left_eq_right a b)).symm
  have hc (z : E) : ‖Q z‖ ≤ ‖z‖ := by
    change ‖K.orthogonalProjection z‖ ≤ ‖z‖
    exact (K.orthogonalProjection.le_opNorm z).trans
      ((mul_le_mul_of_nonneg_right K.orthogonalProjection_norm_le (norm_nonneg z)).trans_eq
        (one_mul _))
  have hBX : A3Bessel (fun i => Q (X i)) :=
    a3_bessel_of_selfAdjoint_contraction (a3_bessel_orthonormal hX) Q hQ hc
  apply a3_weighted_pair_sub_le w B _ _ _ _ hBX (a3_bessel_orthonormal hY) hw
    _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    exact le_rfl
  · rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]

end Shifts

