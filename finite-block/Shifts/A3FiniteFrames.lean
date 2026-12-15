import Shifts.A3MatrixEnergy
import Shifts.Basic
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.Data.Matrix.ConjTranspose
import Mathlib.Tactic.Linarith

/-! UNCOMPILED. Orthonormal coordinates for an independent input tuple and
an arbitrary nonzero output tuple. Neither SVD, output padding, nor
transporting a finite basis to an equal index type is required. -/
noncomputable section
namespace Shifts
open Set
open scoped Matrix InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {k m n : ℕ}

theorem a3_coeff_nonzero_rect_of_left_inverse
    (α : Matrix (Fin m) (Fin k) ℂ) (g : Matrix (Fin k) (Fin m) ℂ)
    (β : Matrix (Fin n) (Fin k) ℂ)
    (hleft : g * α = 1) (hb : β ≠ 0) :
    β * α.conjTranspose ≠ 0 := by
  have hg : α.conjTranspose * g.conjTranspose = 1 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_one]
      using congrArg Matrix.conjTranspose hleft
  intro h
  apply hb
  calc
    β = β * 1 := (Matrix.mul_one _).symm
    _ = (β * α.conjTranspose) * g.conjTranspose := by rw [Matrix.mul_assoc, hg]
    _ = 0 := by rw [h, Matrix.zero_mul]

theorem a3_orthonormal_coordinate_frames {x y : Fin k → E}
    (hx : LinearIndependent ℂ x) (hy : y ≠ 0) :
    ∃ m n : ℕ, m = k ∧ ∃ (X : Fin m → E) (Y : Fin n → E)
      (α : Matrix (Fin m) (Fin k) ℂ) (β : Matrix (Fin n) (Fin k) ℂ),
      Orthonormal ℂ X ∧ Orthonormal ℂ Y ∧
      (∀ i, (∑ j, α j i • X j) = x i) ∧
      (∀ i, (∑ l, β l i • Y l) = y i) ∧
      β * α.conjTranspose ≠ 0 := by
  classical
  let K := Submodule.span ℂ (range x)
  let L := Submodule.span ℂ (range y)
  letI : FiniteDimensional ℂ K := FiniteDimensional.span_of_finite ℂ (finite_range x)
  letI : FiniteDimensional ℂ L := FiniteDimensional.span_of_finite ℂ (finite_range y)
  let m := Module.finrank ℂ K
  let n := Module.finrank ℂ L
  let bx : Basis (Fin k) ℂ K := Basis.span hx
  let xON : OrthonormalBasis (Fin m) ℂ K := stdOrthonormalBasis ℂ K
  let yON : OrthonormalBasis (Fin n) ℂ L := stdOrthonormalBasis ℂ L
  let yL (i : Fin k) : L := ⟨y i, Submodule.subset_span ⟨i, rfl⟩⟩
  let X (j : Fin m) : E := xON j
  let Y (l : Fin n) : E := yON l
  let α := xON.toBasis.toMatrix bx
  let β := yON.toBasis.toMatrix yL
  let g := bx.toMatrix xON.toBasis
  have hm : m = k := by simpa only [m, Fintype.card_fin] using Module.finrank_eq_card_basis bx
  have hX : Orthonormal ℂ X := xON.orthonormal.comp_linearIsometry K.subtypeₗᵢ
  have hY : Orthonormal ℂ Y := yON.orthonormal.comp_linearIsometry L.subtypeₗᵢ
  have ha (i : Fin k) : (∑ j, α j i • X j) = x i := by
    calc
      _ = (bx i : E) := by
        simpa only [map_sum, map_smul] using
          congrArg K.subtype (xON.toBasis.sum_toMatrix_smul_self bx i)
      _ = x i := Basis.span_apply hx i
  have hb (i : Fin k) : (∑ l, β l i • Y l) = y i := by
    simpa only [map_sum, map_smul] using
      congrArg L.subtype (yON.toBasis.sum_toMatrix_smul_self yL i)
  have hg : g * α = 1 := Basis.toMatrix_mul_toMatrix_flip bx xON.toBasis
  have hnβ : β ≠ 0 := by
    intro h
    apply hy
    funext i
    rw [← hb i, h]
    simp
  exact ⟨m, n, hm, X, Y, α, β, hX, hY, ha, hb, a3_coeff_nonzero_rect_of_left_inverse α g β hg hnβ⟩

theorem a3_matrix_energy_pos (C : Matrix (Fin n) (Fin m) ℂ) (hC : C ≠ 0) :
    0 < A3MatrixEnergy.energy C := by
  classical
  by_contra! h
  apply hC
  ext i j
  have hrow : (∑ l, ‖C i l‖ ^ 2) ≤ A3MatrixEnergy.energy C :=
    Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun l _ => sq_nonneg ‖C i l‖)
      (Finset.mem_univ i)
  have hentry : ‖C i j‖ ^ 2 ≤ ∑ l, ‖C i l‖ ^ 2 :=
    Finset.single_le_sum (fun l _ => sq_nonneg ‖C i l‖) (Finset.mem_univ j)
  change C i j = 0
  by_contra hne
  exact (not_lt_of_ge (hentry.trans (hrow.trans h))) (pow_pos (norm_pos_iff.mpr hne) 2)

theorem a3_matrix_energy_smul (C : Matrix (Fin n) (Fin m) ℂ) (c : ℂ) :
    A3MatrixEnergy.energy (c • C) = ‖c‖ ^ 2 * A3MatrixEnergy.energy C := by
  simp only [A3MatrixEnergy.energy, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow,
    ← Finset.mul_sum]

theorem a3_matrix_energy_normalized (C : Matrix (Fin n) (Fin m) ℂ) (hC : C ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ A3MatrixEnergy.energy ((t : ℂ) • C) = 1 := by
  have hpos := a3_matrix_energy_pos C hC
  let d := Real.sqrt (A3MatrixEnergy.energy C)
  have hd : 0 < d := Real.sqrt_pos.2 hpos
  refine ⟨d⁻¹, inv_pos.2 hd, ?_⟩
  rw [a3_matrix_energy_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 hd), inv_pow, show d ^ 2 = A3MatrixEnergy.energy C from
      Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
end Shifts

