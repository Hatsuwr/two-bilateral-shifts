import Shifts.A3CanonicalLeafRows
import Mathlib.Tactic.NormNum

noncomputable section
namespace Shifts
open A3MatrixEnergy
open scoped InnerProductSpace Matrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {k n m : ℕ}

theorem a3_orthonormal_synth_norm (X : Fin k → E) (hX : Orthonormal ℂ X)
    (z : EuclideanSpace ℂ (Fin k)) : ‖frameSynth X z‖ = ‖z‖ := by
  have h := hX.orthogonalFamily.norm_sum (fun j => z j) Finset.univ
  have hsq : ‖frameSynth X z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simpa only [frameSynth, LinearIsometry.toSpanSingleton_apply] using h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem a3_reference_frame_min_norm (X X₀ : Fin k → E) (hX : Orthonormal ℂ X)
    (hclose : (∑ j, ‖X j - X₀ j‖ ^ 2) ≤ (1/64 : ℝ)^2) (z : EuclideanSpace ℂ (Fin k)) :
    (63/64 : ℝ) * ‖z‖ ≤ ‖frameSynth X₀ z‖ := by
  have he := frameSynth_sub_le X X₀ (1/64) (by norm_num) hclose z
  have hn := a3_orthonormal_synth_norm X hX z
  linarith [norm_sub_norm_le (frameSynth X z) (frameSynth X₀ z)]

theorem a3_good_leaf_balanced_bounds (X Z : Matrix (Fin n) (Fin k) ℂ)
    (P : Fin m → Fin n) (hP : Function.Injective P)
    (Y Y₀ : Fin k → E) (hY : Orthonormal ℂ Y)
    (hclose : (∑ j, ‖Y j - Y₀ j‖ ^ 2) ≤ (1/64 : ℝ)^2)
    (href_hi : ∀ z : EuclideanSpace ℂ (Fin k), ‖Matrix.toEuclideanLin Z z‖ ≤ ‖z‖)
    (hcopy : ∀ z : EuclideanSpace ℂ (Fin k),
      ‖a3RowRestrict P (Matrix.toEuclideanLin Z z)‖ = ‖frameSynth Y₀ z‖ / Real.sqrt 2)
    (herr : (∑ j, ‖(WithLp.equiv 2 (Fin n → ℂ)).symm (fun i => X i j) -
      (WithLp.equiv 2 (Fin n → ℂ)).symm (fun i => Z i j)‖ ^ 2) ≤ 1/256) :
    Upper X (17/16) ∧ Lower (X.submatrix P id) (5/8) := by
  apply a3_good_leaf_canonical_bounds X Z P hP href_hi _ herr
  intro z
  rw [hcopy]
  calc
    _ ≤ ((63/64 : ℝ) / Real.sqrt 2) * ‖z‖ :=
      mul_le_mul_of_nonneg_right diagonal_copy_lower_numeric (norm_nonneg _)
    _ = ((63/64 : ℝ) * ‖z‖) / Real.sqrt 2 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (a3_reference_frame_min_norm Y Y₀ hY hclose z) (by positivity)

end Shifts

#print axioms Shifts.a3_orthonormal_synth_norm
#print axioms Shifts.a3_reference_frame_min_norm
#print axioms Shifts.a3_good_leaf_balanced_bounds
