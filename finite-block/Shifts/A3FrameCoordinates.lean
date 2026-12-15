import Shifts.A3FrameThreshold
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

noncomputable section
namespace A3MatrixEnergy
open scoped Matrix InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
variable {k n : ℕ}

def frameSynth (X : Fin k → E) (z : EuclideanSpace ℂ (Fin k)) : E :=
  ∑ j, z j • X j

/-- Finite-column squared error implies the operator norm error needed by
the detector, regardless of the conditioning of the weighted test. -/
theorem frameSynth_sub_le (X Y : Fin k → E) (δ : ℝ) (hδ : 0 ≤ δ)
    (he : (∑ j, ‖X j - Y j‖ ^ 2) ≤ δ ^ 2) (z : EuclideanSpace ℂ (Fin k)) :
    ‖frameSynth X z - frameSynth Y z‖ ≤ δ * ‖z‖ := by
  have hform : frameSynth X z - frameSynth Y z = ∑ j, z j • (X j - Y j) := by
    simp only [frameSynth, smul_sub, Finset.sum_sub_distrib]
  have htri : ‖frameSynth X z - frameSynth Y z‖ ≤ ∑ j, ‖z j‖ * ‖X j - Y j‖ := by
    rw [hform]
    simpa only [norm_smul] using norm_sum_le Finset.univ (fun j => z j • (X j - Y j))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j => ‖z j‖) (fun j => ‖X j - Y j‖)
  have hbound : ‖frameSynth X z - frameSynth Y z‖ ^ 2 ≤ (δ * ‖z‖) ^ 2 := by
    calc
      _ ≤ (∑ j, ‖z j‖ * ‖X j - Y j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (∑ j, ‖z j‖ ^ 2) * ∑ j, ‖X j - Y j‖ ^ 2 := hcs
      _ ≤ (∑ j, ‖z j‖ ^ 2) * δ ^ 2 :=
        mul_le_mul_of_nonneg_left he (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = _ := by rw [mul_pow, PiLp.norm_sq_eq_of_L2, mul_comm]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hδ (norm_nonneg _))).mp hbound

theorem frameSynth_col_eq (M : Matrix (Fin n) (Fin k) ℂ)
    (z : EuclideanSpace ℂ (Fin k)) :
    frameSynth (fun j => (WithLp.equiv 2 (Fin n → ℂ)).symm (fun i => M i j)) z =
      Matrix.toEuclideanLin M z := by
  apply (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).injective
  rw [frameSynth,map_sum]
  ext i
  simp only [Finset.sum_apply,map_smul]
  change (∑ j, z j * M i j) = ∑ j, M i j * z j
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem upper_of_euclidean_norm (M : Matrix (Fin n) (Fin k) ℂ) {a : ℝ}
    (hM : ∀ z : EuclideanSpace ℂ (Fin k), ‖Matrix.toEuclideanLin M z‖ ≤ a * ‖z‖) :
    Upper M a := by
  intro x
  let z : EuclideanSpace ℂ (Fin k) := (WithLp.equiv 2 (Fin k → ℂ)).symm x
  have h := pow_le_pow_left₀ (norm_nonneg _) (hM z) 2
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at h
  exact h

theorem lower_of_euclidean_norm (M : Matrix (Fin n) (Fin k) ℂ) {a : ℝ}
    (ha : 0 ≤ a)
    (hM : ∀ z : EuclideanSpace ℂ (Fin k), a * ‖z‖ ≤ ‖Matrix.toEuclideanLin M z‖) :
    Lower M a := by
  intro x
  let z : EuclideanSpace ℂ (Fin k) := (WithLp.equiv 2 (Fin k → ℂ)).symm x
  have h := pow_le_pow_left₀ (mul_nonneg ha (norm_nonneg z)) (hM z) 2
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at h
  exact h

/-- Bring the good-descendant column budget into the detector's matrix
Upper/Lower interfaces. The reference side bound comes from the balanced
primary copy; the row-coordinate map is a contraction. -/
theorem good_leaf_coordinate_bounds {l : ℕ}
    (X Z : Matrix (Fin n) (Fin k) ℂ) (P : Fin l → Fin n)
    (R : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin l))
    (hR : ∀ u, ‖R u‖ ≤ ‖u‖)
    (hrows : ∀ z, Matrix.toEuclideanLin (X.submatrix P id) z =
      R (Matrix.toEuclideanLin X z))
    (href_hi : ∀ z : EuclideanSpace ℂ (Fin k), ‖Matrix.toEuclideanLin Z z‖ ≤ ‖z‖)
    (href_lo : ∀ z : EuclideanSpace ℂ (Fin k),
      (11/16 : ℝ) * ‖z‖ ≤ ‖R (Matrix.toEuclideanLin Z z)‖)
    (herr : (∑ j, ‖(WithLp.equiv 2 (Fin n → ℂ)).symm (fun i => X i j) -
      (WithLp.equiv 2 (Fin n → ℂ)).symm (fun i => Z i j)‖ ^ 2) ≤ 1/256) :
    Upper X (17/16) ∧ Lower (X.submatrix P id) (5/8) := by
  have hErr (z : EuclideanSpace ℂ (Fin k)) :
      ‖Matrix.toEuclideanLin X z - Matrix.toEuclideanLin Z z‖ ≤ (1/16 : ℝ) * ‖z‖ := by
    rw [← frameSynth_col_eq X, ← frameSynth_col_eq Z]
    exact frameSynth_sub_le _ _ (1/16) (by norm_num) (by norm_num; exact herr) z
  constructor
  · apply upper_of_euclidean_norm
    intro z
    linarith [norm_sub_norm_le (Matrix.toEuclideanLin X z) (Matrix.toEuclideanLin Z z),
      href_hi z, hErr z]
  · apply lower_of_euclidean_norm _ (by norm_num)
    intro z
    rw [hrows]
    have he : ‖R (Matrix.toEuclideanLin Z z) - R (Matrix.toEuclideanLin X z)‖ ≤
        (1/16 : ℝ) * ‖z‖ := by
      rw [norm_sub_rev, ← map_sub]
      exact (hR _).trans (hErr z)
    linarith [norm_sub_norm_le (R (Matrix.toEuclideanLin Z z)) (R (Matrix.toEuclideanLin X z)),
      href_lo z]

end A3MatrixEnergy

#print axioms A3MatrixEnergy.frameSynth_sub_le
#print axioms A3MatrixEnergy.frameSynth_col_eq
#print axioms A3MatrixEnergy.upper_of_euclidean_norm
#print axioms A3MatrixEnergy.lower_of_euclidean_norm

#print axioms A3MatrixEnergy.good_leaf_coordinate_bounds
