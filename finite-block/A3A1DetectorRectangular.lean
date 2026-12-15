import FiniteCrossA1GraphStage
import Shifts.A3FrameThreshold
import Shifts.A3CoordinateCompression

/-! Uncompiled rectangular generalization of the pinned #11142 detector bridge. -/

noncomputable section
namespace A3DetectorBridge
open scoped Matrix
open A3MatrixEnergy NousphereA1

theorem rectHS_sq_energy_rectDraft {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℂ) :
    ‖rectHS M‖^2 = energy M := by
  rw [rectHS_norm,Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Fintype.sum_prod_type]
  rfl

/-- Exact §5 detector thresholds, conditional on the two frame estimates
and the actual coordinate compression identity from a tower stage. -/
theorem detector_inputs_rectangular {n l m k out r : ℕ}
    (P : Fin m → Fin n) (Q : Fin l → Fin n)
    (X : Matrix (Fin n) (Fin k) ℂ) (Y : Matrix (Fin n) (Fin out) ℂ)
    (sigma : Matrix (Fin out) (Fin k) ℂ)
    (V : Matrix (Fin m) (Fin out) ℂ) (W : Matrix (Fin l) (Fin k) ℂ)
    (hr : k < r) (hn : energy sigma = 1)
    (hX : Upper X (17/16)) (hY : Upper Y (17/16))
    (hV : Lower V (5/8)) (hW : Lower W (5/8))
    (hcross : ((Y*sigma)*X.conjTranspose).submatrix P Q = (V*sigma)*W.conjTranspose) :
    let M := (Y*sigma)*X.conjTranspose
    M.rank < r ∧ (1/4 : ℝ) ≤ ‖rectHS (M.submatrix P Q)‖ ∧ ‖rectHS M‖ ≤ 2 := by
  dsimp only
  have hrk : ((Y*sigma)*X.conjTranspose).rank ≤ k :=
    (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans (by simpa using Matrix.rank_le_card_width sigma))
  refine ⟨hrk.trans_lt hr,?_,?_⟩
  · have h := cross_energy_gt_sixteenth V sigma W (a := 5/8) (b := 5/8) hV hW
      (by norm_num) (by norm_num) hn
    rw [← hcross, ← rectHS_sq_energy_rectDraft] at h
    nlinarith [norm_nonneg (rectHS (((Y*sigma)*X.conjTranspose).submatrix P Q))]
  · have h := normalized_pair_energy_lt_four Y sigma X hY hX hn
    rw [← rectHS_sq_energy_rectDraft] at h
    nlinarith [norm_nonneg (rectHS ((Y*sigma)*X.conjTranspose))]

theorem detector_inputs_from_selected_rows {n l m k out r : ℕ}
    (P : Fin m → Fin n) (Q : Fin l → Fin n)
    (X : Matrix (Fin n) (Fin k) ℂ) (Y : Matrix (Fin n) (Fin out) ℂ)
    (sigma : Matrix (Fin out) (Fin k) ℂ)
    (hr : k < r) (hn : energy sigma = 1)
    (hX : Upper X (17/16)) (hY : Upper Y (17/16))
    (hV : Lower (Y.submatrix P id) (5/8)) (hW : Lower (X.submatrix Q id) (5/8)) :
    let M := (Y*sigma)*X.conjTranspose
    M.rank < r ∧ (1/4 : ℝ) ≤ ‖rectHS (M.submatrix P Q)‖ ∧ ‖rectHS M‖ ≤ 2 :=
  detector_inputs_rectangular P Q X Y sigma _ _ hr hn hX hY hV hW
    (Shifts.a3_coordinate_cross_compression P Q X Y sigma)

end A3DetectorBridge

#print axioms A3DetectorBridge.detector_inputs_rectangular
#print axioms A3DetectorBridge.detector_inputs_from_selected_rows


