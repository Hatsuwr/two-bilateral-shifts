import A3RectangularLeafPayoff
import Shifts.A2OrderedGraphChart
import Shifts.A2ActualTerminalLeaves
import Shifts.A3BalancedFrameBounds

noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 140000
namespace Shifts.A2A3ForkFrameBounds
open Shifts Shifts.A2ActualDiagonal Shifts.A2OrderedGraphChart
open A3DetectorBridge A3MatrixEnergy
open scoped InnerProductSpace Matrix

variable {H D E A : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup A] [InnerProductSpace ℂ A]
variable {m n k : ℕ}

local notation "c" => Shifts.A2ActualTerminalLeaves.coeff
local notation "J" => balancedPrimary (D := D) (E' := E) c Shifts.A2ActualTerminalLeaves.coeff_ok

theorem norm_coeff : ‖c‖ = (Real.sqrt 2)⁻¹ := by
  unfold Shifts.A2ActualTerminalLeaves.coeff A3DescendantEnergy.balancedScalar
  rw [Fintype.card_fin, Nat.cast_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]

private theorem synth_map {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    (f : F →ₗ[ℂ] G) (X : Fin k → F) (z : EuclideanSpace ℂ (Fin k)) :
    frameSynth (fun i => f (X i)) z = f (frameSynth X z) := by
  simp only [frameSynth, map_sum, map_smul]

private theorem matrix_synth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : F →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) (X : Fin k → F) (z : EuclideanSpace ℂ (Fin k)) :
    Matrix.toEuclideanLin (leafFrameMatrix (fun j => f (X j))) z = f (frameSynth X z) := by
  rw [← frameSynth_col_eq]
  exact synth_map f X z

theorem left_scale (b : OrthonormalBasis (Fin m) ℂ (L2Pair H D))
    (e : OrthonormalBasis (Fin n) ℂ (L2Pair H E)) (x : H) :
    ‖a3RowRestrict (Fin.castAdd n) (forkChart b e (J x))‖ = ‖x‖ / Real.sqrt 2 := by
  have hc : a3RowRestrict (Fin.castAdd n) (forkChart b e (J x)) = b.repr (J x).fst := by
    ext i
    exact forkChart_left b e (J x) i
  rw [hc, LinearIsometryEquiv.norm_map]
  change ‖(WithLp.equiv 2 (H × D)).symm (c • x,0)‖ = _
  rw [WithLp.norm_equiv_symm_fst, norm_smul, norm_coeff, div_eq_mul_inv, mul_comm]

theorem right_scale (b : OrthonormalBasis (Fin m) ℂ (L2Pair H D))
    (e : OrthonormalBasis (Fin n) ℂ (L2Pair H E)) (x : H) :
    ‖a3RowRestrict (Fin.natAdd m) (forkChart b e (J x))‖ = ‖x‖ / Real.sqrt 2 := by
  have hc : a3RowRestrict (Fin.natAdd m) (forkChart b e (J x)) = e.repr (J x).snd := by
    ext i
    exact forkChart_right b e (J x) i
  rw [hc, LinearIsometryEquiv.norm_map]
  change ‖(WithLp.equiv 2 (H × E)).symm (c • x,0)‖ = _
  rw [WithLp.norm_equiv_symm_fst, norm_smul, norm_coeff, div_eq_mul_inv, mul_comm]

/-- Convert actual finite good-leaf closeness into the matrix inequalities
required by the fixed ordered-fork detector. -/
theorem bounds_of_actual_row {p : ℕ}
    (b : OrthonormalBasis (Fin m) ℂ (L2Pair H D))
    (e : OrthonormalBasis (Fin n) ℂ (L2Pair H E))
    (P : Fin p → Fin (m+n)) (hP : Function.Injective P)
    (hscale : ∀ x : H, ‖a3RowRestrict P (forkChart b e (J x))‖ = ‖x‖ / Real.sqrt 2)
    (u : H →ₗᵢ[ℂ] A) (Y : Fin k → A) (hY : Orthonormal ℂ Y)
    (a : Fin k → H) (X : Fin k → ForkSpace H D E)
    (hbase : (∑ j, ‖Y j - u (a j)‖^2) ≤ (1/64 : ℝ)^2)
    (hhi : ∀ z : EuclideanSpace ℂ (Fin k), ‖frameSynth a z‖ ≤ ‖z‖)
    (hclose : (∑ j, ‖X j - J (a j)‖^2) ≤ (1/256 : ℝ)) :
    let Xc := leafFrameMatrix (fun j => forkChart b e (X j))
    Upper Xc (17/16) ∧ Lower (Xc.submatrix P id) (5/8) := by
  let f := (forkChart b e).toLinearEquiv.toLinearMap.comp (LinearIsometry.toLinearMap J)
  let Z := leafFrameMatrix (fun j => f (a j))
  let Xc := leafFrameMatrix (fun j => forkChart b e (X j))
  refine a3_good_leaf_balanced_bounds Xc Z P hP Y (fun j => u (a j)) hY hbase ?_ ?_ ?_
  · intro z
    rw [matrix_synth f a z]
    change ‖forkChart b e (J (frameSynth a z))‖ ≤ _
    rw [LinearIsometryEquiv.norm_map, LinearIsometry.norm_map]
    exact hhi z
  · intro z
    have hz : frameSynth (fun j => u (a j)) z = u (frameSynth a z) :=
      synth_map u.toLinearMap a z
    rw [matrix_synth f a z, hz]
    change ‖a3RowRestrict P (forkChart b e (J (frameSynth a z)))‖ = ‖u (frameSynth a z)‖ / _
    rw [hscale, u.norm_map]
  · exact le_trans (le_of_eq (by
      apply Finset.sum_congr rfl
      intro j _
      change ‖forkChart b e (X j) - forkChart b e (J (a j))‖^2 = _
      rw [← map_sub, LinearIsometryEquiv.norm_map])) hclose

variable [CompleteSpace H] [CompleteSpace A]

theorem pullback_frame_upper (u : H →ₗᵢ[ℂ] A) (Y : Fin k → A) (hY : Orthonormal ℂ Y)
    (z : EuclideanSpace ℂ (Fin k)) :
    ‖frameSynth (fun j => u.toContinuousLinearMap.adjoint (Y j)) z‖ ≤ ‖z‖ := by
  have hu : ‖u.toContinuousLinearMap.adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact u.norm_toContinuousLinearMap_le
  rw [show frameSynth (fun j => u.toContinuousLinearMap.adjoint (Y j)) z =
      u.toContinuousLinearMap.adjoint (frameSynth Y z) from
      synth_map u.toContinuousLinearMap.adjoint.toLinearMap Y z]
  exact (u.toContinuousLinearMap.adjoint.le_opNorm _).trans (by
    rw [a3_orthonormal_synth_norm Y hY z]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hu (norm_nonneg z))

end Shifts.A2A3ForkFrameBounds

#print axioms Shifts.A2A3ForkFrameBounds.left_scale
#print axioms Shifts.A2A3ForkFrameBounds.right_scale
#print axioms Shifts.A2A3ForkFrameBounds.bounds_of_actual_row

#print axioms Shifts.A2A3ForkFrameBounds.pullback_frame_upper
