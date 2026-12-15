import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

/-! Candidate coordinate and orthogonal-complement bridge for A1. -/
namespace NousphereA1

open scoped InnerProductSpace

abbrev RectHS (m n : ℕ) := EuclideanSpace ℂ (Fin m × Fin n)

noncomputable def rectHS {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    RectHS m n :=
  (EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin m × Fin n)).symm (fun ij => M ij.1 ij.2)

theorem rectHS_norm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    ‖rectHS M‖ = Real.sqrt (∑ ij : Fin m × Fin n, ‖M ij.1 ij.2‖ ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  rfl

noncomputable def rectOp {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m) :=
  (Matrix.toEuclideanLin M).toContinuousLinearMap

theorem rectOp_rank {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    M.rank = Module.finrank ℂ (LinearMap.range (rectOp M).toLinearMap) := by
  change M.rank = Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanLin M))
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.rank_eq_finrank_range_toLin M _ _

theorem exists_pair_nonzero_of_not_mem
    {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [SeminormedAddCommGroup W] [NormedSpace ℂ W]
    (G : Submodule ℂ E) [G.HasOrthogonalProjection]
    (lift : W →ₗ[ℂ] E) (hlift : LinearMap.range lift = Gᗮ) {M : E} (hM : M ∉ G) :
    ∃ w : W, ⟪M, lift w⟫_ℂ ≠ 0 := by
  classical
  by_contra! hz
  apply hM
  rw [← Submodule.orthogonal_orthogonal G, Submodule.mem_orthogonal']
  intro v hv
  rw [← hlift] at hv
  obtain ⟨w, rfl⟩ := hv
  exact hz w

/-- Slot support reduces the two auxiliary blocks to a single diagonal copy.
The common scalar on each side can be absorbed into U and V before applying it. -/
theorem slot_sum_eq_diagonal {r : ℕ} (a b : Fin r) (u v : ℂ) :
    (∑ t : Fin r, (if a = t then u else 0) * star (if b = t then v else 0)) =
      if a = b then u * star v else 0 := by
  classical
  rw [Finset.sum_eq_single a]
  · by_cases h : a = b <;> simp [h, eq_comm]
  · intro t _ ht
    have h : a ≠ t := Ne.symm ht
    simp [h]
  · simp

/-- Each repeated auxiliary block of a sum of graph-coordinate
coefficient matrices is the same V*C*Uᴴ block, before the scalar factor. -/
theorem auxiliary_block_factor {r m n k l : ℕ}
    (U : Matrix (Fin n) (Fin l) ℂ) (V : Matrix (Fin m) (Fin k) ℂ)
    (C : Matrix (Fin k) (Fin l) ℂ) (a b : Fin r) (i : Fin m) (j : Fin n) :
    (∑ h : Fin l, ∑ e : Fin k, C e h *
      (∑ t : Fin r, (if a = t then V i e else 0) *
        star (if b = t then U j h else 0))) =
    if a = b then ((V * C) * U.conjTranspose) i j else 0 := by
  classical
  simp_rw [slot_sum_eq_diagonal]
  by_cases hab : a = b
  · simp only [hab, if_true, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro h _
    refine Finset.sum_congr rfl ?_
    intro e _
    ring
  · simp [hab]


/-- A whole-stage trace coefficient for a pure cross witness is exactly
the rectangular corner trace coefficient. No norm convention is used. -/
theorem trace_pure_cross {k m n : ℕ}
    (M : Matrix (Fin k) (Fin k) ℂ)
    (Jp : Matrix (Fin k) (Fin m) ℂ) (Jm : Matrix (Fin k) (Fin n) ℂ)
    (X : Matrix (Fin m) (Fin n) ℂ) :
    Matrix.trace (M.conjTranspose * ((Jp * X) * Jm.conjTranspose)) =
      Matrix.trace ((((Jp.conjTranspose * M) * Jm).conjTranspose) * X) := by
  calc
    _ = Matrix.trace (((M.conjTranspose * Jp) * X) * Jm.conjTranspose) := by
      simp only [Matrix.mul_assoc]
    _ = Matrix.trace (Jm.conjTranspose * ((M.conjTranspose * Jp) * X)) :=
      Matrix.trace_mul_comm _ _
    _ = _ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]


end NousphereA1
