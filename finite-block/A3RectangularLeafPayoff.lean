import FiniteCrossA1Coordinates
import Shifts.A3MatrixPayoff
import Shifts.A3ProjectionLoss

noncomputable section
set_option maxHeartbeats 1800000
namespace A3DetectorBridge
open NousphereA1
open scoped InnerProductSpace Matrix

variable {m l k h : ℕ}

def leafFrameMatrix {m k : ℕ} (X : Fin k → EuclideanSpace ℂ (Fin m)) :
    Matrix (Fin m) (Fin k) ℂ := fun i j => X j i

def leafWeightMatrix (w : Fin k × Fin h → ℂ) : Matrix (Fin h) (Fin k) ℂ :=
  fun l' j => w (j,l')

def rectWeightedPair (D : Matrix (Fin m) (Fin l) ℂ)
    (X : Fin k → EuclideanSpace ℂ (Fin l)) (Y : Fin h → EuclideanSpace ℂ (Fin m))
    (w : Fin k × Fin h → ℂ) : ℂ :=
  ∑ p, w p * ⟪rectOp D (X p.1), Y p.2⟫_ℂ

/-- Exact payoff of the finite-cross bounded operator in the terminal
rectangular coordinate frames. -/
theorem rectWeightedPair_eq_star_trace (D : Matrix (Fin m) (Fin l) ℂ)
    (X : Fin k → EuclideanSpace ℂ (Fin l)) (Y : Fin h → EuclideanSpace ℂ (Fin m))
    (w : Fin k × Fin h → ℂ) :
    rectWeightedPair D X Y w =
      star (Matrix.trace ((((leafFrameMatrix Y * leafWeightMatrix w) *
        (leafFrameMatrix X).conjTranspose).conjTranspose) * D)) := by
  rw [rectWeightedPair, Fintype.sum_prod_type]
  have happ (j : Fin k) (i : Fin m) : (rectOp D (X j)) i = (D * leafFrameMatrix X) i j := rfl
  simpa only [PiLp.inner_apply, RCLike.inner_apply', happ, leafFrameMatrix, leafWeightMatrix]
    using Shifts.a3_weighted_matrix_pair_eq_star_trace D (leafFrameMatrix X)
      (leafFrameMatrix Y) (leafWeightMatrix w)

/-- Turn a finite-cross rectangular coordinate operator into an operator on
the whole leaf, zero on the orthogonal complement of the input side. -/
def crossLeafOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Jin : EuclideanSpace ℂ (Fin l) →ₗᵢ[ℂ] H)
    (Jout : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] H) (D : Matrix (Fin m) (Fin l) ℂ) :=
  Jout.toContinuousLinearMap.comp
    ((rectOp D).comp (ContinuousLinearMap.adjoint Jin.toContinuousLinearMap))

theorem crossLeafOp_norm_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Jin : EuclideanSpace ℂ (Fin l) →ₗᵢ[ℂ] H)
    (Jout : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] H) (D : Matrix (Fin m) (Fin l) ℂ)
    (hD : ‖rectOp D‖ ≤ 1) : ‖crossLeafOp Jin Jout D‖ ≤ 1 := by
  have hJin : ‖Jin.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      change ‖Jin z‖ ≤ _
      rw [Jin.norm_map, one_mul]
  have hJout : ‖Jout.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      change ‖Jout z‖ ≤ _
      rw [Jout.norm_map, one_mul]
  have hAdj : ‖ContinuousLinearMap.adjoint Jin.toContinuousLinearMap‖ ≤ 1 := by
    simpa only [LinearIsometryEquiv.norm_map] using hJin
  have hinner : ‖(rectOp D).comp (ContinuousLinearMap.adjoint Jin.toContinuousLinearMap)‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (by simpa only [one_mul] using mul_le_mul hD hAdj (norm_nonneg _) zero_le_one)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (by simpa only [one_mul] using mul_le_mul hJout hinner (norm_nonneg _) zero_le_one)

theorem crossLeafOp_weighted_pair {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Jin : EuclideanSpace ℂ (Fin l) →ₗᵢ[ℂ] H)
    (Jout : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] H) (D : Matrix (Fin m) (Fin l) ℂ)
    (X : Fin k → H) (Y : Fin h → H) (w : Fin k × Fin h → ℂ) :
    Shifts.a3WeightedPair w (crossLeafOp Jin Jout D) X Y =
      rectWeightedPair D (fun j => ContinuousLinearMap.adjoint Jin.toContinuousLinearMap (X j))
        (fun j => ContinuousLinearMap.adjoint Jout.toContinuousLinearMap (Y j)) w := by
  unfold Shifts.a3WeightedPair rectWeightedPair
  apply Finset.sum_congr rfl
  intro p hp
  congr 1
  change ⟪Jout.toContinuousLinearMap (rectOp D
    (ContinuousLinearMap.adjoint Jin.toContinuousLinearMap (X p.1))), Y p.2⟫_ℂ = _
  exact (ContinuousLinearMap.adjoint_inner_right Jout.toContinuousLinearMap _ _).symm

end A3DetectorBridge

#print axioms A3DetectorBridge.rectWeightedPair_eq_star_trace
#print axioms A3DetectorBridge.crossLeafOp_norm_le
#print axioms A3DetectorBridge.crossLeafOp_weighted_pair
