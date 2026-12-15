import A3GoodLeafDetector
import Shifts.A3CanonicalLeafRows

noncomputable section
namespace A3DetectorBridge
open NousphereA1 A3MatrixEnergy Shifts
open scoped Matrix InnerProductSpace

variable {n m l k h r : ℕ}

/-- In Euclidean coordinates there are no extra adjoint row-extraction
hypotheses: the canonical insertions satisfy them definitionally after
the proved adjoint identity. -/
theorem good_leaf_canonical_detector
    (P : Fin m → Fin n) (Q : Fin l → Fin n)
    (hP : Function.Injective P) (hQ : Function.Injective Q)
    (admissible : Matrix (Fin m) (Fin l) ℂ → Prop)
    (A : Set (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)))
    (hA : ∀ D, admissible D → crossLeafOp (a3RowInsert Q hQ) (a3RowInsert P hP) D ∈ A)
    (μ : ℝ)
    (hdet : ∀ M : Matrix (Fin n) (Fin n) ℂ, M.rank < r →
      (1/4 : ℝ) ≤ ‖rectHS (M.submatrix P Q)‖ → ‖rectHS M‖ ≤ 2 →
      ∃ D, admissible D ∧ ‖rectOp D‖ ≤ 1 ∧
        μ ≤ (Matrix.trace ((M.submatrix P Q).conjTranspose * D)).re)
    (X : Fin k → EuclideanSpace ℂ (Fin n)) (Y : Fin h → EuclideanSpace ℂ (Fin n))
    (w : Fin k × Fin h → ℂ)
    (hr : k < r) (hw : energy (leafWeightMatrix w) = 1)
    (hX : Upper (leafFrameMatrix X) (17/16)) (hY : Upper (leafFrameMatrix Y) (17/16))
    (hV : Lower ((leafFrameMatrix Y).submatrix P id) (5/8))
    (hW : Lower ((leafFrameMatrix X).submatrix Q id) (5/8)) :
    ∃ B ∈ A, ‖B‖ ≤ 1 ∧ μ ≤ (a3WeightedPair w B X Y).re := by
  apply good_leaf_weighted_detector P Q (a3RowInsert Q hQ) (a3RowInsert P hP)
    admissible A hA μ hdet X Y w (leafFrameMatrix X) (leafFrameMatrix Y) _ _ hr hw hX hY hV hW
  · intro i j
    rw [a3RowInsert_adjoint, a3RowRestrict_apply]
    rfl
  · intro i j
    rw [a3RowInsert_adjoint, a3RowRestrict_apply]
    rfl

end A3DetectorBridge

#print axioms A3DetectorBridge.good_leaf_canonical_detector
