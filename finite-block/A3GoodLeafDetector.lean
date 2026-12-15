import A3A1DetectorRectangular
import FiniteCrossA1GraphStage
import A3RectangularLeafPayoff

noncomputable section
namespace A3DetectorBridge
open NousphereA1 A3MatrixEnergy
open scoped Matrix InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {n m l k h r : ℕ}

/-- Bridge the finite matrix detector to the weighted A3 test on an actual leaf.
The coordinate-restriction identities and embedding of admissible cross
operators into the leaf algebra are supplied by the graph stage. -/
theorem good_leaf_weighted_detector
    (P : Fin m → Fin n) (Q : Fin l → Fin n)
    (Jin : EuclideanSpace ℂ (Fin l) →ₗᵢ[ℂ] H)
    (Jout : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] H)
    (admissible : Matrix (Fin m) (Fin l) ℂ → Prop) (A : Set (H →L[ℂ] H))
    (hA : ∀ D, admissible D → crossLeafOp Jin Jout D ∈ A)
    (μ : ℝ)
    (hdet : ∀ M : Matrix (Fin n) (Fin n) ℂ, M.rank < r →
      (1/4 : ℝ) ≤ ‖rectHS (M.submatrix P Q)‖ → ‖rectHS M‖ ≤ 2 →
      ∃ D, admissible D ∧ ‖rectOp D‖ ≤ 1 ∧
        μ ≤ (Matrix.trace ((M.submatrix P Q).conjTranspose * D)).re)
    (X : Fin k → H) (Y : Fin h → H) (w : Fin k × Fin h → ℂ)
    (Xc : Matrix (Fin n) (Fin k) ℂ) (Yc : Matrix (Fin n) (Fin h) ℂ)
    (hxcut : ∀ i j, ContinuousLinearMap.adjoint Jin.toContinuousLinearMap (X j) i = Xc (Q i) j)
    (hycut : ∀ i j, ContinuousLinearMap.adjoint Jout.toContinuousLinearMap (Y j) i = Yc (P i) j)
    (hr : k < r) (hw : energy (leafWeightMatrix w) = 1)
    (hX : Upper Xc (17/16)) (hY : Upper Yc (17/16))
    (hV : Lower (Yc.submatrix P id) (5/8)) (hW : Lower (Xc.submatrix Q id) (5/8)) :
    ∃ B ∈ A, ‖B‖ ≤ 1 ∧ μ ≤ (Shifts.a3WeightedPair w B X Y).re := by
  let W := leafWeightMatrix w
  let M := (Yc * W) * Xc.conjTranspose
  obtain ⟨hrank,hcross,hfull⟩ := detector_inputs_from_selected_rows
    P Q Xc Yc W hr hw hX hY hV hW
  obtain ⟨D,hD,hn,hpay⟩ := hdet M hrank hcross hfull
  refine ⟨crossLeafOp Jin Jout D,hA D hD,crossLeafOp_norm_le Jin Jout D hn,?_⟩
  have hcx : leafFrameMatrix (fun j => ContinuousLinearMap.adjoint Jin.toContinuousLinearMap (X j)) =
      Xc.submatrix Q id := by
    ext i j
    exact hxcut i j
  have hcy : leafFrameMatrix (fun j => ContinuousLinearMap.adjoint Jout.toContinuousLinearMap (Y j)) =
      Yc.submatrix P id := by
    ext i j
    exact hycut i j
  rw [crossLeafOp_weighted_pair,rectWeightedPair_eq_star_trace,hcx,hcy,
      ← Shifts.a3_coordinate_cross_compression P Q Xc Yc W]
  change μ ≤ (starRingEnd ℂ (Matrix.trace ((M.submatrix P Q).conjTranspose * D))).re
  rw [Complex.conj_re]
  exact hpay

/-- Instantiate the leaf payoff with the actual graph-coordinate A1 detector.
Its constant is fixed by the graph stage before any leaf frame is supplied. -/
theorem graph_uniform_good_leaf_detector {g t d e : ℕ}
    (P : Fin m → Fin n) (Q : Fin l → Fin n)
    (Jin : EuclideanSpace ℂ (Fin l) →ₗᵢ[ℂ] H)
    (Jout : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] H)
    (A : Set (H →L[ℂ] H))
    (G : Fin g → Fin r → Fin m → ℂ) (Z : Fin t → Fin r → Fin l → ℂ)
    (V : Matrix (Fin d) (Fin g) ℂ) (Vi : Matrix (Fin g) (Fin d) ℂ)
    (U : Matrix (Fin e) (Fin t) ℂ) (Ui : Matrix (Fin e) (Fin t) ℂ)
    (hV : Vi * V = 1) (hU : U.conjTranspose * Ui = 1)
    (row : Fin r × Fin d → Fin m) (col : Fin r × Fin e → Fin l)
    (hy : ∀ u j a i, G u j (row (a,i)) = if a = j then V i u else 0)
    (hz : ∀ v j b i, Z v j (col (b,i)) = if b = j then U i v else 0)
    (hA : ∀ D : Matrix (Fin m) (Fin l) ℂ,
      (∀ u : Fin g, ∀ v : Fin t,
        (∑ j : Fin r, ∑ q : Fin l, ∑ i : Fin m, (Z v j q * star (G u j i)) * D i q) = 0) →
      crossLeafOp Jin Jout D ∈ A) :
    ∃ μ : ℝ, 0 < μ ∧
      ∀ (X : Fin k → H) (Y : Fin h → H) (w : Fin k × Fin h → ℂ)
        (Xc : Matrix (Fin n) (Fin k) ℂ) (Yc : Matrix (Fin n) (Fin h) ℂ),
        (∀ i j, ContinuousLinearMap.adjoint Jin.toContinuousLinearMap (X j) i = Xc (Q i) j) →
        (∀ i j, ContinuousLinearMap.adjoint Jout.toContinuousLinearMap (Y j) i = Yc (P i) j) →
        k < r → energy (leafWeightMatrix w) = 1 →
        Upper Xc (17/16) → Upper Yc (17/16) →
        Lower (Yc.submatrix P id) (5/8) → Lower (Xc.submatrix Q id) (5/8) →
        ∃ B ∈ A, ‖B‖ ≤ 1 ∧ μ ≤ (Shifts.a3WeightedPair w B X Y).re := by
  obtain ⟨μ,hμ,hdet⟩ := graph_finite_detection P Q G Z V Vi U Ui hV hU row col hy hz
  exact ⟨μ,hμ,fun X Y w Xc Yc hx hy hr hw hX hY hV hW =>
    good_leaf_weighted_detector P Q Jin Jout _ A hA μ hdet
      X Y w Xc Yc hx hy hr hw hX hY hV hW⟩

end A3DetectorBridge

#print axioms A3DetectorBridge.good_leaf_weighted_detector

#print axioms A3DetectorBridge.graph_uniform_good_leaf_detector
