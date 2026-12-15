import A2A3ConcreteDetector
import Shifts.A2OrderedGraphChart

noncomputable section
namespace Shifts.A2ConcreteChartDetector
open Shifts.A2InvariantFamily Shifts.A2ActualDiagonal Shifts.A2InstalledDiagonal Shifts.A2OrderedGraphChart
open Shifts.A2GraphChart Shifts.A2CrossGlue Shifts.A2ConcreteDetector NousphereA1
open scoped Matrix InnerProductSpace

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {k r d : ℕ}

private theorem insert_single {a b : ℕ} (s : Fin a → Fin b) (j : Fin a) :
    Matrix.toEuclideanLin (fun i k => if i = s k then (1 : ℂ) else 0)
      (EuclideanSpace.single j 1) = EuclideanSpace.single (s j) 1 := by
  classical
  ext i
  change (∑ k, (if i = s k then (1 : ℂ) else 0) *
    EuclideanSpace.single j (1 : ℂ) k) = EuclideanSpace.single (s j) (1 : ℂ) i
  rw [Finset.sum_eq_single j]
  · simp [EuclideanSpace.single_apply, eq_comm]
  · intro k _ hk
    simp [EuclideanSpace.single_apply, hk, Ne.symm hk]
  · simp

theorem chart_primary (b : OrthonormalBasis (Fin k) ℂ H) (c : OrthonormalBasis (Fin d) ℂ F)
    (x : H) :
    chart (r := r) b c (primary H (Tuples r F) x) = primaryChart k (r*d) (b.repr x) := by
  have h : (chart (r := r) b c).toLinearEquiv.toLinearMap.comp (primary H (Tuples r F)) =
      (primaryChart k (r*d)).comp b.repr.toLinearEquiv.toLinearMap := by
    apply b.toBasis.ext
    intro i
    simp only [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply]
    change chart (r := r) b c (primary H (Tuples r F) (b i)) = primaryChart k (r*d) (b.repr (b i))
    rw [chart_primary_basis, b.repr_self]
    exact (insert_single (Fin.castAdd (r*d)) i).symm
  exact DFunLike.congr_fun h x

theorem chart_slot (b : OrthonormalBasis (Fin k) ℂ H) (c : OrthonormalBasis (Fin d) ℂ F)
    (i : Fin r) (x : F) :
    chart b c (auxiliary H (Tuples r F) (slot i x)) =
      slotInsert (auxiliaryChart k r d) i (c.repr x) := by
  have h : (chart (r := r) b c).toLinearEquiv.toLinearMap.comp ((auxiliary H (Tuples r F)).comp (slot i)) =
      (slotInsert (auxiliaryChart k r d) i).comp c.repr.toLinearEquiv.toLinearMap := by
    apply c.toBasis.ext
    intro a
    simp only [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply]
    change chart b c (auxiliary H (Tuples r F) (slot i (c a))) =
      slotInsert (auxiliaryChart k r d) i (c.repr (c a))
    rw [chart_slot_basis, c.repr_self]
    exact (insert_single (fun j => auxiliaryChart k r d (i,j)) a).symm
  exact DFunLike.congr_fun h x

theorem chart_graphSide_range
    (P : Submodule ℂ (Tuples r H)) (b : OrthonormalBasis (Fin k) ℂ H)
    (c : OrthonormalBasis (Fin d) ℂ P) (U : P →ₗ[ℂ] P) (δ : ℂ) :
    (LinearMap.range (graphSide P U δ)).map (tupleMap (chart (r := r) b c).toLinearEquiv.toLinearMap) =
      LinearMap.range (A2ConcreteGraph.installedGraph P
        ((primaryChart k (r*d)).comp b.repr.toLinearEquiv.toLinearMap)
        (slotInsert (auxiliaryChart k r d)) (c.repr.toLinearEquiv.toLinearMap.comp U) δ) := by
  have h := installedGraph_range_map P (primary H (Tuples r P))
    (fun i => (auxiliary H (Tuples r P)).comp (slot i))
    ((primaryChart k (r*d)).comp b.repr.toLinearEquiv.toLinearMap)
    (fun i => (slotInsert (auxiliaryChart k r d) i).comp c.repr.toLinearEquiv.toLinearMap)
    U δ (chart (r := r) b c) (chart_primary (r := r) b c) (chart_slot b c)
  exact h


/-- Uniform detector whose tested rectangular corner belongs to the actual
binary-L² graph module used in the one-step algebra. The coordinate charts
are constructed from the three supplied orthonormal bases. -/
theorem detector_pulls_back_to_graphFork
    {n e : ℕ} [CompleteSpace H]
    (D E : Submodule ℂ (Tuples r H))
    (b : OrthonormalBasis (Fin k) ℂ H)
    (dB : OrthonormalBasis (Fin d) ℂ D) (eB : OrthonormalBasis (Fin e) ℂ E)
    (U : D ≃ₗ[ℂ] D) (V : E ≃ₗ[ℂ] E) (δ : ℂ) (hδ : δ ≠ 0)
    (p : Fin (k+r*e) → Fin n) (q : Fin (k+r*d) → Fin n) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ M : Matrix (Fin n) (Fin n) ℂ, M.rank < r →
      (1/4 : ℝ) ≤ ‖rectHS (M.submatrix p q)‖ → ‖rectHS M‖ ≤ 2 →
      ∃ C : Matrix (Fin (k+r*e)) (Fin (k+r*d)) ℂ,
        pullCross (chart (r := r) b dB) (chart (r := r) b eB) (rectOp C) ∈
          crossAdmissible (LinearMap.range (graphSide D U.toLinearMap δ))
            (LinearMap.range (graphSide E V.toLinearMap δ)) ∧
        ‖pullCross (chart (r := r) b dB) (chart (r := r) b eB) (rectOp C)‖ ≤ 1 ∧
        μ ≤ (Matrix.trace ((M.submatrix p q).conjTranspose * C)).re := by
  let UD := U.trans dB.repr.toLinearEquiv
  let VE := V.trans eB.repr.toLinearEquiv
  obtain ⟨μ, hm, h⟩ := uniform_detector_on_installed_graphs p q E D
    ((primaryChart k (r*e)).comp b.repr.toLinearEquiv.toLinearMap)
    ((primaryChart k (r*d)).comp b.repr.toLinearEquiv.toLinearMap)
    (auxiliaryChart k r e) (auxiliaryChart k r d) VE UD δ hδ
    (auxiliaryChart_injective k r e) (auxiliaryChart_injective k r d)
    (fun x a i => primaryChart_vanish_auxiliary k r e (b.repr x) a i)
    (fun x a i => primaryChart_vanish_auxiliary k r d (b.repr x) a i)
  refine ⟨μ,hm,fun M hr hl hh => ?_⟩
  obtain ⟨C,hC,hCn,hpay⟩ := h M hr hl hh
  refine ⟨C, ?_, (pullCross_norm_le _ _ _).trans hCn, hpay⟩
  apply pullCross_admissible
  rw [chart_graphSide_range D b dB U.toLinearMap δ,
    chart_graphSide_range E b eB V.toLinearMap δ]
  exact hC


/-- The payoff of a matrix-tested cross corner is unchanged on the actual
binary L² fork. Both row projections are the actual side coordinates. -/
theorem pulledPureCross_weightedPair
    {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    {m l a b : ℕ} (eminus : F ≃ₗᵢ[ℂ] Coord l) (eplus : G ≃ₗᵢ[ℂ] Coord m)
    (C : Matrix (Fin m) (Fin l) ℂ)
    (X : Fin a → L2Pair F G) (Y : Fin b → L2Pair F G) (w : Fin a × Fin b → ℂ) :
    a3WeightedPair w (pureCross (pullCross eminus eplus (rectOp C))) X Y =
      A3DetectorBridge.rectWeightedPair C (fun i => eminus (X i).fst)
        (fun j => eplus (Y j).snd) w := by
  unfold a3WeightedPair A3DetectorBridge.rectWeightedPair
  apply Finset.sum_congr rfl
  intro p hp
  rw [WithLp.prod_inner_apply]
  change w p * (⟪(0:F), (Y p.2).fst⟫_ℂ +
    ⟪pullCross eminus eplus (rectOp C) (X p.1).fst, (Y p.2).snd⟫_ℂ) = _
  rw [inner_zero_left, zero_add, pullCross_inner]

end Shifts.A2ConcreteChartDetector

#print axioms Shifts.A2ConcreteChartDetector.chart_primary
#print axioms Shifts.A2ConcreteChartDetector.chart_slot
#print axioms Shifts.A2ConcreteChartDetector.chart_graphSide_range

#print axioms Shifts.A2ConcreteChartDetector.detector_pulls_back_to_graphFork

#print axioms Shifts.A2ConcreteChartDetector.pulledPureCross_weightedPair
