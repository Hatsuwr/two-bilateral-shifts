import Shifts.PhaseBoundedL2FourierRules

noncomputable section
namespace Shifts
open MeasureTheory Filter Polynomial Set
open scoped InnerProductSpace Topology

local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

private def phaseEvalLinearLp : ℂ[X] →ₗ[ℂ] PhaseL2 :=
  phaseBoundedSubmodule.subtype.comp PhaseBoundedL2.evalLinear

private theorem phaseEvalLinearLp_apply (P : ℂ[X]) :
    phaseEvalLinearLp P = phaseAnalyticEvalLp P := rfl

theorem phaseHardy_polynomial_dense_at (f : PhaseL2) (hf : f ∈ haarHardyLevel 0) :
    f ∈ closure (range phaseAnalyticEvalLp) := by
  refine isClosed_closure.mem_of_tendsto (circleFourierBasis.hasSum_repr f) ?_
  apply Eventually.of_forall
  intro S
  apply subset_closure
  let a (k : ℤ) := circleFourierBasis.repr f k
  let P : ℂ[X] := ∑ k ∈ S, a k • X ^ k.toNat
  refine ⟨P, ?_⟩
  rw [← phaseEvalLinearLp_apply, show P = ∑ k ∈ S, a k • X^k.toNat from rfl, map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [map_smul]
  change a k • phaseEvalLinearLp ((X : ℂ[X])^k.toNat) = a k • circleFourierBasis k
  by_cases h : k < 0
  · have ha : a k = 0 := by
      unfold a
      rw [HilbertBasis.repr_apply_apply]
      exact hf k h
    rw [ha, zero_smul, zero_smul]
  · have he : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg (le_of_not_gt h)
    congr 1
    change (PhaseBoundedL2.evalBounded ((X : ℂ[X])^k.toNat)).1 = circleFourierBasis k
    rw [PhaseBoundedL2.evalBounded_X_pow, he]
    exact (congrFun coe_fourierBasis k).symm

theorem phaseHardy_analytic_approx (f : PhaseL2) (hf : f ∈ haarHardyLevel 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ P : ℂ[X], dist f (phaseAnalyticEvalLp P) < ε := by
  obtain ⟨y, ⟨P, rfl⟩, hy⟩ := Metric.mem_closure_iff.1 (phaseHardy_polynomial_dense_at f hf) ε hε
  exact ⟨P, hy⟩


theorem phaseB2_near_analytic_of_near_hardy
    (f g : PhaseL2) (hg : g ∈ haarHardyLevel 0) {ε : ℝ} (hε : 0 < ε)
    (hfg : dist f g ≤ ε) :
    ∃ P : ℂ[X], dist f (phaseAnalyticEvalLp P) ≤ 2*ε := by
  obtain ⟨P, hP⟩ := phaseHardy_analytic_approx g hg hε
  refine ⟨P, (dist_triangle f g _).trans ?_⟩
  linarith

end Shifts
