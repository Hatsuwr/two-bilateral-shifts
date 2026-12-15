import Shifts.PhaseLaurentSpectralFactor

noncomputable section

namespace Shifts
open MeasureTheory Matrix
open scoped Matrix
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

theorem phaseStrictLaurentApproxL2 (f : PhaseL2) (hf : ∀ᵐ x ∂circleHaar, ‖f x‖ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : PhaseLaurent, ‖(p : C(UnitAddCircle, ℂ))‖ < 1 ∧
      ‖phaseContinuousToL2 p - f‖ < ε := by
  obtain ⟨g, hg, hgn, hgf⟩ := phaseBoundedLaurentApproxL2 f hf (show 0 < ε/2 by positivity)
  let d : ℝ := min (ε/4) (1/2)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  have hd₁ : d ≤ 1/2 := min_le_right _ _
  have hdε : d ≤ ε/4 := min_le_left _ _
  let s : ℂ := ((1-d : ℝ) : ℂ)
  have hs : ‖s‖ = 1-d := by
    dsimp only [s]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have hs' : ‖s-1‖ = d := by
    dsimp only [s]
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_sub_cancel_left, norm_neg,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
  refine ⟨⟨s • g, (fourierSubalgebra (T := (1 : ℝ))).smul_mem hg s⟩, ?_, ?_⟩
  · change ‖s • g‖ < 1
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg s) hgn).trans_lt (by rw [hs]; linarith)
  · change ‖phaseContinuousToL2 (s • g) - f‖ < ε
    rw [map_smul]
    have hdev : ‖s • phaseContinuousToL2 g - phaseContinuousToL2 g‖ ≤ d := by
      calc
        _ = ‖(s-1) • phaseContinuousToL2 g‖ := by rw [sub_smul, one_smul]
        _ ≤ _ := by
          rw [norm_smul, hs']
          exact mul_le_of_le_one_right hd.le ((phaseContinuousToL2_contract g).trans hgn)
    have ht : ‖s • phaseContinuousToL2 g - f‖ ≤
        ‖s • phaseContinuousToL2 g - phaseContinuousToL2 g‖ + ‖phaseContinuousToL2 g - f‖ := by
      calc
        _ = ‖(s • phaseContinuousToL2 g - phaseContinuousToL2 g) + (phaseContinuousToL2 g - f)‖ := by
          rw [sub_add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
    linarith

/-- Actual determinant-one Laurent matrix, with pointwise HS² error bounded
by the scalar approximation error. No factor hypothesis remains. -/
theorem phaseLaurent_matrix_factor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : PhaseLaurent) (hp : ‖(p : C(UnitAddCircle, ℂ))‖ < 1) :
    ∃ M : Matrix (Option ι) (Option ι) PhaseLaurent,
      (∀ x, PhaseDetOneUnitary ((phaseLaurentEval x).mapMatrix M)) ∧
      (∀ (x : UnitAddCircle) (z : Circle), z ^ (Fintype.card ι + 1) = 1 →
        phaseHS2 ((phaseLaurentEval x).mapMatrix M - (z : ℂ) • 1) ≤
          2 * (Fintype.card ι : ℝ)^2 *
            (‖phaseLaurentEval x p - (z : ℂ)‖^2 + 2*‖phaseLaurentEval x p - (z : ℂ)‖)) := by
  obtain ⟨q, hq⟩ := phaseLaurent_spectralFactor p hp
  refine ⟨phaseLaurentStarProduct p q, ?_, ?_⟩
  · intro x
    rw [phaseLaurentStarProduct_eval]
    exact phaseStarProduct_unitary _ _ (hq x)
  · intro x z hz
    rw [phaseLaurentStarProduct_eval]
    exact phaseStarProduct_HS2_bound_in_p z hz _ _ (hq x)

end Shifts
