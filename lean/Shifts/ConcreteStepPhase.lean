import Shifts.PhaseCrossing
import Shifts.Phase

noncomputable section

open MeasureTheory Set Function
open scoped ENNReal ComplexConjugate

namespace Shifts

def phaseStepLift (n : ℕ) (ξ : Circle) (x : ℝ) : Circle :=
  ξ ^ ⌊(n : ℝ) * x⌋

theorem phaseStepLift_periodic (n : ℕ) (ξ : Circle) (hξ : ξ ^ n = 1) :
    Periodic (phaseStepLift n ξ) 1 := by
  intro x
  unfold phaseStepLift
  have h : (n : ℝ) * (x + 1) = (n : ℝ) * x + (n : ℤ) := by push_cast; ring
  rw [h, Int.floor_add_intCast, zpow_add, zpow_natCast, hξ, mul_one]

def phaseStep (n : ℕ) (ξ : Circle) (hξ : ξ ^ n = 1) : UnitAddCircle → Circle :=
  (phaseStepLift_periodic n ξ hξ).lift

theorem phaseStep_measurable (n : ℕ) (ξ : Circle) (hξ : ξ ^ n = 1) :
    Measurable (fun x => (phaseStep n ξ hξ x : ℂ)) := by
  apply QuotientAddGroup.measurable_from_quotient.mpr
  change Measurable (fun x => (phaseStepLift n ξ x : ℂ))
  exact (measurable_of_countable (fun i : ℤ => (ξ ^ i : Circle).val)).comp
    (Int.measurable_floor.comp (measurable_const.mul measurable_id))

theorem phaseStep_ratio_pow (n : ℕ) (ξ : Circle) (hξ : ξ ^ n = 1) (h : ℝ)
    (x : UnitAddCircle) :
    (phaseStep n ξ hξ x)⁻¹ * phaseStep n ξ hξ (haarRotate (h : UnitAddCircle) x) =
      ξ ^ phaseCircleIncrement n h x := by
  induction x using QuotientAddGroup.induction_on
  rename_i x
  change (phaseStep n ξ hξ (x : UnitAddCircle))⁻¹ *
      phaseStep n ξ hξ ((h : UnitAddCircle) + (x : UnitAddCircle)) =
        ξ ^ phaseGridIncrement n h x
  rw [← AddCircle.coe_add, add_comm h x]
  change (ξ ^ ⌊(n : ℝ) * x⌋)⁻¹ * ξ ^ ⌊(n : ℝ) * (x + h)⌋ =
    ξ ^ (⌊(n : ℝ) * (x + h)⌋ - ⌊(n : ℝ) * x⌋)
  rw [zpow_sub, mul_comm]

theorem phaseCircleIncrement_cases (n : ℕ) {h : ℝ} (hh : 0 ≤ h)
    (hsmall : (n : ℝ) * h < 1) (x : UnitAddCircle) :
    phaseCircleIncrement n h x = 0 ∨ phaseCircleIncrement n h x = 1 := by
  induction x using QuotientAddGroup.induction_on
  rename_i x
  change phaseGridIncrement n h x = 0 ∨ phaseGridIncrement n h x = 1
  unfold phaseGridIncrement
  rw [mul_add, phaseFloor_crossing _ _ (mul_nonneg (Nat.cast_nonneg n) hh) hsmall]
  split <;> omega

theorem phaseStep_ratio_of_crossing (n : ℕ) (ξ : Circle) (hξ : ξ ^ n = 1)
    {h : ℝ} {x : UnitAddCircle} (hx : x ∈ phaseCircleCrossingSet n h) :
    (phaseStep n ξ hξ x)⁻¹ * phaseStep n ξ hξ (haarRotate (h : UnitAddCircle) x) = ξ := by
  rw [phaseStep_ratio_pow]
  change phaseCircleIncrement n h x = 1 at hx
  rw [hx, zpow_one]

theorem phaseStep_ratio_of_not_crossing (n : ℕ) (ξ : Circle) (hξ : ξ ^ n = 1) {h : ℝ}
    (hh : 0 ≤ h) (hsmall : (n : ℝ) * h < 1) {x : UnitAddCircle}
    (hx : x ∉ phaseCircleCrossingSet n h) :
    (phaseStep n ξ hξ x)⁻¹ * phaseStep n ξ hξ (haarRotate (h : UnitAddCircle) x) = 1 := by
  rw [phaseStep_ratio_pow]
  rcases phaseCircleIncrement_cases n hh hsmall x with h₀ | h₁
  · rw [h₀, zpow_zero]
  · exact (hx h₁).elim

def phaseGridSize (r j : ℕ) := r * phaseScale r j

def phaseStepStage (r : ℕ) (ξ : Circle) (hξ : ξ ^ r = 1) (j : ℕ) :=
  phaseStep (phaseGridSize r j) ξ (by simp [phaseGridSize, pow_mul, hξ])

def phaseStepProduct (r : ℕ) (ξ : Circle) (hξ : ξ ^ r = 1) (k : ℕ)
    (x : UnitAddCircle) : Circle :=
  ∏ j ∈ Finset.range (k + 1), phaseStepStage r ξ hξ j x

def concretePhaseRatio (r : ℕ) (ξ : Circle) (hξ : ξ ^ r = 1) (k : ℕ)
    (x : UnitAddCircle) : ℂ :=
  ((phaseStepProduct r ξ hξ k x)⁻¹ *
    phaseStepProduct r ξ hξ k (haarRotate (phaseStageAngle r k) x) : Circle).val

theorem concretePhaseRatio_eq_real (r : ℕ) (ξ : Circle) (hξ : ξ ^ r = 1) (k : ℕ)
    (x : UnitAddCircle) :
    concretePhaseRatio r ξ hξ k x = conj (phaseStepProduct r ξ hξ k x : ℂ) *
      (phaseStepProduct r ξ hξ k (haarRotate (phaseStageAngle r k) x) : ℂ) := by
  rw [concretePhaseRatio, Circle.coe_mul, Circle.coe_inv_eq_conj]

theorem phaseStepProduct_measurable (r : ℕ) (ξ : Circle) (hξ : ξ ^ r = 1) (k : ℕ) :
    Measurable (fun x => (phaseStepProduct r ξ hξ k x : ℂ)) := by
  change Measurable (fun x => Circle.coeHom (∏ j ∈ Finset.range (k + 1),
    phaseStepStage r ξ hξ j x))
  simp_rw [map_prod]
  exact Finset.measurable_prod _ (fun j _ => phaseStep_measurable _ ξ _)

theorem concretePhaseRatio_measurable (r : ℕ) (ξ : Circle) (hξ : ξ ^ r = 1) (k : ℕ) :
    Measurable (concretePhaseRatio r ξ hξ k) := by
  change Measurable (fun x => concretePhaseRatio r ξ hξ k x)
  simp_rw [concretePhaseRatio_eq_real]
  have hp := phaseStepProduct_measurable r ξ hξ k
  exact (Complex.continuous_conj.measurable.comp hp).mul
    (hp.comp (haarRotate_preserves _).measurable)

theorem concretePhaseRatio_norm (r : ℕ) (ξ : Circle) (hξ : ξ ^ r = 1) (k : ℕ)
    (x : UnitAddCircle) : ‖concretePhaseRatio r ξ hξ k x‖ = 1 :=
  Circle.norm_coe _


def phaseRotationStep (r k : ℕ) : ℝ := 1 / phasePeriod r k

def stageCrosses (r j k : ℕ) := phaseCircleCrossingSet (phaseGridSize r j) (phaseRotationStep r k)

def priorStageCrosses (r k : ℕ) : Set UnitAddCircle :=
  ⋃ j ∈ Finset.range k, stageCrosses r j k

theorem phaseGridSize_mul_step_lt_one (r : ℕ) {j k : ℕ} (hjk : j ≤ k) :
    (phaseGridSize r j : ℝ) * phaseRotationStep r k < 1 := by
  have hd := Nat.le_of_dvd (phaseScale_pos r k) (phaseScale_dvd r hjk)
  have hle : (phaseGridSize r j : ℝ) ≤ phaseGridSize r k := by
    exact_mod_cast Nat.mul_le_mul_left r hd
  have hq : (0 : ℝ) < (phasePeriod r k : ℝ) := by exact_mod_cast phasePeriod_pos r k
  unfold phaseRotationStep
  rw [mul_one_div, div_lt_iff₀ hq, one_mul]
  apply lt_of_le_of_lt hle
  exact_mod_cast (by unfold phaseGridSize phasePeriod; rw [Nat.mul_assoc]; omega : phaseGridSize r k < phasePeriod r k)

theorem stageCrosses_measure {r : ℕ} (hr : 2 ≤ r) {j k : ℕ} (hjk : j ≤ k) :
    circleHaar (stageCrosses r j k) = ENNReal.ofReal ((r : ℝ) * phaseScale r j /
      phasePeriod r k) := by
  have hn : 0 < phaseGridSize r j := Nat.mul_pos (by omega) (phaseScale_pos r j)
  rw [stageCrosses, phaseCircleCrossingSet_measure hn (by unfold phaseRotationStep; positivity)
    (phaseGridSize_mul_step_lt_one r hjk)]
  simp [phaseGridSize, phaseRotationStep, div_eq_mul_inv, mul_assoc]

theorem priorStageCrosses_measure_le {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    circleHaar (priorStageCrosses r k) ≤ ENNReal.ofReal (phaseEarlierError r k) := by
  refine (measure_biUnion_finset_le _ _).trans ?_
  rw [phaseEarlierError, Finset.mul_sum, Finset.sum_div]
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  exact Finset.sum_le_sum fun j hj => (stageCrosses_measure hr (Finset.mem_range.mp hj).le).le

theorem concretePhaseRatio_factor (r : ℕ) (ξ : Circle) (hξ : ξ ^ r = 1) (k : ℕ)
    (x : UnitAddCircle) (hx : x ∉ priorStageCrosses r k) :
    concretePhaseRatio r ξ hξ k x =
      ((phaseStepStage r ξ hξ k x)⁻¹ *
        phaseStepStage r ξ hξ k (haarRotate (phaseStageAngle r k) x) : Circle).val := by
  have he (j : ℕ) (hj : j ∈ Finset.range k) :
      (phaseStepStage r ξ hξ j x)⁻¹ *
        phaseStepStage r ξ hξ j (haarRotate (phaseStageAngle r k) x) = 1 := by
    change (phaseStepStage r ξ hξ j x)⁻¹ *
      phaseStepStage r ξ hξ j (haarRotate ((phaseRotationStep r k : ℝ) : UnitAddCircle) x) = 1
    exact phaseStep_ratio_of_not_crossing _ ξ _ (by unfold phaseRotationStep; positivity)
      (phaseGridSize_mul_step_lt_one r (Finset.mem_range.mp hj).le)
      (fun hxj => hx (Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨hj, hxj⟩⟩))
  unfold concretePhaseRatio phaseStepProduct
  simp only [Finset.prod_range_succ, mul_inv_rev]
  congr 1
  rw [mul_assoc, ← mul_assoc ((∏ j ∈ Finset.range k, phaseStepStage r ξ hξ j x)⁻¹),
    ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, Finset.prod_eq_one he, one_mul]


theorem stageCrosses_measurable (r j k : ℕ) : MeasurableSet (stageCrosses r j k) :=
  phaseCircleCrossingSet_measurable _ _

theorem priorStageCrosses_measurable (r k : ℕ) : MeasurableSet (priorStageCrosses r k) := by
  exact MeasurableSet.biUnion (Finset.countable_toSet _) fun j _ => stageCrosses_measurable r j k

theorem concretePhaseRatio_two_masses {r : ℕ} (hr : 2 ≤ r) (ξ : Circle)
    (hξ : ξ ^ r = 1) (k : ℕ) :
    Phase.Mass circleHaar (ENNReal.ofReal (3 / 8)) (concretePhaseRatio r ξ hξ k) 1 ∧
    Phase.Mass circleHaar (ENNReal.ofReal (3 / 10)) (concretePhaseRatio r ξ hξ k) ξ := by
  let A := stageCrosses r k k
  let B := priorStageCrosses r k
  have hA : MeasurableSet A := stageCrosses_measurable r k k
  have hB : MeasurableSet B := priorStageCrosses_measurable r k
  have hAm : circleHaar A = ENNReal.ofReal (phaseCrossingFraction r k) :=
    stageCrosses_measure hr le_rfl
  have hAc : circleHaar Aᶜ = ENNReal.ofReal (1 - phaseCrossingFraction r k) := by
    rw [measure_compl hA (measure_ne_top _ _), measure_univ, hAm,
      ENNReal.ofReal_sub _ (by unfold phaseCrossingFraction; positivity), ENNReal.ofReal_one]
  have hBm : circleHaar B ≤ ENNReal.ofReal (phaseEarlierError r k) :=
    priorStageCrosses_measure_le hr k
  have he : 0 ≤ phaseEarlierError r k := by unfold phaseEarlierError; positivity
  have hbound (d t : ℝ) (E : Set UnitAddCircle) (ht : circleHaar E = ENNReal.ofReal t)
      (hd : d ≤ t - phaseEarlierError r k) :
      ENNReal.ofReal d ≤ circleHaar (E \ B) := by
    refine (ENNReal.ofReal_le_ofReal hd).trans ?_
    rw [ENNReal.ofReal_sub _ he, ← ht]
    exact (tsub_le_tsub_left hBm _).trans le_measure_diff
  refine ⟨⟨Aᶜ \ B, hA.compl.diff hB, hbound _ _ _ hAc (phaseGoodMargins hr k).2, ?_⟩,
    ⟨A \ B, hA.diff hB, hbound _ _ _ hAm (phaseGoodMargins hr k).1, ?_⟩⟩
  · apply Filter.Eventually.of_forall
    intro x hx
    rw [concretePhaseRatio_factor r ξ hξ k x hx.2]
    have h := phaseStep_ratio_of_not_crossing (phaseGridSize r k) ξ
      (by simp [phaseGridSize, pow_mul, hξ]) (by unfold phaseRotationStep; positivity)
      (phaseGridSize_mul_step_lt_one r le_rfl) hx.1
    exact congrArg (fun z : Circle => (z : ℂ)) h
  · apply Filter.Eventually.of_forall
    intro x hx
    rw [concretePhaseRatio_factor r ξ hξ k x hx.2]
    have h := phaseStep_ratio_of_crossing (phaseGridSize r k) ξ
      (by simp [phaseGridSize, pow_mul, hξ]) hx.1
    exact congrArg (fun z : Circle => (z : ℂ)) h


def unitCircleHom : Multiplicative UnitAddCircle →* Circle where
  toFun x := AddCircle.toCircle x.toAdd
  map_one' := AddCircle.toCircle_zero
  map_mul' x y := AddCircle.toCircle_add x.toAdd y.toAdd

theorem unitCircleHom_injective : Injective unitCircleHom := by
  intro x y h
  exact AddCircle.injective_toCircle (T := (1 : ℝ)) (by norm_num) h

def concretePhaseRoot (r : ℕ) : Circle := AddCircle.toCircle (rationalAngle r)

theorem concretePhaseRoot_complex_order {r : ℕ} (hr : r ≠ 0) :
    orderOf (concretePhaseRoot r : ℂ) = r := by
  let F := Circle.coeHom.comp unitCircleHom
  have hF : Injective F := Subtype.coe_injective.comp unitCircleHom_injective
  change orderOf (F (Multiplicative.ofAdd (rationalAngle r))) = r
  rw [orderOf_injective F hF, orderOf_ofAdd_eq_addOrderOf, rationalAngle_order hr]

theorem concretePhaseRoot_pow {r : ℕ} (hr : r ≠ 0) : concretePhaseRoot r ^ r = 1 := by
  apply (Subtype.coe_injective : Injective Circle.coeHom)
  change Circle.coeHom (concretePhaseRoot r ^ r) = Circle.coeHom 1
  rw [map_pow, map_one]
  calc
    _ = Circle.coeHom (concretePhaseRoot r) ^ orderOf (Circle.coeHom (concretePhaseRoot r)) := by
      have ho : orderOf (Circle.coeHom (concretePhaseRoot r)) = r := concretePhaseRoot_complex_order hr
      rw [ho]
    _ = 1 := pow_orderOf_eq_one _

/-- The actual chosen phase sequence has a root of exact order r and both
fixed masses at every stage; an asymptotic loss bound is not needed. -/
theorem concretePhaseSequence_two_masses {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    let ξ := concretePhaseRoot r
    let hξ := concretePhaseRoot_pow (r := r) (by omega)
    orderOf (ξ : ℂ) = r ∧
    Phase.Mass circleHaar (ENNReal.ofReal (3 / 8)) (concretePhaseRatio r ξ hξ k) 1 ∧
    Phase.Mass circleHaar (ENNReal.ofReal (3 / 10)) (concretePhaseRatio r ξ hξ k) ξ := by
  dsimp only
  exact ⟨concretePhaseRoot_complex_order (by omega),
    concretePhaseRatio_two_masses hr _ _ k⟩


theorem circleCoord_injective : Injective circleCoord := by
  intro x y h
  apply AddCircle.injective_toCircle (T := (1 : ℝ)) (by norm_num)
  apply Subtype.coe_injective
  simpa only [fourier_one] using h

local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

def phaseProductExtension (r : ℕ) (ξ : Circle) (hξ : ξ ^ r = 1) (k : ℕ) : ℂ → ℂ :=
  Function.extend circleCoord (fun x => (phaseStepProduct r ξ hξ k x : ℂ)) (fun _ => 1)

theorem phaseProductExtension_measurable (r : ℕ) (ξ : Circle) (hξ : ξ ^ r = 1) (k : ℕ) :
    Measurable (phaseProductExtension r ξ hξ k) :=
  (circleCoord.continuous.isClosedEmbedding circleCoord_injective).measurableEmbedding.measurable_extend
    (phaseStepProduct_measurable r ξ hξ k) measurable_const

theorem phaseProductExtension_at_coord (r : ℕ) (ξ : Circle) (hξ : ξ ^ r = 1)
    (k : ℕ) (x : UnitAddCircle) :
    phaseProductExtension r ξ hξ k (circleCoord x) = phaseStepProduct r ξ hξ k x :=
  circleCoord_injective.extend_apply _ _ x

theorem phaseProductExtension_norm (r : ℕ) (ξ : Circle) (hξ : ξ ^ r = 1) (k : ℕ) (z : ℂ) :
    ‖phaseProductExtension r ξ hξ k z‖ = 1 := by
  by_cases hz : ∃ x, circleCoord x = z
  · obtain ⟨x, rfl⟩ := hz
    rw [phaseProductExtension_at_coord]
    exact Circle.norm_coe _
  · rw [phaseProductExtension, Function.extend_apply' _ _ _ hz, norm_one]

theorem rationalWeight_concretePhase (r : ℕ) (ξ : Circle) (hξ : ξ ^ r = 1) (k m : ℕ)
    (x : UnitAddCircle) :
    rationalWeight (phasePeriod r k) m (phaseProductExtension r ξ hξ k) x =
      circleCoord x ^ m * concretePhaseRatio r ξ hξ k x := by
  unfold rationalWeight circleCoboundaryWeight
  rw [← circleCoord_add, phaseProductExtension_at_coord, phaseProductExtension_at_coord,
    concretePhaseRatio_eq_real, phaseStageAngle, mul_assoc]

def concretePhaseStageUnitary (r : ℕ) (ξ : Circle) (hξ : ξ ^ r = 1) (k m : ℕ) :=
  rationalWeightedHaarUnitary (p := 2) (phasePeriod r k) m
    (phaseProductExtension_measurable r ξ hξ k) (phaseProductExtension_norm r ξ hξ k)

theorem concretePhaseStageUnitary_ae (r : ℕ) (ξ : Circle) (hξ : ξ ^ r = 1)
    (k m : ℕ) (f : Lp ℂ 2 circleHaar) :
    concretePhaseStageUnitary r ξ hξ k m f =ᵐ[circleHaar]
      fun x => (circleCoord x ^ m * concretePhaseRatio r ξ hξ k x) *
        f (haarRotate (phaseStageAngle r k) x) := by
  have h := weightedCompositionLp_ae
    (rationalWeight_measurable (phasePeriod r k) m
      (phaseProductExtension_measurable r ξ hξ k)).aestronglyMeasurable
    (.of_forall (rationalWeight_norm (phasePeriod r k) m (phaseProductExtension_norm r ξ hξ k)))
    (haarRotate (phaseStageAngle r k)) (haarRotate_preserves _) f
  simpa only [rationalWeight_concretePhase] using h


theorem concretePhaseStageUnitary_period_linear (r : ℕ) (ξ : Circle) (hξ : ξ ^ r = 1)
    (k m : ℕ) :
    let q := phasePeriod r k
    (((concretePhaseStageUnitary r ξ hξ k m).toLinearIsometry).toLinearMap ^ q) =
      circleCoord (phaseStageAngle r k) ^ (m * (q * (q - 1) / 2)) •
        ((circleFourierGenerator (p := 2)).toLinearMap ^ (m * q)) :=
  rationalWeightedHaarRotation_period_linear (phasePeriod_pos r k).ne'
    (phaseProductExtension_measurable r ξ hξ k) (phaseProductExtension_norm r ξ hξ k)

end Shifts
