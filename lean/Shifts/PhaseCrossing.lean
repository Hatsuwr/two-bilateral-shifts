import Shifts.ConcretePhaseSequence
import Mathlib.MeasureTheory.Function.Floor

/-! Uniform quantitative margins for the two step-phase regions. Geometric
identification of these numbers with the actual Haar measures is separate. -/

noncomputable section

namespace Shifts

def phaseCrossingFraction (r k : ℕ) : ℝ :=
  (r : ℝ) * phaseScale r k / phasePeriod r k

def phaseEarlierError (r k : ℕ) : ℝ :=
  (r : ℝ) * (∑ j ∈ Finset.range k, (phaseScale r j : ℝ)) / phasePeriod r k

theorem phaseCrossingFraction_bounds {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    (2 : ℝ) / 5 ≤ phaseCrossingFraction r k ∧ phaseCrossingFraction r k ≤ 1 / 2 := by
  have hq : (0 : ℝ) < (phasePeriod r k : ℝ) := by exact_mod_cast phasePeriod_pos r k
  have hr' : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hb : (1 : ℝ) ≤ (phaseScale r k : ℝ) := by exact_mod_cast phaseScale_pos r k
  have hmul : (2 : ℝ) ≤ (r : ℝ) * phaseScale r k := by nlinarith
  unfold phaseCrossingFraction
  constructor
  · rw [le_div_iff₀ hq]
    simp only [phasePeriod, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    nlinarith
  · rw [div_le_iff₀ hq]
    simp only [phasePeriod, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    nlinarith

theorem phaseEarlierError_le {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    phaseEarlierError r k ≤ phaseCrossingFraction r k / 4 := by
  have hq : (0 : ℝ) < (phasePeriod r k : ℝ) := by exact_mod_cast phasePeriod_pos r k
  have h' : 4 * (∑ j ∈ Finset.range k, phaseScale r j) ≤ phaseScale r k := by
    have := phaseScale_sum_before hr k
    omega
  have hreal : (4 : ℝ) * (∑ j ∈ Finset.range k, (phaseScale r j : ℝ)) ≤ phaseScale r k := by
    exact_mod_cast h'
  have h := mul_le_mul_of_nonneg_left hreal (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
  unfold phaseEarlierError phaseCrossingFraction
  rw [div_div, div_le_div_iff₀ hq (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h (le_of_lt hq)]

theorem phaseGoodMargins {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    (3 : ℝ) / 10 ≤ phaseCrossingFraction r k - phaseEarlierError r k ∧
      (3 : ℝ) / 8 ≤ 1 - phaseCrossingFraction r k - phaseEarlierError r k := by
  have hf := phaseCrossingFraction_bounds hr k
  have he := phaseEarlierError_le hr k
  constructor <;> linarith

/-- A positive translation by less than one crosses at most one floor edge.
At the upper end the crossing condition is inclusive. -/
theorem phaseFloor_crossing (t d : ℝ) (hd : 0 ≤ d) (hd' : d < 1) :
    ⌊t + d⌋ = ⌊t⌋ + if (⌊t⌋ : ℝ) + 1 ≤ t + d then 1 else 0 := by
  have hl := Int.floor_le t
  have hu := Int.lt_floor_add_one t
  split
  · next h =>
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith
  · next h =>
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith

end Shifts

namespace Shifts

open MeasureTheory Set Function
open scoped ENNReal

def phaseGridStrip (n : ℕ) (h : ℝ) (j : Fin n) : Set ℝ :=
  Ico (((j : ℕ) + 1 : ℝ) / n - h) (((j : ℕ) + 1 : ℝ) / n)

theorem phaseGridStrip_pairwise {n : ℕ} {h : ℝ} (hsmall : (n : ℝ) * h < 1) :
    Pairwise (Disjoint on phaseGridStrip n h) := by
  intro i j hij
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  suffices step : ∀ i j : Fin n, i < j → Disjoint (phaseGridStrip n h i) (phaseGridStrip n h j) by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact step i j hlt
    · exact (step j i hgt).symm
  intro i j hij
  rw [Set.disjoint_left]
  intro x hx hy
  have hcast : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast (Nat.succ_le_of_lt hij)
  have hall : (((i : ℕ) : ℝ) + 1) / n ≤ (((j : ℕ) : ℝ) + 1) / n - h := by
    apply (div_le_iff₀ hn).2
    have hdiv := div_mul_cancel₀ (((j : ℕ) : ℝ) + 1) hn.ne'
    rw [sub_mul, hdiv]
    nlinarith
  exact (not_le_of_gt hx.2) (hall.trans hy.1)

theorem phaseGridStrip_volume (n : ℕ) {h : ℝ} (_hpos : 0 ≤ h)
    (hsmall : (n : ℝ) * h < 1) :
    volume (⋃ j : Fin n, phaseGridStrip n h j) = ENNReal.ofReal ((n : ℝ) * h) := by
  rw [measure_iUnion (phaseGridStrip_pairwise hsmall) (fun j => measurableSet_Ico)]
  have hv (j : Fin n) : volume (phaseGridStrip n h j) = ENNReal.ofReal h := by
    rw [phaseGridStrip, Real.volume_Ico]
    congr 1
    ring
  simp_rw [hv, tsum_fintype]
  simp [ENNReal.ofReal_mul (Nat.cast_nonneg n), nsmul_eq_mul]


/-- On the half-open real fundamental interval these strips are exactly
the unit increments of the lifted grid phase exponent. -/
theorem phaseGridStrip_crossing {n : ℕ} (hn : 0 < n) {h : ℝ} (hh : 0 ≤ h)
    (hsmall : (n : ℝ) * h < 1) :
    (⋃ j : Fin n, phaseGridStrip n h j) =
      {x ∈ Ico (0 : ℝ) 1 | ⌊(n : ℝ) * (x + h)⌋ = ⌊(n : ℝ) * x⌋ + 1} := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  ext x
  simp only [Set.mem_iUnion, Set.mem_setOf_eq]
  constructor
  · rintro ⟨j, hx⟩
    have hleft : (j : ℝ) + 1 - (n : ℝ) * h ≤ x * n := by
      have hh₁ := mul_le_mul_of_nonneg_right hx.1 hnr.le
      rw [sub_mul, div_mul_cancel₀ _ hnr.ne'] at hh₁
      simpa [mul_comm h (n : ℝ)] using hh₁
    have hright : x * n < (j : ℝ) + 1 := by
      exact (lt_div_iff₀ hnr).1 hx.2
    have hjlt : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.isLt
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
    have hf : ⌊(n : ℝ) * x⌋ = (j : ℕ) := by
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor <;> nlinarith
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · nlinarith
    · nlinarith
    · rw [mul_add, phaseFloor_crossing _ _ (mul_nonneg hnr.le hh) hsmall, hf, if_pos]
      push_cast
      nlinarith
  · rintro ⟨hx, hc⟩
    have h0 : 0 ≤ ⌊(n : ℝ) * x⌋ := Int.floor_nonneg.mpr (mul_nonneg hnr.le hx.1)
    have hk : ⌊(n : ℝ) * x⌋ < (n : ℤ) := by
      apply Int.floor_lt.mpr
      push_cast
      nlinarith [hx.2]
    let j : Fin n := ⟨⌊(n : ℝ) * x⌋.toNat, by omega⟩
    have hj : ((j : ℕ) : ℤ) = ⌊(n : ℝ) * x⌋ := Int.toNat_of_nonneg h0
    have hjr : (j : ℝ) = (⌊(n : ℝ) * x⌋ : ℝ) := by exact_mod_cast hj
    have h1 := Int.le_floor.mp (le_of_eq hc.symm)
    have h2 := Int.lt_floor_add_one ((n : ℝ) * x)
    refine ⟨j, ?_, ?_⟩
    · apply sub_le_iff_le_add.mpr
      apply (div_le_iff₀ hnr).2
      rw [hjr]
      push_cast at h1
      nlinarith
    · apply (lt_div_iff₀ hnr).2
      rw [hjr]
      nlinarith


def phaseGridIncrement (n : ℕ) (h x : ℝ) : ℤ :=
  ⌊(n : ℝ) * (x + h)⌋ - ⌊(n : ℝ) * x⌋

theorem phaseGridIncrement_periodic (n : ℕ) (h : ℝ) :
    Periodic (phaseGridIncrement n h) 1 := by
  intro x
  unfold phaseGridIncrement
  have h1 : (n : ℝ) * (x + 1 + h) = (n : ℝ) * (x + h) + (n : ℤ) := by push_cast; ring
  have h2 : (n : ℝ) * (x + 1) = (n : ℝ) * x + (n : ℤ) := by push_cast; ring
  rw [h1, h2, Int.floor_add_intCast, Int.floor_add_intCast]
  omega

def phaseCircleIncrement (n : ℕ) (h : ℝ) : UnitAddCircle → ℤ :=
  (phaseGridIncrement_periodic n h).lift

theorem phaseCircleIncrement_coe (n : ℕ) (h x : ℝ) :
    phaseCircleIncrement n h (x : UnitAddCircle) = phaseGridIncrement n h x := rfl


def phaseCircleCrossingSet (n : ℕ) (h : ℝ) : Set UnitAddCircle :=
  {x | phaseCircleIncrement n h x = 1}

theorem phaseCircleCrossingSet_measurable (n : ℕ) (h : ℝ) :
    MeasurableSet (phaseCircleCrossingSet n h) := by
  apply measurableSet_quotient.mpr
  change MeasurableSet ((phaseGridIncrement n h) ⁻¹' {1})
  have hf : Measurable (phaseGridIncrement n h) :=
    (Int.measurable_floor.comp (measurable_const.mul (measurable_id.add_const h))).sub
      (Int.measurable_floor.comp (measurable_const.mul measurable_id))
  exact hf (measurableSet_singleton 1)

local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

theorem phaseCircleCrossingSet_measure {n : ℕ} (hn : 0 < n) {h : ℝ} (hh : 0 ≤ h)
    (hsmall : (n : ℝ) * h < 1) :
    circleHaar (phaseCircleCrossingSet n h) = ENNReal.ofReal ((n : ℝ) * h) := by
  have hv : (volume : Measure UnitAddCircle) = circleHaar := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    simp
  rw [← hv, AddCircle.add_projection_respects_measure (1 : ℝ) 0 (phaseCircleCrossingSet_measurable n h)]
  simp only [zero_add]
  rw [measure_congr ((Filter.EventuallyEq.rfl).inter (Ico_ae_eq_Ioc (μ := volume)).symm)]
  have hpre : (QuotientAddGroup.mk ⁻¹' phaseCircleCrossingSet n h) ∩ Ico (0 : ℝ) 1 =
      ⋃ j : Fin n, phaseGridStrip n h j := by
    rw [phaseGridStrip_crossing hn hh hsmall]
    ext x
    change (phaseGridIncrement n h x = 1 ∧ x ∈ Ico (0 : ℝ) 1) ↔
      x ∈ Ico (0 : ℝ) 1 ∧ ⌊(n : ℝ) * (x + h)⌋ = ⌊(n : ℝ) * x⌋ + 1
    unfold phaseGridIncrement
    constructor
    · rintro ⟨he, hx⟩
      exact ⟨hx, by simpa [add_comm] using (sub_eq_iff_eq_add.mp he)⟩
    · rintro ⟨hx, he⟩
      exact ⟨sub_eq_iff_eq_add.mpr (by simpa [add_comm] using he), hx⟩
  rw [hpre]
  exact phaseGridStrip_volume n hh hsmall

end Shifts
