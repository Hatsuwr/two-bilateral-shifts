import Shifts.ConcreteCircle

/-! The common rotation sequence in #9590, with stage 0 in Lean corresponding
to stage 1 in the text. These arithmetic lemmas do not establish the phase masses. -/

namespace Shifts

def phaseScale (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => (2 * r * phaseScale r k + 1) * phaseScale r k

def phasePeriod (r k : ℕ) : ℕ := 2 * r * phaseScale r k + 1

theorem phaseScale_succ (r k : ℕ) :
    phaseScale r (k + 1) = phasePeriod r k * phaseScale r k := rfl

theorem phaseScale_pos (r k : ℕ) : 0 < phaseScale r k := by
  induction k with
  | zero => exact Nat.one_pos
  | succ k ih => rw [phaseScale_succ]; exact Nat.mul_pos (Nat.succ_pos _) ih

theorem phasePeriod_pos (r k : ℕ) : 0 < phasePeriod r k :=
  Nat.succ_pos _

theorem phaseScale_dvd (r : ℕ) {j k : ℕ} (h : j ≤ k) :
    phaseScale r j ∣ phaseScale r k := by
  induction k, h using Nat.le_induction with
  | base => exact dvd_rfl
  | succ k h ih => exact ih.trans (phaseScale_succ r k ▸ dvd_mul_left _ _)

theorem phasePeriod_dvd_later_scale (r : ℕ) {j k : ℕ} (h : j < k) :
    phasePeriod r j ∣ phaseScale r k := by
  apply Dvd.dvd.trans _ (phaseScale_dvd r (Nat.succ_le_of_lt h))
  rw [phaseScale_succ]
  exact dvd_mul_right _ _

theorem phasePeriod_coprime (r : ℕ) {j k : ℕ} (h : j < k) :
    Nat.Coprime (phasePeriod r j) (phasePeriod r k) := by
  have hd := (phasePeriod_dvd_later_scale r h).mul_left (2 * r)
  change Nat.Coprime (phasePeriod r j) (2 * r * phaseScale r k + 1)
  rw [add_comm, Nat.coprime_add_iff_left hd]
  exact Nat.coprime_one_right _

theorem phasePeriod_pairwise (r : ℕ) :
    Pairwise (fun j k => Nat.Coprime (phasePeriod r j) (phasePeriod r k)) := by
  intro j k h
  rcases lt_or_gt_of_ne h with hj | hk
  · exact phasePeriod_coprime r hj
  · exact (phasePeriod_coprime r hk).symm

theorem phasePeriod_ge_five {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    5 ≤ phasePeriod r k := by
  have hk := phaseScale_pos r k
  unfold phasePeriod
  nlinarith

theorem phaseScale_ge_fivefold {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    5 * phaseScale r k ≤ phaseScale r (k + 1) := by
  rw [phaseScale_succ]
  exact Nat.mul_le_mul_right _ (phasePeriod_ge_five hr k)

/-- Finite geometric majorant for previously inserted phase factors. -/
theorem phaseScale_sum_before {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    4 * (∑ j ∈ Finset.range k, phaseScale r j) + 1 ≤ phaseScale r k := by
  induction k with
  | zero => simp [phaseScale]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h := phaseScale_ge_fivefold hr k
    omega

noncomputable def phaseStageAngle (r k : ℕ) : UnitAddCircle :=
  rationalAngle (phasePeriod r k)

theorem phaseStageAngle_order (r k : ℕ) :
    addOrderOf (phaseStageAngle r k) = phasePeriod r k :=
  rationalAngle_order (phasePeriod_pos r k).ne'

/-- A later-scale circle function sees the earlier rotation as the identity. -/
theorem phaseStageAngle_later_invariant (r : ℕ) {j k : ℕ} (h : j < k) (x : UnitAddCircle) :
    phaseScale r k • haarRotate (phaseStageAngle r j) x = phaseScale r k • x := by
  have hzero : phaseScale r k • phaseStageAngle r j = 0 := by
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero, phaseStageAngle_order]
    exact phasePeriod_dvd_later_scale r h
  simp [haarRotate, nsmul_add, hzero]

end Shifts
