import Shifts.A2AdaptiveMotionScale
import Shifts.A2AdaptiveBudget

noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 160000
namespace Shifts.A2AdaptiveTowerRecursion
open Shifts.A2PackedStage Shifts.A2PackedTower Shifts.A2AdaptiveMotionScale

universe u
variable {r : ℕ}

structure State (r : ℕ) where
  packed : Packed.{u} r
  clearance : ℝ
  positive : 0 < clearance
  upper : clearance ≤ 1

structure Schedule (r : ℕ) where
  detector : Packed.{u} r → StepParameters → {μ : ℝ // 0 < μ}
  weight : ℝ
  weight_ge : 1 ≤ weight
  motion : ℕ → ℝ
  motion_pos : ∀ j, 0 < motion j

variable (q : Schedule.{u} r)

def localGamma (j : ℕ) (x : State.{u} r) : ℝ :=
  ((1/2 : ℝ)^j * x.clearance) / (64*q.weight)

theorem gamma_pos (j : ℕ) (x : State.{u} r) : 0 < localGamma q j x := by
  unfold localGamma
  have hw : 0 < q.weight := zero_lt_one.trans_le q.weight_ge
  exact div_pos (mul_pos (pow_pos (by norm_num) _) x.positive) (by positivity)

theorem gamma_le (j : ℕ) (x : State.{u} r) : localGamma q j x ≤ 1 := by
  have hw : 0 < 64*q.weight := by linarith [q.weight_ge]
  have hp : (1/2 : ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold localGamma
  apply (div_le_iff₀ hw).2
  calc
    _ ≤ (1/2 : ℝ)^j * 1 := mul_le_mul_of_nonneg_left x.upper (by positivity)
    _ ≤ 1 := by simpa using hp
    _ ≤ 1 * (64*q.weight) := by linarith [q.weight_ge]

def parameters (j : ℕ) (x : State.{u} r) (s : Packed.{u} r) : StepParameters :=
  params s (localGamma q j x) (gamma_pos q j x) (gamma_le q j x) (q.motion j) (q.motion_pos j)

def advance (j : ℕ) (x : State.{u} r) : State.{u} r :=
  let p := parameters q j x x.packed
  let μ := q.detector x.packed p
  ⟨next x.packed (chosen x.packed p) p.scale, min x.clearance μ,
    lt_min x.positive μ.property, (min_le_left _ _).trans x.upper⟩

def history (s : Packed.{u} r) : ℕ → State.{u} r
  | 0 => ⟨s,1,zero_lt_one,le_rfl⟩
  | j+1 => advance q j (history s j)

def policy (s : Packed.{u} r) (j : ℕ) (old : Packed.{u} r) :=
  parameters q j (history q s j) old

theorem policy_recovers_history (s : Packed.{u} r) (j : ℕ) :
    stage s (policy q s) j = (history q s j).packed := by
  induction j with
  | zero => rfl
  | succ j ih =>
    unfold stage
    rw [ih]
    rfl

/-- The detector of an actual step is recorded in the prefix before the
next shrink is selected, not fixed by a circular global choice. -/
def fixedMargin (s : Packed.{u} r) (j : ℕ) : {μ : ℝ // 0 < μ} :=
  let x := history q s j
  q.detector x.packed (parameters q j x x.packed)

theorem clearance_after (s : Packed.{u} r) (j : ℕ) :
    (history q s (j+1)).clearance ≤ fixedMargin q s j := min_le_right _ _

theorem clearance_antitone (s : Packed.{u} r) : Antitone (fun j => (history q s j).clearance) :=
  antitone_nat_of_succ_le (fun j => min_le_left _ _)

theorem fixed_margin_tail (s : Packed.{u} r) (j : ℕ) :
    Summable (fun k => q.weight * (policy q s (j+1+k) (stage s (policy q s) (j+1+k))).gamma) ∧
    (∑' k, q.weight * (policy q s (j+1+k) (stage s (policy q s) (j+1+k))).gamma) ≤
      (fixedMargin q s j : ℝ) / 32 := by
  have hw : 0 < q.weight := zero_lt_one.trans_le q.weight_ge
  apply A3FixedStageBudget.fixed_stage_tail
  · intro k
    exact mul_nonneg hw.le (policy q s _ _).gamma_pos.le
  · intro k
    have hcl : (history q s (j+1+k)).clearance ≤ fixedMargin q s j :=
      (clearance_antitone q s (Nat.le_add_right _ _)).trans (clearance_after q s j)
    have hp : (1/2 : ℝ)^(j+1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    change q.weight * localGamma q (j+1+k) (history q s (j+1+k)) ≤ _
    have hf : q.weight * localGamma q (j+1+k) (history q s (j+1+k)) =
        ((1/2 : ℝ)^(j+1+k) * (history q s (j+1+k)).clearance) / 64 := by
      unfold localGamma
      field_simp [hw.ne'] <;> ring
    rw [hf,pow_add]
    calc
      _ ≤ ((1/2 : ℝ)^(j+1) * (1/2 : ℝ)^k * (fixedMargin q s j : ℝ))/64 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcl (by positivity)) (by norm_num)
      _ ≤ (1 * (1/2 : ℝ)^k * (fixedMargin q s j : ℝ))/64 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hp (by positivity)) (fixedMargin q s j).property.le) (by norm_num)
      _ = _ := by ring

end Shifts.A2AdaptiveTowerRecursion

#print axioms Shifts.A2AdaptiveTowerRecursion.history
#print axioms Shifts.A2AdaptiveTowerRecursion.policy_recovers_history
#print axioms Shifts.A2AdaptiveTowerRecursion.fixed_margin_tail
