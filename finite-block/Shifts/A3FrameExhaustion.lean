import Shifts.A3ProjectionLoss
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Tactic.Linarith

noncomputable section
namespace Shifts
open Filter
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {k m n : ℕ}

def a3FrameEnergy (K : Submodule ℂ E) [CompleteSpace K] (X : Fin k → E) : ℝ :=
  ∑ i, ‖X i - K.orthogonalProjection (X i)‖ ^ 2

theorem a3FrameEnergy_nonneg (K : Submodule ℂ E) [CompleteSpace K] (X : Fin k → E) :
    0 ≤ a3FrameEnergy K X := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem a3FrameEnergy_tendsto_zero (K : ℕ → Submodule ℂ E) [∀ j, CompleteSpace (K j)]
    (hmono : Monotone K) (hdense : ⊤ ≤ (⨆ j, K j).topologicalClosure) (X : Fin k → E) :
    Tendsto (fun j => a3FrameEnergy (K j) X) atTop (𝓝 0) := by
  unfold a3FrameEnergy
  have hp (i : Fin k) : Tendsto (fun j => ‖X i - (K j).orthogonalProjection (X i)‖ ^ 2)
      atTop (𝓝 0) := by
    have h := (Submodule.orthogonalProjection_tendsto_self K hmono (X i) hdense)
    have hconst : Tendsto (fun _ : ℕ => X i) atTop (𝓝 (X i)) := tendsto_const_nhds
    simpa only [sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      ((hconst.sub h).norm.pow 2)
  simpa using tendsto_finset_sum Finset.univ (fun i _ => hp i)

theorem a3_two_frames_choose_stage (K : ℕ → Submodule ℂ E) [∀ j, CompleteSpace (K j)]
    (hmono : Monotone K) (hdense : ⊤ ≤ (⨆ j, K j).topologicalClosure)
    (X : Fin m → E) (Y : Fin n → E) (start : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ j, start ≤ j ∧ a3FrameEnergy (K j) X + a3FrameEnergy (K j) Y < ε := by
  have hsum : Tendsto (fun j => a3FrameEnergy (K j) X + a3FrameEnergy (K j) Y) atTop (𝓝 0) := by
    simpa only [add_zero] using (a3FrameEnergy_tendsto_zero K hmono hdense X).add
      (a3FrameEnergy_tendsto_zero K hmono hdense Y)
  obtain ⟨j, hj⟩ := eventually_atTop.1 (hsum.eventually_lt_const hε)
  exact ⟨max start j, le_max_left _ _, hj _ (le_max_right _ _)⟩

/-- The eventual tail discrepancy is uniformly small on the whole operator unit ball,
not just for a fixed operator chosen before the terminal stage. -/
theorem a3_projection_pair_uniform_tail (K : ℕ → Submodule ℂ E) [∀ j, CompleteSpace (K j)]
    (hmono : Monotone K) (hdense : ⊤ ≤ (⨆ j, K j).topologicalClosure)
    (w : Fin m × Fin n → ℂ) (hw : (∑ p, ‖w p‖ ^ 2) = 1)
    (X : Fin m → E) (Y : Fin n → E) (hX : Orthonormal ℂ X) (hY : Orthonormal ℂ Y)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ B : E →L[ℂ] E, ‖B‖ ≤ 1 →
      ‖a3WeightedPair w B X Y -
        a3WeightedPair w B (fun i => ↑((K j).orthogonalProjection (X i)))
          (fun i => ↑((K j).orthogonalProjection (Y i)))‖ < ε := by
  have hsum : Tendsto (fun j => a3FrameEnergy (K j) X + a3FrameEnergy (K j) Y) atTop (𝓝 0) := by
    simpa only [add_zero] using (a3FrameEnergy_tendsto_zero K hmono hdense X).add
      (a3FrameEnergy_tendsto_zero K hmono hdense Y)
  have hsmall := hsum.eventually_lt_const (pow_pos (div_pos hε (by norm_num : (0 : ℝ) < 2)) 2)
  filter_upwards [hsmall] with j hj
  intro B hB
  let ax := a3FrameEnergy (K j) X
  let ay := a3FrameEnergy (K j) Y
  have hx0 : 0 ≤ ax := a3FrameEnergy_nonneg _ _
  have hy0 : 0 ≤ ay := a3FrameEnergy_nonneg _ _
  have hxx : Real.sqrt ax < ε/2 := by
    change ax + ay < (ε / 2)^2 at hj
    nlinarith [Real.sq_sqrt hx0, Real.sqrt_nonneg ax]
  have hyy : Real.sqrt ay < ε/2 := by
    change ax + ay < (ε / 2)^2 at hj
    nlinarith [Real.sq_sqrt hy0, Real.sqrt_nonneg ay]
  have hb := a3_projected_pair_sub_le w B X Y hX hY hw (K j)
  calc
    _ ≤ ‖B‖ * (Real.sqrt ax + Real.sqrt ay) := hb
    _ ≤ 1 * (Real.sqrt ax + Real.sqrt ay) :=
      mul_le_mul_of_nonneg_right hB (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ < _ := by linarith

end Shifts

#print axioms Shifts.a3FrameEnergy_tendsto_zero
#print axioms Shifts.a3_two_frames_choose_stage
#print axioms Shifts.a3_projection_pair_uniform_tail
