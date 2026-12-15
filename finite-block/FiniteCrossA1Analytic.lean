import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uncompiled companion candidate for A1's analytic bridge. -/
namespace NousphereA1

theorem real_positive_unit_witness {W : Type*}
    [SeminormedAddCommGroup W] [NormedSpace ℂ W]
    (L : W →ₗ[ℂ] ℂ) (hn : ∃ w, L w ≠ 0) :
    ∃ w, ‖w‖ ≤ 1 ∧ 0 < (L w).re := by
  obtain ⟨u,hu⟩ := hn
  let v : W := (star (L u)) • u
  have hv : L v = (Complex.normSq (L u) : ℂ) := by
    change L ((star (L u)) • u) = _
    rw [map_smul]
    exact Complex.normSq_eq_conj_mul_self.symm
  let t : ℝ := ‖v‖ + 1
  have ht : 0 < t := by dsimp [t]; positivity
  refine ⟨((t⁻¹ : ℝ) : ℂ) • v, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr ht).le,
      ← div_eq_inv_mul]
    exact (div_le_one ht).mpr (by dsimp [t]; linarith)
  · rw [map_smul, hv]
    change 0 < (((t⁻¹ : ℝ) : ℂ) * (Complex.normSq (L u) : ℂ)).re
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_pos (inv_pos.mpr ht) (Complex.normSq_pos.mpr hu)

theorem isCompact_rank_hs_test {X Y E F : Type*}
    [NormedAddCommGroup X] [ProperSpace X]
    [NormedAddCommGroup Y]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T : X → (E →L[ℂ] F)) (hT : Continuous T)
    (corner : X → Y) (hcorner : Continuous corner)
    (r : ℕ) (upper lower : ℝ) :
    IsCompact {x : X | ¬ (r : Cardinal) ≤ (T x : E →ₗ[ℂ] F).rank ∧
      lower ≤ ‖corner x‖ ∧ ‖x‖ ≤ upper} := by
  let U : Set (E →L[ℂ] F) := {f | (r : Cardinal) ≤ (f : E →ₗ[ℂ] F).rank}
  have hU : IsOpen U := isOpen_setOf_nat_le_rank r
  have hfirst : IsClosed (T ⁻¹' Uᶜ) := hU.isClosed_compl.preimage hT
  have hsecond : IsClosed {x : X | lower ≤ ‖corner x‖} :=
    isClosed_le continuous_const hcorner.norm
  have hs : IsCompact
      ((T ⁻¹' Uᶜ) ∩ ({x : X | lower ≤ ‖corner x‖} ∩ Metric.closedBall 0 upper)) :=
    (isCompact_closedBall (0 : X) upper).of_isClosed_subset
      (hfirst.inter (hsecond.inter Metric.isClosed_closedBall)) (fun _ hx => hx.2.2)
  convert hs using 1
  ext x
  simp [U, Metric.mem_closedBall, dist_zero_right]

end NousphereA1
