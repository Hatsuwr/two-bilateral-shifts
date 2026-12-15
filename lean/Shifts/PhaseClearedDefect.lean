import Shifts.PhaseReciprocalRoots
import Shifts.PhaseRealRootParity

noncomputable section

namespace Shifts
open Polynomial

theorem phaseReflectAdj_natDegree_le (A : ℂ[X]) {N : ℕ} (hN : A.natDegree ≤ N) :
    (phaseReflectAdj N A).natDegree ≤ N := by
  unfold phaseReflectAdj
  apply natDegree_map_le.trans
  rw [phase_reflect_eq_reverse_mul A hN]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_X_pow]
  have hd := reverse_natDegree_le A
  omega

theorem phaseReflectAdj_eval (A : ℂ[X]) {N : ℕ} (hN : A.natDegree ≤ N)
    {z : ℂ} (hz : ‖z‖ = 1) :
    (phaseReflectAdj N A).eval z = z ^ N * star (A.eval z) := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hstar : star z = z⁻¹ := by
    have he : z * star z = 1 := by simpa [Complex.star_def, hz] using Complex.mul_conj' z
    exact (inv_eq_of_mul_eq_one_right he).symm
  letI : Invertible (z⁻¹) := invertibleOfNonzero (inv_ne_zero hz0)
  have heval := eval₂_reflect_mul_pow (starRingEnd ℂ) z⁻¹ N A hN
  rw [invOf_eq_inv, inv_inv, eval₂_eq_eval_map] at heval
  have h' : A.eval₂ (starRingEnd ℂ) z⁻¹ = star (A.eval z) := by
    rw [← hstar]
    exact eval₂_hom (starRingEnd ℂ) z
  rw [h'] at heval
  have hzN : z ^ N ≠ 0 := pow_ne_zero _ hz0
  apply (mul_right_cancel₀ (pow_ne_zero N (inv_ne_zero hz0)))
  change (phaseReflectAdj N A).eval z * (z⁻¹)^N = _
  unfold phaseReflectAdj
  rw [heval, mul_comm (z ^ N) _, mul_assoc, ← mul_pow, mul_inv_cancel₀ hz0, one_pow, mul_one]

/-- Clear the Laurent defect by a fixed degree bound. The bound need not be
minimal and the resulting polynomial can have a root at zero. -/
def phaseClearedDefect (A : ℂ[X]) (N : ℕ) : ℂ[X] :=
  X ^ N - A * phaseReflectAdj N A

theorem phaseClearedDefect_degree (A : ℂ[X]) {N : ℕ} (hN : A.natDegree ≤ N) :
    (phaseClearedDefect A N).natDegree ≤ N + N := by
  unfold phaseClearedDefect
  refine (natDegree_sub_le _ _).trans ?_
  apply max_le
  · rw [natDegree_X_pow]; omega
  · exact natDegree_mul_le.trans (Nat.add_le_add hN (phaseReflectAdj_natDegree_le A hN))

theorem phaseClearedDefect_selfAdjoint (A : ℂ[X]) {N : ℕ} (hN : A.natDegree ≤ N) :
    phaseReflectAdj (N+N) (phaseClearedDefect A N) = phaseClearedDefect A N := by
  have hm := phaseReflectAdj_mul A (phaseReflectAdj N A) hN (phaseReflectAdj_natDegree_le A hN)
  have hx : phaseReflectAdj (N+N) (X^N) = X^N := by
    simp [phaseReflectAdj, revAt_le (show N ≤ N+N by omega)]
  unfold phaseClearedDefect
  change (reflect (N+N) (X^N - A * phaseReflectAdj N A)).map (starRingEnd ℂ) = _
  rw [reflect_sub, Polynomial.map_sub]
  change phaseReflectAdj (N+N) (X^N) - phaseReflectAdj (N+N) (A * phaseReflectAdj N A) = _
  rw [hx, hm, phaseReflectAdj_involution, mul_comm (phaseReflectAdj N A)]

theorem phaseClearedDefect_eval (A : ℂ[X]) {N : ℕ} (hN : A.natDegree ≤ N)
    {z : ℂ} (hz : ‖z‖ = 1) :
    (phaseClearedDefect A N).eval z = z ^ N * (1 - (‖A.eval z‖ ^ 2 : ℝ)) := by
  unfold phaseClearedDefect
  rw [eval_sub, eval_pow, eval_X, eval_mul, phaseReflectAdj_eval A hN hz]
  have h := Complex.mul_conj' (A.eval z)
  rw [← Complex.ofReal_pow] at h
  change A.eval z * star (A.eval z) = _ at h
  rw [mul_left_comm, h, mul_sub, mul_one]

theorem phaseClearedDefect_nonzero_roots_pair (A : ℂ[X]) {N : ℕ} (hN : A.natDegree ≤ N)
    (hP : phaseClearedDefect A N ≠ 0) {a : ℂ} (ha : a ≠ 0) :
    (phaseClearedDefect A N).rootMultiplicity (star a⁻¹) =
      (phaseClearedDefect A N).rootMultiplicity a := by
  simpa only [phaseClearedDefect_selfAdjoint A hN] using
    phaseReflectAdj_rootMultiplicity _ hP (phaseClearedDefect_degree A hN) ha


theorem phaseClearedDefect_symbol (A : ℂ[X]) {N : ℕ} (hN : A.natDegree ≤ N)
    {z : ℂ} (hz : ‖z‖ = 1) :
    (phaseClearedDefect A N).eval z / z^N = (1 - ‖A.eval z‖^2 : ℝ) := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  rw [phaseClearedDefect_eval A hN hz, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hz0)]
  push_cast
  norm_num

theorem phaseClearedDefect_circle_multiplicity_even (A : ℂ[X]) {N : ℕ}
    (hN : A.natDegree ≤ N) (hA : ∀ z : ℂ, ‖z‖ = 1 → ‖A.eval z‖ ≤ 1)
    (hP : phaseClearedDefect A N ≠ 0) {a : ℂ} (ha : ‖a‖ = 1) :
    Even ((phaseClearedDefect A N).rootMultiplicity a) := by
  apply phase_circle_root_even (phaseClearedDefect A N) hP N a ha
  intro z hz
  rw [phaseClearedDefect_symbol A hN hz, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, by nlinarith [hA z hz, norm_nonneg (A.eval z)]⟩

end Shifts
