import Shifts.PhaseLaurentSpectralFactor

noncomputable section
namespace Shifts
open Polynomial Set
open scoped Topology

local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

/-- Shift the real part of a uniform Fourier approximant upward to obtain a
one-sided approximation.  The reflection/clearing is handled separately. -/
theorem phaseRealLaurent_majorant (f : C(UnitAddCircle, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : PhaseLaurent, ∀ x,
      f x ≤ (phaseLaurentEval x p).re + ε/2 ∧
        (phaseLaurentEval x p).re + ε/2 ≤ f x + ε := by
  let F : C(UnitAddCircle, ℂ) := ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hc : F ∈ closure ((fourierSubalgebra (T := (1 : ℝ))) : Set C(UnitAddCircle, ℂ)) := by
    change F ∈ ((fourierSubalgebra (T := (1 : ℝ))).topologicalClosure :
      Set C(UnitAddCircle, ℂ))
    rw [fourierSubalgebra_closure_eq_top]
    trivial
  obtain ⟨g, hg, hd⟩ := Metric.mem_closure_iff.mp hc (ε/2) (by positivity)
  refine ⟨⟨g, hg⟩, fun x => ?_⟩
  have hn : ‖g - F‖ < ε/2 := by simpa [dist_eq_norm, norm_sub_rev] using hd
  have hnx : ‖g x - F x‖ < ε/2 := (ContinuousMap.norm_coe_le_norm (g-F) x).trans_lt hn
  have hx := (Complex.abs_re_le_norm (g x - F x)).trans hnx.le
  change f x ≤ (g x).re + ε / 2 ∧ (g x).re + ε / 2 ≤ f x + ε
  change |(g x - (f x : ℂ)).re| ≤ ε/2 at hx
  rw [Complex.sub_re, Complex.ofReal_re] at hx
  exact ⟨by linarith [(abs_le.mp hx).1], by linarith [(abs_le.mp hx).2]⟩


theorem phaseReflectAdj_add' (K : ℕ) (A B : ℂ[X]) :
    phaseReflectAdj K (A+B) = phaseReflectAdj K A + phaseReflectAdj K B := by
  ext i
  simp [phaseReflectAdj, coeff_reflect]

theorem phaseReflectAdj_real_mul (K : ℕ) (t : ℝ) (A : ℂ[X]) :
    phaseReflectAdj K (C (t : ℂ) * A) = C (t : ℂ) * phaseReflectAdj K A := by
  ext i
  simp [phaseReflectAdj, coeff_reflect, coeff_C_mul, Complex.star_def]

def phaseRealReflect (K : ℕ) (A : ℂ[X]) : ℂ[X] :=
  C ((1/2 : ℝ) : ℂ) * (A + phaseReflectAdj K A)

theorem phaseRealReflect_self (K : ℕ) (A : ℂ[X]) :
    phaseReflectAdj K (phaseRealReflect K A) = phaseRealReflect K A := by
  unfold phaseRealReflect
  rw [phaseReflectAdj_real_mul, phaseReflectAdj_add', phaseReflectAdj_involution, add_comm]

theorem phaseRealReflect_degree {K : ℕ} {A : ℂ[X]} (h : A.natDegree ≤ K) :
    (phaseRealReflect K A).natDegree ≤ K := by
  unfold phaseRealReflect
  refine (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans ?_)
  exact max_le h (phaseReflectAdj_natDegree_le A h)


theorem phaseRealReflect_eval_re {N : ℕ} {A : ℂ[X]} (h : A.natDegree ≤ N+N)
    (z : ℂ) (hz : ‖z‖ = 1) :
    ((phaseRealReflect (N+N) A).eval z / z^N).re = (A.eval z / z^N).re := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hq0 := pow_ne_zero N hz0
  have hqn : ‖z^N‖ = 1 := by simp [norm_pow, hz]
  have hstar : star (z^N) = (z^N)⁻¹ := by
    have he : (z^N) * star (z^N) = 1 := by simpa [Complex.star_def, hqn] using Complex.mul_conj' (z^N)
    exact (inv_eq_of_mul_eq_one_right he).symm
  have he : (phaseReflectAdj (N+N) A).eval z / z^N = star (A.eval z / z^N) := by
    rw [phaseReflectAdj_eval A h hz, pow_add, star_div₀, hstar, div_inv_eq_mul]
    calc
      _ = (z^N * star (A.eval z)) * z^N / z^N := by ring
      _ = _ := by rw [mul_div_cancel_right₀ _ hq0, mul_comm]
  unfold phaseRealReflect
  rw [eval_mul, eval_C, eval_add, mul_div_assoc, add_div, he, Complex.re_ofReal_mul,
    Complex.add_re, Complex.star_def, Complex.conj_re]
  norm_num
  ring


theorem phaseRealLaurent_cleared_majorant (f : C(UnitAddCircle, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (P : ℂ[X]), P.natDegree ≤ N+N ∧ phaseReflectAdj (N+N) P = P ∧
      ∀ x, f x ≤ (P.eval (circleCoord x) / circleCoord x^N).re ∧
        (P.eval (circleCoord x) / circleCoord x^N).re ≤ f x + ε := by
  obtain ⟨p, hp⟩ := phaseRealLaurent_majorant f hε
  obtain ⟨m, A, hA⟩ := phaseLaurent_shift_poly p
  let N := A.natDegree + m
  let Q : ℂ[X] := X ^ A.natDegree * A + C ((ε/2 : ℝ) : ℂ) * X^N
  have hQ : Q.natDegree ≤ N+N := by
    unfold Q
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine natDegree_mul_le.trans ?_
      rw [natDegree_X_pow]
      dsimp only [N]
      omega
    · refine (natDegree_C_mul_le _ _).trans ?_
      rw [natDegree_X_pow]
      omega
  refine ⟨N, phaseRealReflect (N+N) Q, phaseRealReflect_degree hQ, phaseRealReflect_self _ _, ?_⟩
  intro x
  rw [phaseRealReflect_eval_re hQ (circleCoord x) (circleCoord_norm x)]
  have hz0 : circleCoord x ≠ 0 := norm_pos_iff.1 (by rw [circleCoord_norm]; norm_num)
  have hh : Q.eval (circleCoord x) / circleCoord x^N =
      phaseLaurentEval x p + ((ε/2 : ℝ) : ℂ) := by
    unfold Q
    rw [eval_add, eval_mul, eval_mul, eval_pow, eval_pow, eval_X, eval_C, hA x, ← mul_assoc,
      ← pow_add]
    change (circleCoord x ^ N * phaseLaurentEval x p +
      ((ε/2 : ℝ) : ℂ) * circleCoord x ^ N) / circleCoord x ^ N = _
    rw [mul_comm (circleCoord x ^ N), ← add_mul, mul_div_cancel_right₀ _ (pow_ne_zero _ hz0)]
  rw [hh, Complex.add_re, Complex.ofReal_re]
  exact hp x

end Shifts
