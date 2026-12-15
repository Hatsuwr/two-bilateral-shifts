import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Complex.Basic

noncomputable section

namespace Shifts
open Polynomial

/-- A nonzero real polynomial nonnegative on the line has only even real
root multiplicities. This is one algebraic input for a Cayley-transform
approach to scalar Fejér–Riesz; it is not that factorization. -/
theorem phase_nonnegative_poly_real_root_even (P : ℝ[X]) (hP : P ≠ 0)
    (hpos : ∀ x : ℝ, 0 ≤ P.eval x) (a : ℝ) : Even (P.rootMultiplicity a) := by
  obtain ⟨Q, hPQ, hndiv⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP a
  have hn : Q.eval a ≠ 0 := fun h => hndiv (dvd_iff_isRoot.mpr h)
  have hh (x : ℝ) : 0 ≤ (x - a) ^ P.rootMultiplicity a * Q.eval x := by
    have hp := hpos x
    rw [hPQ, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hp
    exact hp
  by_contra hnE
  have ho : Odd (P.rootMultiplicity a) := Nat.not_even_iff_odd.mp hnE
  rcases lt_or_gt_of_ne hn with hneg | hposQ
  · have hop : IsOpen {x : ℝ | Q.eval x < 0} := isOpen_lt Q.continuous continuous_const
    obtain ⟨ε, hε, he⟩ := Metric.isOpen_iff.mp hop a hneg
    have hx : a + ε/2 ∈ Metric.ball a ε := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
      linarith
    have hqx : Q.eval (a + ε/2) < 0 := he hx
    exact (not_lt_of_ge (hh _)) (mul_neg_of_pos_of_neg (pow_pos (by linarith) _) hqx)
  · have hop : IsOpen {x : ℝ | 0 < Q.eval x} := isOpen_lt continuous_const Q.continuous
    obtain ⟨ε, hε, he⟩ := Metric.isOpen_iff.mp hop a hposQ
    have hx : a - ε/2 ∈ Metric.ball a ε := by
      rw [Metric.mem_ball, Real.dist_eq]
      have h : a - ε/2 - a = -(ε/2) := by ring
      rw [h, abs_neg, abs_of_pos (by positivity)]
      linarith
    have hqx : 0 < Q.eval (a - ε/2) := he hx
    exact (not_lt_of_ge (hh _)) (mul_neg_of_neg_of_pos (ho.pow_neg_iff.mpr (by linarith)) hqx)


/-- An odd power cannot be turned into a nonnegative real function on both
sides of zero by a continuous nonvanishing complex factor. -/
theorem phase_continuous_factor_even (m : ℕ) (G : ℝ → ℂ) (hG : Continuous G)
    (h0 : G 0 ≠ 0)
    (him : ∀ t : ℝ, (((t ^ m : ℝ) : ℂ) * G t).im = 0)
    (hre : ∀ t : ℝ, 0 ≤ (((t ^ m : ℝ) : ℂ) * G t).re) : Even m := by
  have hclosed : IsClosed {x : ℝ | (G x).im = 0} :=
    isClosed_eq (Complex.continuous_im.comp hG) continuous_const
  have hsubset : ({0} : Set ℝ)ᶜ ⊆ {x : ℝ | (G x).im = 0} := by
    intro t ht
    have ht' : t ≠ 0 := ht
    have h := him t
    rw [Complex.im_ofReal_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ ht')
  have him0 : (G 0).im = 0 := hclosed.closure_subset_iff.mpr hsubset
    (by rw [(dense_compl_singleton (0 : ℝ)).closure_eq]; trivial)
  have hreal : (G 0).re ≠ 0 := by
    intro h
    exact h0 (Complex.ext h him0)
  have hsign (t : ℝ) : 0 ≤ t ^ m * (G t).re := by
    simpa only [Complex.re_ofReal_mul] using hre t
  by_contra hne
  have hm : Odd m := Nat.not_even_iff_odd.mp hne
  have hcont := Complex.continuous_re.comp hG
  rcases lt_or_gt_of_ne hreal with hneg | hpos
  · have hop : IsOpen {x : ℝ | (G x).re < 0} := isOpen_lt hcont continuous_const
    obtain ⟨ε, hε, he⟩ := Metric.isOpen_iff.mp hop 0 hneg
    have hx : ε/2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      linarith
    exact (not_lt_of_ge (hsign _)) (mul_neg_of_pos_of_neg (pow_pos (by positivity) _) (he hx))
  · have hop : IsOpen {x : ℝ | 0 < (G x).re} := isOpen_lt continuous_const hcont
    obtain ⟨ε, hε, he⟩ := Metric.isOpen_iff.mp hop 0 hpos
    have hx : -(ε/2) ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by positivity)]
      linarith
    exact (not_lt_of_ge (hsign _)) (mul_neg_of_neg_of_pos (hm.pow_neg_iff.mpr (by linarith)) (he hx))


def phaseCayley (u : ℂ) (t : ℝ) : ℂ :=
  u * (1 + (t : ℂ) * Complex.I) / (1 - (t : ℂ) * Complex.I)

private theorem phaseCayley_den_ne (t : ℝ) : (1 - (t : ℂ) * Complex.I) ≠ 0 := by
  intro h
  have hh := congrArg Complex.re h
  simp [Complex.mul_re] at hh

theorem phaseCayley_unit {u : ℂ} (hu : ‖u‖ = 1) (t : ℝ) : ‖phaseCayley u t‖ = 1 := by
  have he : ‖(1 : ℂ) + (t : ℂ) * Complex.I‖ = ‖(1 : ℂ) - (t : ℂ) * Complex.I‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  rw [phaseCayley, norm_div, norm_mul, hu, one_mul, he, div_self]
  exact norm_ne_zero_iff.mpr (phaseCayley_den_ne t)

theorem phaseCayley_sub (u : ℂ) (t : ℝ) :
    phaseCayley u t - u = (t : ℂ) * (u * (2 * Complex.I) / (1 - (t : ℂ) * Complex.I)) := by
  unfold phaseCayley
  field_simp [phaseCayley_den_ne t]
  ring

/-- A complex polynomial giving a nonnegative Laurent symbol on the circle
has even multiplicity at each unit-circle root. This addresses the root
parity step directly, without performing a global Cayley transform. -/
theorem phase_circle_root_even (P : ℂ[X]) (hP : P ≠ 0) (N : ℕ) (u : ℂ)
    (hu : ‖u‖ = 1) (hs : ∀ z : ℂ, ‖z‖ = 1 →
      (P.eval z / z^N).im = 0 ∧ 0 ≤ (P.eval z / z^N).re) :
    Even (P.rootMultiplicity u) := by
  obtain ⟨Q, hPQ, hndiv⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP u
  have hn : Q.eval u ≠ 0 := fun h => hndiv (dvd_iff_isRoot.mpr h)
  have hne (t : ℝ) : phaseCayley u t ≠ 0 := by
    intro h
    have hh := phaseCayley_unit hu t
    simp [h] at hh
  let F := fun t : ℝ => u * (2 * Complex.I) / (1 - (t : ℂ) * Complex.I)
  let G := fun t : ℝ => F t ^ P.rootMultiplicity u * Q.eval (phaseCayley u t) /
    phaseCayley u t ^ N
  have hd : Continuous (fun t : ℝ => (1 : ℂ) - (t : ℂ) * Complex.I) := by fun_prop
  have hC : Continuous (phaseCayley u) := by
    exact (by unfold phaseCayley; exact
      (show Continuous (fun t : ℝ => u * (1 + (t : ℂ) * Complex.I)) by fun_prop).div hd phaseCayley_den_ne)
  have hF : Continuous F := continuous_const.div hd phaseCayley_den_ne
  have hG : Continuous G := ((hF.pow _).mul (Q.continuous.comp hC)).div
    (hC.pow _) (fun t => pow_ne_zero _ (hne t))
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  have hG0 : G 0 ≠ 0 := by
    dsimp only [G, F, phaseCayley]
    simp [hu0, Complex.I_ne_zero, hn]
  have he (t : ℝ) :
      ((t ^ P.rootMultiplicity u : ℝ) : ℂ) * G t =
        P.eval (phaseCayley u t) / phaseCayley u t ^ N := by
    have h := congrArg (Polynomial.eval (phaseCayley u t)) hPQ
    rw [eval_mul, eval_pow, eval_sub, eval_X, eval_C, phaseCayley_sub] at h
    rw [h, mul_pow, Complex.ofReal_pow]
    dsimp only [G, F]
    ring
  exact phase_continuous_factor_even _ G hG hG0
    (fun t => by rw [he]; exact (hs _ (phaseCayley_unit hu t)).1)
    (fun t => by rw [he]; exact (hs _ (phaseCayley_unit hu t)).2)

end Shifts
