import Shifts.PhaseHalfRoots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.BigOperators

noncomputable section

namespace Shifts

open Polynomial Multiset

def phaseRootPoly (M : Multiset ℂ) : ℂ[X] := (M.map fun u => X - C u).prod

@[simp] theorem phaseRootPoly_roots (M : Multiset ℂ) : (phaseRootPoly M).roots = M :=
  roots_multiset_prod_X_sub_C M

@[simp] theorem phaseRootPoly_degree (M : Multiset ℂ) :
    (phaseRootPoly M).natDegree = M.card := natDegree_multiset_prod_X_sub_C_eq_card M

theorem phaseRootPoly_monic (M : Multiset ℂ) : (phaseRootPoly M).Monic :=
  monic_multiset_prod_of_monic _ _ fun a _ => monic_X_sub_C a

theorem phaseHalfRoots_zero_notMem (M : Multiset ℂ) : 0 ∉ phaseHalfRoots M := by
  classical
  rw [← Multiset.count_eq_zero, phaseHalfRoots_count]
  simp [phaseHalfCount]

theorem phaseRootPoly_reflected_roots (S : Multiset ℂ) (hS : 0 ∉ S) :
    (phaseReflectAdj (phaseRootPoly S).natDegree (phaseRootPoly S)).roots =
      S.map phaseReciprocal := by
  classical
  let Q := phaseRootPoly S
  let K := Q.natDegree
  apply Multiset.ext'
  intro a
  rw [count_roots]
  have hmap : (S.map phaseReciprocal).count a = S.count (phaseReciprocal a) := by
    simpa only [phaseReciprocal_invol] using
      (Multiset.count_map_eq_count' phaseReciprocal S phaseReciprocal_injective (phaseReciprocal a))
  rw [hmap]
  by_cases ha : a = 0
  · subst a
    rw [phaseReciprocal_zero, Multiset.count_eq_zero_of_not_mem hS]
    apply rootMultiplicity_eq_zero
    intro h
    change (phaseReflectAdj K Q).eval 0 = 0 at h
    rw [← coeff_zero_eq_eval_zero] at h
    have hh : (phaseReflectAdj K Q).coeff 0 = 1 := by
      rw [phaseReflectAdj, coeff_map, coeff_reflect, revAt_zero]
      change star Q.leadingCoeff = 1
      rw [(phaseRootPoly_monic S).leadingCoeff, star_one]
    rw [hh] at h
    exact one_ne_zero h
  · have hh := phaseReflectAdj_rootMultiplicity Q (phaseRootPoly_monic S).ne_zero
        (K := K) le_rfl (a := phaseReciprocal a)
        (fun h => ha (phaseReciprocal_injective (h.trans phaseReciprocal_zero.symm)))
    change (phaseReflectAdj K Q).rootMultiplicity (phaseReciprocal (phaseReciprocal a)) =
      Q.rootMultiplicity (phaseReciprocal a) at hh
    simpa only [phaseReciprocal_invol, ← count_roots, phaseRootPoly_roots, Q] using hh

theorem phaseSelfReflect_degree_add_zero (P : ℂ[X]) (hP : P ≠ 0)
    {K : ℕ} (hK : P.natDegree ≤ K) (hself : phaseReflectAdj K P = P) :
    P.natDegree + P.rootMultiplicity 0 = K := by
  have h1 := congrArg natDegree hself
  rw [phaseReflectAdj, natDegree_map_eq_of_injective star_injective,
    phase_reflect_eq_reverse_mul P hK, natDegree_mul (by simpa using hP) (pow_ne_zero _ X_ne_zero),
    natDegree_X_pow] at h1
  have h2 := natDegree_eq_reverse_natDegree_add_natTrailingDegree P
  rw [rootMultiplicity_eq_natTrailingDegree']
  omega

private theorem phase_roots_split_zero (M : Multiset ℂ) :
    M = replicate (M.count 0) 0 + M.filter (fun a => a ≠ 0) := by
  classical
  apply Multiset.ext'
  intro a
  by_cases ha : a = 0
  · subst a; simp [Multiset.count_filter]
  · simp [Multiset.count_filter, Multiset.count_replicate, ha, Ne.symm ha]

/-- The cleared defect has a complex scalar factor times the chosen half
and its adjoint, with the necessary central monomial accounted for. -/
theorem phaseClearedDefect_factor_complex (A : ℂ[X]) {N : ℕ} (hN : A.natDegree ≤ N)
    (hA : ∀ z : ℂ, ‖z‖ = 1 → ‖A.eval z‖ ≤ 1) (hP : phaseClearedDefect A N ≠ 0) :
    ∃ (Q : ℂ[X]) (c : ℂ) (m : ℕ), c ≠ 0 ∧ m + Q.natDegree = N ∧
      phaseClearedDefect A N =
        C c * (X^m * Q * phaseReflectAdj Q.natDegree Q) := by
  classical
  let P := phaseClearedDefect A N
  let S := phaseHalfRoots P.roots
  let Q := phaseRootPoly S
  let m := P.rootMultiplicity 0
  let R := X^m * Q * phaseReflectAdj Q.natDegree Q
  have hd := phaseSelfReflect_degree_add_zero P hP (phaseClearedDefect_degree A hN)
    (phaseClearedDefect_selfAdjoint A hN)
  have hs := phaseClearedDefect_split_roots A hN hA hP
  change P.roots.filter (fun a => a ≠ 0) = S + S.map phaseReciprocal at hs
  have hsplit : P.roots = replicate m 0 + (S + S.map phaseReciprocal) := by
    have he := phase_roots_split_zero P.roots
    rw [count_roots, hs] at he
    exact he
  have hc := congrArg Multiset.card hsplit
  simp only [card_add, card_map, card_replicate] at hc
  have hdeg : P.natDegree = m + (S.card + S.card) :=
    (show P.natDegree = P.roots.card by
      simpa only [Polynomial.map_id] using (natDegree_eq_card_roots (IsAlgClosed.splits P))).trans hc
  have hQ : Q ≠ 0 := (phaseRootPoly_monic S).ne_zero
  have hQa : phaseReflectAdj Q.natDegree Q ≠ 0 := by
    intro h
    have hh := congrArg (phaseReflectAdj Q.natDegree) h
    rw [phaseReflectAdj_involution] at hh
    exact hQ (by simpa [phaseReflectAdj] using hh)
  have hXm : (X^m : ℂ[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
  have hR : R ≠ 0 := mul_ne_zero (mul_ne_zero hXm hQ) hQa
  have hr : R.roots = P.roots := by
    calc
      R.roots = replicate m 0 + (S + S.map phaseReciprocal) := by
        unfold R Q
        rw [roots_mul hR, roots_mul (mul_ne_zero hXm hQ), roots_X_pow,
          phaseRootPoly_reflected_roots _ (phaseHalfRoots_zero_notMem _), phaseRootPoly_roots,
          Multiset.nsmul_singleton, add_assoc]
      _ = P.roots := hsplit.symm
  have hlt : m + Q.natDegree = N := by
    have hqd : Q.natDegree = S.card := phaseRootPoly_degree S
    change P.natDegree + m = N + N at hd
    omega
  refine ⟨Q, P.leadingCoeff / R.leadingCoeff, m,
    div_ne_zero (leadingCoeff_ne_zero.mpr hP) (leadingCoeff_ne_zero.mpr hR), hlt, ?_⟩
  change P = _
  calc
    P = C P.leadingCoeff * ((P.roots.map fun a => X - C a).prod) :=
      eq_prod_roots_of_splits_id (IsAlgClosed.splits P)
    _ = C (P.leadingCoeff / R.leadingCoeff) *
        (C R.leadingCoeff * ((R.roots.map fun a => X - C a).prod)) := by
      rw [hr, ← mul_assoc, ← C_mul, div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hR)]
    _ = C (P.leadingCoeff / R.leadingCoeff) * R :=
      congrArg (fun f : ℂ[X] => C (P.leadingCoeff / R.leadingCoeff) * f)
        (eq_prod_roots_of_splits_id (IsAlgClosed.splits R)).symm


/-- Scalar spectral factor for the situation used by the approximants.
The first strict value can be obtained by shrinking the Laurent approximant.
No strictly positive minimum over the entire circle is needed. -/
theorem phaseFejerRiesz_at_one (A : ℂ[X]) (hA : ∀ z : ℂ, ‖z‖ = 1 → ‖A.eval z‖ ≤ 1)
    (h1 : ‖A.eval 1‖ < 1) :
    ∃ B : ℂ[X], ∀ z : ℂ, ‖z‖ = 1 → ‖B.eval z‖^2 = 1 - ‖A.eval z‖^2 := by
  let N := A.natDegree
  have hP : phaseClearedDefect A N ≠ 0 := by
    intro hh
    have hp := phaseClearedDefect_symbol A (N := N) le_rfl (z := 1) (by simp)
    rw [hh, eval_zero, zero_div] at hp
    have hr := congrArg Complex.re hp
    simp only [Complex.zero_re, Complex.ofReal_re] at hr
    nlinarith [norm_nonneg (A.eval 1)]
  obtain ⟨Q, c, m, hc, hm, hPfactor⟩ := phaseClearedDefect_factor_complex A
    (N := N) le_rfl hA hP
  have he (z : ℂ) (hz : ‖z‖ = 1) :
      1 - ‖A.eval z‖^2 = c.re * ‖Q.eval z‖^2 := by
    have hz0 : z ≠ 0 := by intro h; simp [h] at hz
    have hQeval := phaseReflectAdj_eval Q (N := Q.natDegree) le_rfl hz
    have hv := congrArg (Polynomial.eval z) hPfactor
    simp only [eval_mul, eval_C, eval_pow, eval_X] at hv
    rw [hQeval] at hv
    have hs : (phaseClearedDefect A N).eval z / z^N =
        c * (‖Q.eval z‖^2 : ℝ) := by
      rw [hv]
      have hh : Q.eval z * star (Q.eval z) = (‖Q.eval z‖^2 : ℝ) := by
        rw [Complex.ofReal_pow]
        exact Complex.mul_conj' _
      calc
        _ = (c * (Q.eval z * star (Q.eval z))) * (z^m * z^Q.natDegree) / z^N := by ring
        _ = _ := by rw [hh, ← pow_add, hm, mul_div_cancel_right₀ _ (pow_ne_zero _ hz0)]
    rw [phaseClearedDefect_symbol A (N := N) le_rfl hz] at hs
    have hr := congrArg Complex.re hs
    simpa only [Complex.ofReal_re, Complex.re_mul_ofReal] using hr
  have hcr : 0 < c.re := by
    have hh := he 1 (by simp)
    have h1p : 0 < 1 - ‖A.eval 1‖^2 := by nlinarith [norm_nonneg (A.eval 1)]
    have hp : 0 < c.re * ‖Q.eval 1‖^2 := hh ▸ h1p
    exact pos_of_mul_pos_left hp (sq_nonneg _)
  refine ⟨C ((Real.sqrt c.re : ℝ) : ℂ) * Q, ?_⟩
  intro z hz
  rw [eval_mul, eval_C, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hcr.le, ← he z hz]

end Shifts
