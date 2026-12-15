import Shifts.PhaseExteriorSplit

noncomputable section
namespace Shifts
open Polynomial Multiset

private theorem phase_roots_split_zero (M : Multiset ℂ) :
    M = replicate (M.count 0) 0 + M.filter (fun a => a ≠ 0) := by
  classical
  apply Multiset.ext'
  intro a
  by_cases ha : a = 0
  · subst a; simp [Multiset.count_filter]
  · simp [Multiset.count_filter, Multiset.count_replicate, ha, Ne.symm ha]

/-- Factor an arbitrary strictly positive self-reflected cleared symbol using
only its exterior roots. -/
theorem phaseExteriorFactor_complex (P : ℂ[X]) (hP : P ≠ 0) {N : ℕ}
    (hN : P.natDegree ≤ N+N) (hself : phaseReflectAdj (N+N) P = P)
    (hpos : ∀ z : ℂ, ‖z‖ = 1 → 0 < (P.eval z / z^N).re) :
    ∃ (Q : ℂ[X]) (c : ℂ) (m : ℕ), c ≠ 0 ∧ m + Q.natDegree = N ∧
      (∀ a ∈ Q.roots, 1 < ‖a‖) ∧ Q.Monic ∧
      P = C c * (X^m * Q * phaseReflectAdj Q.natDegree Q) := by
  classical
  obtain ⟨S, hS, hs⟩ := phase_exterior_half hP hN hself hpos
  have hS0 : (0 : ℂ) ∉ S := by
    intro h
    have hbad := hS 0 h
    norm_num at hbad
  let Q := phaseRootPoly S
  let m := P.rootMultiplicity 0
  let R := X^m * Q * phaseReflectAdj Q.natDegree Q
  have hd := phaseSelfReflect_degree_add_zero P hP hN hself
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
          phaseRootPoly_reflected_roots _ hS0, phaseRootPoly_roots,
          Multiset.nsmul_singleton, add_assoc]
      _ = P.roots := hsplit.symm
  have hlt : m + Q.natDegree = N := by
    have hqd : Q.natDegree = S.card := phaseRootPoly_degree S
    change P.natDegree + m = N + N at hd
    omega
  refine ⟨Q, P.leadingCoeff / R.leadingCoeff, m,
    div_ne_zero (leadingCoeff_ne_zero.mpr hP) (leadingCoeff_ne_zero.mpr hR), hlt, ?_, phaseRootPoly_monic S, ?_⟩
  · simpa only [Q, phaseRootPoly_roots] using hS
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



/-- Normalized exterior spectral factor for a positive Laurent symbol after
clearing by a power of the coordinate. -/
theorem phaseExteriorFactor_normalized (P : ℂ[X]) {N : ℕ}
    (hN : P.natDegree ≤ N+N) (hself : phaseReflectAdj (N+N) P = P)
    (hpos : ∀ z : ℂ, ‖z‖ = 1 → 0 < (P.eval z / z^N).re) :
    ∃ (b : ℂ[X]) (b0 : ℝ), 0 < b0 ∧ b.eval 0 = (b0 : ℂ) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → b.eval z ≠ 0) ∧
      ∀ z : ℂ, ‖z‖ = 1 → (‖b.eval z‖^2 : ℝ) = (P.eval z / z^N).re := by
  have hP : P ≠ 0 := by
    intro h
    have h' := hpos 1 (by simp)
    simp [h] at h'
  obtain ⟨Q, c, m, hc, hm, hroots, hmonic, hfac⟩ :=
    phaseExteriorFactor_complex P hP hN hself hpos
  have hQ (z : ℂ) (hz : ‖z‖ ≤ 1) : Q.eval z ≠ 0 := by
    intro h
    exact (not_lt_of_ge hz) (hroots z ((mem_roots hmonic.ne_zero).mpr h))
  have he (z : ℂ) (hz : ‖z‖ = 1) :
      (P.eval z / z^N).re = c.re * ‖Q.eval z‖^2 := by
    have hz0 : z ≠ 0 := by intro h; simp [h] at hz
    have hQeval := phaseReflectAdj_eval Q (N := Q.natDegree) le_rfl hz
    have hv := congrArg (Polynomial.eval z) hfac
    simp only [eval_mul, eval_C, eval_pow, eval_X] at hv
    rw [hQeval] at hv
    have hs : P.eval z / z^N = c * (‖Q.eval z‖^2 : ℝ) := by
      rw [hv]
      have hh : Q.eval z * star (Q.eval z) = (‖Q.eval z‖^2 : ℝ) := by
        rw [Complex.ofReal_pow]
        exact Complex.mul_conj' _
      calc
        _ = (c * (Q.eval z * star (Q.eval z))) * (z^m * z^Q.natDegree) / z^N := by ring
        _ = _ := by rw [hh, ← pow_add, hm, mul_div_cancel_right₀ _ (pow_ne_zero _ hz0)]
    simpa only [Complex.re_mul_ofReal] using congrArg Complex.re hs
  have hcr : 0 < c.re :=
    pos_of_mul_pos_left ((he 1 (by simp)) ▸ hpos 1 (by simp)) (sq_nonneg _)
  let s := Real.sqrt c.re
  let q := Q.eval 0
  have hs : 0 < s := Real.sqrt_pos.2 hcr
  have hq : q ≠ 0 := hQ 0 (by simp)
  have hqn : 0 < ‖q‖ := norm_pos_iff.2 hq
  let t : ℂ := (s : ℂ) * (star q / (‖q‖ : ℂ))
  have ht : ‖t‖ = s := by
    unfold t
    rw [norm_mul, norm_div, norm_star, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hs, Real.norm_eq_abs, abs_of_pos hqn,
      div_self hqn.ne', mul_one]
  have htn : t ≠ 0 := norm_pos_iff.1 (ht.symm ▸ hs)
  refine ⟨C t * Q, s * ‖q‖, mul_pos hs hqn, ?_, ?_, ?_⟩
  · rw [eval_mul, eval_C, Complex.ofReal_mul]
    change (s : ℂ) * (star q / (‖q‖ : ℂ)) * q = (s : ℂ) * (‖q‖ : ℂ)
    have hqC : (‖q‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hqn.ne'
    have hcq : star q * q = (‖q‖ : ℂ)^2 := Complex.conj_mul' q
    calc
      _ = (s : ℂ) * (star q * q) / (‖q‖ : ℂ) := by ring
      _ = _ := by rw [hcq, pow_two, ← mul_assoc, mul_div_cancel_right₀ _ hqC]
  · intro z hz
    rw [eval_mul, eval_C]
    exact mul_ne_zero htn (hQ z hz)
  · intro z hz
    rw [eval_mul, eval_C, norm_mul, ht, mul_pow, Real.sq_sqrt hcr.le, he z hz]

end Shifts
