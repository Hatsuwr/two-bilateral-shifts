import Shifts.PhaseExteriorFactor

noncomputable section
namespace Shifts
open Polynomial

private theorem phaseExteriorLinear (a : ℂ) (ha : a ≠ 0) :
    X - C a = C (-a) * ((1 : ℂ[X]) - C a⁻¹ * X) := by
  rw [mul_sub, mul_one, ← mul_assoc, ← C_mul, neg_mul, mul_inv_cancel₀ ha, map_neg]
  simp only [map_neg, map_one]
  ring

private theorem phaseExteriorList_product (L : List ℂ) (hL : ∀ a ∈ L, a ≠ 0) :
    let p := (L.map fun a => (X : ℂ[X]) - C a).prod
    p = C (p.eval 0) * (L.map fun a => (1 : ℂ[X]) - C a⁻¹ * X).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha := hL a (List.mem_cons_self ..)
    have ht := ih (fun x hx => hL x (List.mem_cons_of_mem a hx))
    dsimp only at ht
    simp only [List.map_cons, List.prod_cons, eval_mul, eval_sub, eval_X, eval_C, zero_sub, C_mul]
    nth_rw 1 [phaseExteriorLinear a ha, ht]
    ring

/-- Exact List/product output used by the geometric-reciprocal approximants. -/
theorem phaseExteriorFactor_list (P : ℂ[X]) {N : ℕ}
    (hN : P.natDegree ≤ N+N) (hself : phaseReflectAdj (N+N) P = P)
    (hpos : ∀ z : ℂ, ‖z‖ = 1 → 0 < (P.eval z / z^N).re) :
    ∃ (c : ℝ) (roots : List ℂ), 0 < c ∧ (∀ a ∈ roots, 1 < ‖a‖) ∧
      ∀ z : ℂ, ‖z‖ = 1 →
        ‖(C (c : ℂ) * (roots.map fun a => (1 : ℂ[X]) - C a⁻¹ * X).prod).eval z‖^2 =
          (P.eval z / z^N).re := by
  obtain ⟨b, c, hc, h0, hout, hnorm⟩ := phaseExteriorFactor_normalized P hN hself hpos
  have hb : b ≠ 0 := by
    intro h
    exact hout 0 (by simp) (by simp [h])
  let L := b.roots.toList
  have hL (a : ℂ) (ha : a ∈ L) : 1 < ‖a‖ := by
    by_contra! h
    exact hout a h ((mem_roots hb).1 ((Multiset.mem_toList).1 ha))
  have hnz (a : ℂ) (ha : a ∈ L) : a ≠ 0 := by
    intro h
    subst a
    have hx := hL 0 ha
    norm_num at hx
  let p := (L.map fun a => (X : ℂ[X]) - C a).prod
  have hbp : b = C b.leadingCoeff * p := by
    have h := eq_prod_roots_of_splits_id (IsAlgClosed.splits b)
    rw [← Multiset.coe_toList b.roots] at h
    simpa only [Multiset.map_coe, Multiset.prod_coe, p, L] using h
  have hbc : (c : ℂ) = b.leadingCoeff * p.eval 0 := by
    have h := congrArg (eval (0 : ℂ)) hbp
    simpa only [h0, eval_mul, eval_C] using h
  have hprod : b = C (c : ℂ) * (L.map fun a => (1 : ℂ[X]) - C a⁻¹ * X).prod := by
    have hp : p = C (p.eval 0) * (L.map fun a => (1 : ℂ[X]) - C a⁻¹ * X).prod :=
      phaseExteriorList_product L hnz
    calc
      b = C b.leadingCoeff * p := hbp
      _ = (C b.leadingCoeff * C (p.eval 0)) *
          (L.map fun a => (1 : ℂ[X]) - C a⁻¹ * X).prod := by nth_rw 1 [hp]; rw [mul_assoc]
      _ = _ := by rw [hbc, C_mul]
  refine ⟨c, L, hc, hL, ?_⟩
  simpa only [← hprod] using hnorm

end Shifts
