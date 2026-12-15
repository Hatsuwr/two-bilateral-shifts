import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic

noncomputable section

namespace Shifts
open Polynomial

theorem phase_reverse_linear {a : ℂ} (ha : a ≠ 0) :
    (X - C a).reverse = C (-a) * (X - C a⁻¹) := by
  ext n
  rcases n with _ | _ | n
  · rw [coeff_zero_reverse, (monic_X_sub_C a).leadingCoeff]
    simp [coeff_mul, ha]
  · rw [coeff_reverse, natDegree_X_sub_C, revAt_le (by omega)]
    simp
  · have h : (X - C a).reverse.natDegree < n+2 :=
      (reverse_natDegree_le _).trans_lt (by rw [natDegree_X_sub_C]; omega)
    have hh : (C (-a) * (X - C a⁻¹)).natDegree < n+2 := by
      refine natDegree_mul_le.trans_lt ?_
      rw [natDegree_C, natDegree_X_sub_C]
      omega
    rw [coeff_eq_zero_of_natDegree_lt h, coeff_eq_zero_of_natDegree_lt hh]


theorem phase_reverse_pow (P : ℂ[X]) (m : ℕ) : (P^m).reverse = P.reverse^m := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero]
    ext n
    by_cases h : n = 0
    · subst n; simp
    · have hh : (1 : ℂ[X]).reverse.natDegree < n :=
        (reverse_natDegree_le _).trans_lt (by simpa using Nat.pos_of_ne_zero h)
      rw [coeff_eq_zero_of_natDegree_lt hh]
      rw [coeff_one, if_neg h]
  | succ m ih => rw [pow_succ, reverse_mul_of_domain, ih, pow_succ]

theorem phase_reverse_rootMultiplicity (P : ℂ[X]) (hP : P ≠ 0) {a : ℂ} (ha : a ≠ 0) :
    P.reverse.rootMultiplicity a⁻¹ = P.rootMultiplicity a := by
  obtain ⟨Q, he, hQ⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP a
  have hq0 : Q.eval a ≠ 0 := fun h => hQ (dvd_iff_isRoot.mpr h)
  letI : Invertible a := invertibleOfNonzero ha
  have hv : Q.reverse.eval a⁻¹ ≠ 0 := by
    intro h
    have hi := eval₂_reverse_eq_zero_iff (RingHom.id ℂ) a Q
    change Q.reverse.eval (⅟ a) = 0 ↔ Q.eval a = 0 at hi
    rw [invOf_eq_inv] at hi
    exact hq0 (hi.mp h)
  have hm : P.reverse =
      (C (-a) ^ P.rootMultiplicity a * Q.reverse) * (X - C a⁻¹) ^ P.rootMultiplicity a := by
    calc
      _ = ((X - C a) ^ P.rootMultiplicity a * Q).reverse := congrArg reverse he
      _ = _ := by
        rw [reverse_mul_of_domain, phase_reverse_pow, phase_reverse_linear ha, mul_pow]
        ac_rfl
  have hres : (C (-a) ^ P.rootMultiplicity a * Q.reverse).eval a⁻¹ ≠ 0 := by
    simpa only [eval_mul, eval_pow, eval_C] using mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr ha)) hv
  rw [hm, rootMultiplicity_mul_X_sub_C_pow (fun h => hres (by rw [h, eval_zero])),
    rootMultiplicity_eq_zero hres, zero_add]


def phaseAdjoint (P : ℂ[X]) : ℂ[X] := P.reverse.map (starRingEnd ℂ)

theorem phaseAdjoint_rootMultiplicity (P : ℂ[X]) (hP : P ≠ 0) {a : ℂ} (ha : a ≠ 0) :
    (phaseAdjoint P).rootMultiplicity (star (a⁻¹)) = P.rootMultiplicity a := by
  have hconj : Function.Injective (starRingEnd ℂ) := star_injective
  exact (eq_rootMultiplicity_map (p := P.reverse) hconj a⁻¹).symm.trans
    (phase_reverse_rootMultiplicity P hP ha)

theorem phaseSelfAdjoint_rootMultiplicity (P : ℂ[X]) (hP : P ≠ 0)
    (hself : phaseAdjoint P = P) {a : ℂ} (ha : a ≠ 0) :
    P.rootMultiplicity (star (a⁻¹)) = P.rootMultiplicity a := by
  simpa only [hself] using phaseAdjoint_rootMultiplicity P hP ha


theorem phase_reflect_eq_reverse_mul (P : ℂ[X]) {K : ℕ} (hK : P.natDegree ≤ K) :
    P.reflect K = P.reverse * X ^ (K - P.natDegree) := by
  have h := reflect_mul P (1 : ℂ[X]) (F := P.natDegree) (G := K - P.natDegree)
    le_rfl (by simp)
  rw [Nat.add_sub_of_le hK, mul_one, reflect_one] at h
  exact h

theorem phase_reflect_rootMultiplicity (P : ℂ[X]) (hP : P ≠ 0) {K : ℕ}
    (hK : P.natDegree ≤ K) {a : ℂ} (ha : a ≠ 0) :
    (P.reflect K).rootMultiplicity a⁻¹ = P.rootMultiplicity a := by
  rw [phase_reflect_eq_reverse_mul P hK,
    rootMultiplicity_mul (mul_ne_zero (by simpa using hP) (pow_ne_zero _ X_ne_zero)),
    phase_reverse_rootMultiplicity P hP ha,
    rootMultiplicity_eq_zero (show ¬ IsRoot (X ^ (K - P.natDegree) : ℂ[X]) a⁻¹ from
      fun h => (pow_ne_zero (K - P.natDegree) (inv_ne_zero ha)) (by simpa [IsRoot] using h)),
    add_zero]

def phaseReflectAdj (K : ℕ) (P : ℂ[X]) : ℂ[X] := (P.reflect K).map (starRingEnd ℂ)

theorem phaseReflectAdj_involution (K : ℕ) (P : ℂ[X]) :
    phaseReflectAdj K (phaseReflectAdj K P) = P := by
  ext n
  simp [phaseReflectAdj, revAt_invol]

theorem phaseReflectAdj_mul (P Q : ℂ[X]) {K L : ℕ}
    (hP : P.natDegree ≤ K) (hQ : Q.natDegree ≤ L) :
    phaseReflectAdj (K + L) (P*Q) = phaseReflectAdj K P * phaseReflectAdj L Q := by
  simp only [phaseReflectAdj, reflect_mul P Q hP hQ, Polynomial.map_mul]

theorem phaseReflectAdj_rootMultiplicity (P : ℂ[X]) (hP : P ≠ 0) {K : ℕ}
    (hK : P.natDegree ≤ K) {a : ℂ} (ha : a ≠ 0) :
    (phaseReflectAdj K P).rootMultiplicity (star (a⁻¹)) = P.rootMultiplicity a :=
  (eq_rootMultiplicity_map (p := P.reflect K) (f := starRingEnd ℂ) star_injective a⁻¹).symm.trans
    (phase_reflect_rootMultiplicity P hP hK ha)

end Shifts
