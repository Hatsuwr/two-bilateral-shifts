import Shifts.PhaseFactorization
import Shifts.PhaseLaurentMatrix
import Shifts.ConcreteStepPhase
import Mathlib.Topology.ContinuousMap.Polynomial

noncomputable section

namespace Shifts
open Polynomial
open scoped ComplexConjugate

local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

theorem phaseCoord_surj_unit (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ x : UnitAddCircle, circleCoord x = z := by
  let w : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩
  refine ⟨((Complex.arg z / (2 * Real.pi) : ℝ) : UnitAddCircle), ?_⟩
  rw [fourier_one, AddCircle.toCircle_apply_mk]
  have he : 2 * Real.pi / 1 * (Complex.arg z / (2 * Real.pi)) = Complex.arg z := by
    rw [div_one, mul_div_cancel₀ _ Real.two_pi_pos.ne']
  rw [he]
  exact congrArg (fun w : Circle => (w : ℂ)) (Circle.exp_arg w)

theorem phaseFourier_zpow (n : ℤ) (x : UnitAddCircle) :
    fourier n x = circleCoord x ^ n := by
  rw [fourier_apply, fourier_one]
  have h := map_zpow unitCircleHom (Multiplicative.ofAdd x) n
  change AddCircle.toCircle (n • x) = AddCircle.toCircle x ^ n at h
  rw [h]
  let u := AddCircle.toCircle x
  change ((u ^ n : Circle) : ℂ) = (u : ℂ) ^ n
  cases n with
  | ofNat k =>
    simp only [Int.ofNat_eq_coe, zpow_natCast]
    exact map_pow Circle.coeHom u k
  | negSucc k =>
    simp only [zpow_negSucc, Circle.coe_inv]
    exact congrArg Inv.inv (map_pow Circle.coeHom u (k+1))

theorem phaseLaurent_shift_poly (p : PhaseLaurent) :
    ∃ (m : ℕ) (A : ℂ[X]), ∀ x : UnitAddCircle,
      A.eval (circleCoord x) = circleCoord x ^ m * phaseLaurentEval x p := by
  classical
  have hp : (p : C(UnitAddCircle, ℂ)) ∈ Submodule.span ℂ
      (Set.range (fourier (T := (1 : ℝ)))) := by
    rw [← fourierSubalgebra_coe]
    exact p.property
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hp
  let m := ∑ i ∈ c.support, i.natAbs
  let A := ∑ i ∈ c.support, C (c i) * X ^ (i + (m : ℤ)).toNat
  refine ⟨m, A, ?_⟩
  intro x
  have hm (i : ℤ) (hi : i ∈ c.support) : 0 ≤ i + (m : ℤ) := by
    have h := Finset.single_le_sum (f := Int.natAbs) (fun _ _ => Nat.zero_le _) hi
    change i.natAbs ≤ m at h
    omega
  have hpc := congrArg (fun f : C(UnitAddCircle, ℂ) => f x) hc
  change _ = phaseLaurentEval x p at hpc
  rw [← hpc]
  simp only [A, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X, Finsupp.sum,
    ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [phaseFourier_zpow i x]
  have hcast : ((i + (m : ℤ)).toNat : ℤ) = i + (m : ℤ) := Int.toNat_of_nonneg (hm i hi)
  rw [← zpow_natCast, hcast, zpow_add₀ (norm_ne_zero_iff.mp (by simp [circleCoord_norm])),
    zpow_natCast]
  ring

def phaseAnalyticPolynomial (B : ℂ[X]) : PhaseLaurent :=
  Polynomial.aeval (⟨circleCoord, Algebra.subset_adjoin ⟨1, rfl⟩⟩ : PhaseLaurent) B

theorem phaseAnalyticPolynomial_eval (B : ℂ[X]) (x : UnitAddCircle) :
    phaseLaurentEval x (phaseAnalyticPolynomial B) = B.eval (circleCoord x) := by
  let F : PhaseLaurent →ₐ[ℂ] ℂ :=
    (ContinuousMap.evalAlgHom ℂ ℂ x).comp (fourierSubalgebra (T := (1 : ℝ))).subtype
  let X' : PhaseLaurent := ⟨circleCoord, Algebra.subset_adjoin ⟨1, rfl⟩⟩
  change F (Polynomial.aeval X' B) = _
  have h := (Polynomial.aeval_algHom_apply F X' B).symm
  exact h

/-- Strictly contractive Laurent inputs admit an analytic scalar defect
factor, as required by the two-by-two matrix construction. -/
theorem phaseLaurent_spectralFactor (p : PhaseLaurent)
    (hp : ‖(p : C(UnitAddCircle, ℂ))‖ < 1) :
    ∃ q : PhaseLaurent, ∀ x : UnitAddCircle,
      phaseLaurentEval x p * conj (phaseLaurentEval x p) +
      phaseLaurentEval x q * conj (phaseLaurentEval x q) = 1 := by
  obtain ⟨m, A, hA⟩ := phaseLaurent_shift_poly p
  have ha (z : ℂ) (hz : ‖z‖ = 1) : ‖A.eval z‖ < 1 := by
    obtain ⟨x, rfl⟩ := phaseCoord_surj_unit z hz
    rw [hA, norm_mul, norm_pow, circleCoord_norm, one_pow, one_mul]
    exact (ContinuousMap.norm_coe_le_norm (p : C(UnitAddCircle, ℂ)) x).trans_lt hp
  obtain ⟨B, hB⟩ := phaseFejerRiesz_at_one A (fun z hz => (ha z hz).le) (ha 1 (by simp))
  refine ⟨phaseAnalyticPolynomial B, fun x => ?_⟩
  have hb := hB (circleCoord x) (circleCoord_norm x)
  rw [hA, norm_mul, norm_pow, circleCoord_norm, one_pow, one_mul] at hb
  rw [phaseAnalyticPolynomial_eval, Complex.mul_conj', Complex.mul_conj',
    ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, hb, add_sub_cancel, Complex.ofReal_one]

end Shifts
