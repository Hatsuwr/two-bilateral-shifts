import Shifts.PhaseBoundedL2Metric
import Shifts.ConcreteStepPhase
import Mathlib.MeasureTheory.Measure.OpenPos

noncomputable section
namespace Shifts.PhaseBoundedL2
open MeasureTheory Filter Polynomial
open scoped ENNReal

def evalBounded (P : ℂ[X]) : PhaseBoundedL2 :=
  ⟨phaseAnalyticEvalLp P,
    ((phaseAnalyticEvalContinuous P).continuous.memLp_top_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _) circleHaar).ae_eq (phaseAnalyticEvalLp_ae P).symm⟩

theorem evalBounded_ae (P : ℂ[X]) : (evalBounded P).1 =ᵐ[circleHaar] fun x => P.eval (circleCoord x) :=
  phaseAnalyticEvalLp_ae P

theorem evalBounded_add (P Q : ℂ[X]) : evalBounded (P+Q) = evalBounded P + evalBounded Q := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [evalBounded_ae (P+Q), evalBounded_ae P, evalBounded_ae Q,
    Lp.coeFn_add (evalBounded P).1 (evalBounded Q).1] with x hp hP hQ h
  change (evalBounded (P+Q)).1 x = ((evalBounded P).1+(evalBounded Q).1) x
  rw [hp, h, Pi.add_apply, hP, hQ, eval_add]

theorem evalBounded_smul (a : ℂ) (P : ℂ[X]) : evalBounded (a • P) = a • evalBounded P := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [evalBounded_ae (a • P), evalBounded_ae P,
    Lp.coeFn_smul a (evalBounded P).1] with x hp hP h
  change (evalBounded (a • P)).1 x = (a • (evalBounded P).1) x
  rw [hp, h, Pi.smul_apply, hP, eval_smul]

def evalLinear : ℂ[X] →ₗ[ℂ] PhaseBoundedL2 :=
  ⟨⟨evalBounded, evalBounded_add⟩, evalBounded_smul⟩

theorem evalBounded_one : evalBounded 1 = 1 := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [evalBounded_ae 1, one_ae] with x hp h
  rw [hp, h, eval_one]

theorem evalBounded_mul (P Q : ℂ[X]) : evalBounded (P*Q) = evalBounded P * evalBounded Q := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [evalBounded_ae (P*Q), evalBounded_ae P, evalBounded_ae Q,
    mul_ae (evalBounded P) (evalBounded Q)] with x hp hP hQ h
  rw [hp, h, hP, hQ, eval_mul]

theorem evalBounded_pow_norm (n : ℕ) : ‖evalBounded ((X : ℂ[X])^n)‖ = 1 := by
  change ‖(evalBounded ((X : ℂ[X])^n)).1‖ = 1
  have h := phaseL2_norm_sq_integral (evalBounded ((X : ℂ[X])^n)).1
  have hi : (∫ x, ‖(evalBounded ((X : ℂ[X])^n)).1 x‖^2 ∂circleHaar) = 1 := by
    calc
      _ = ∫ _x : UnitAddCircle, (1 : ℝ) ∂circleHaar := by
        apply integral_congr_ae
        exact (evalBounded_ae ((X : ℂ[X])^n)).mono fun x hx => by
          change ‖(evalBounded ((X : ℂ[X])^n)).1 x‖ ^ 2 = 1
          rw [hx]
          change ‖((X : ℂ[X])^n).eval (circleCoord x)‖ ^ 2 = 1
          rw [eval_pow, eval_X, norm_pow, circleCoord_norm, one_pow, one_pow]
      _ = 1 := by simp
  rw [hi] at h
  nlinarith [norm_nonneg (evalBounded ((X : ℂ[X])^n)).1]


theorem evalBounded_injective : Function.Injective evalBounded := by
  intro P Q h
  have hAE : (fun x => P.eval (circleCoord x)) =ᵐ[circleHaar] fun x => Q.eval (circleCoord x) := by
    have hP := (evalBounded_ae P).symm
    rw [h] at hP
    exact hP.trans (evalBounded_ae Q)
  have hpt : (fun x => P.eval (circleCoord x)) = fun x => Q.eval (circleCoord x) :=
    MeasureTheory.Measure.eq_of_ae_eq hAE (P.continuous.comp circleCoord.continuous)
      (Q.continuous.comp circleCoord.continuous)
  let f (n : ℕ) := circleCoord (rationalAngle (n+1))
  have hfinj : Function.Injective f := by
    intro i j hij
    have ha := congrArg addOrderOf (circleCoord_injective hij)
    rw [rationalAngle_order (Nat.succ_ne_zero i), rationalAngle_order (Nat.succ_ne_zero j)] at ha
    exact Nat.succ.inj ha
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective hfinj).mono
  rintro z ⟨i, rfl⟩
  exact congrFun hpt (rationalAngle (i+1))

end Shifts.PhaseBoundedL2
