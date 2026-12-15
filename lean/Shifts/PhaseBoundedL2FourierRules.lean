import Shifts.PhaseBoundedL2Conj
import Shifts.PhaseConcreteScalarBoundedApprox

noncomputable section
namespace Shifts.PhaseBoundedL2
open MeasureTheory Filter Polynomial
open scoped InnerProductSpace

local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

theorem evalBounded_X_pow (n : ℕ) :
    (evalBounded ((X : ℂ[X])^n)).1 = fourierLp 2 (n : ℤ) := by
  apply Lp.ext
  filter_upwards [evalBounded_ae ((X : ℂ[X])^n), coeFn_fourierLp (T := (1 : ℝ)) 2 (n : ℤ)]
    with x hx hF
  rw [hx, hF]
  change ((X : ℂ[X])^n).eval (circleCoord x) = fourier (n : ℤ) x
  rw [eval_pow, eval_X]
  simpa only [zpow_natCast] using (phaseFourier_zpow (n : ℤ) x).symm

theorem evalBounded_X_orth (i j : ℕ) (hij : i ≠ j) :
    ⟪evalBounded ((X : ℂ[X])^i), evalBounded ((X : ℂ[X])^j)⟫_ℂ = 0 := by
  change ⟪(evalBounded ((X : ℂ[X])^i)).1, (evalBounded ((X : ℂ[X])^j)).1⟫_ℂ = 0
  rw [evalBounded_X_pow, evalBounded_X_pow]
  exact (orthonormal_fourier (T := (1 : ℝ))).2 (by omega : (i : ℤ) ≠ (j : ℤ))

theorem evalBounded_phase_isometry (β : ℂ) (hβ : ‖β‖ = 1) (n : ℕ) :
    Isometry (fun x : PhaseBoundedL2 => x * (β • evalBounded ((X : ℂ[X])^n))) := by
  have h : ∀ᵐ x ∂circleHaar, ‖(β • evalBounded ((X : ℂ[X])^n) : PhaseBoundedL2).1 x‖ = 1 := by
    filter_upwards [Lp.coeFn_smul β (evalBounded ((X : ℂ[X])^n)).1, evalBounded_ae ((X : ℂ[X])^n)]
      with x hs hp
    change ‖(β • (evalBounded ((X : ℂ[X])^n)).1) x‖ = 1
    rw [hs, Pi.smul_apply, hp]
    change ‖β • (((X : ℂ[X])^n).eval (circleCoord x))‖ = 1
    rw [norm_smul, hβ, eval_pow, eval_X, norm_pow, circleCoord_norm, one_pow, one_mul]
  simpa only [mul_comm] using mul_isometry_of_ae_norm_one _ h

def circleFourierRules (a : UnitAddCircle) : FourierRules (circleModel a) where
  conj := conjugate
  conj_iso := conjugate_isometry
  mul_adjoint := mul_adjoint_bounded
  conj_inverse := conjugate_inverse
  rot_zero f := by
    change rotate (0 • a) f = f
    rw [zero_nsmul, rotate_zero]
  orth := evalBounded_X_orth
  phase_iso := evalBounded_phase_isometry

end Shifts.PhaseBoundedL2
