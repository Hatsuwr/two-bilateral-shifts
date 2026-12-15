import Shifts.PhaseBoundedL2Eval
import Shifts.HardyRotation

noncomputable section
namespace Shifts.PhaseBoundedL2
open MeasureTheory Filter Polynomial
open scoped ENNReal

def rotate (a : UnitAddCircle) (f : PhaseBoundedL2) : PhaseBoundedL2 :=
  ⟨Lp.compMeasurePreserving (haarRotate a) (haarRotate_preserves a) f.1,
    (f.bounded.comp_measurePreserving (haarRotate_preserves a)).ae_eq
      (Lp.coeFn_compMeasurePreserving f.1 (haarRotate_preserves a)).symm⟩

theorem rotate_ae (a : UnitAddCircle) (f : PhaseBoundedL2) :
    (rotate a f).1 =ᵐ[circleHaar] fun x => f.1 (haarRotate a x) :=
  Lp.coeFn_compMeasurePreserving f.1 (haarRotate_preserves a)

theorem rotate_isometry (a : UnitAddCircle) : Isometry (rotate a) := by
  have h := Lp.isometry_compMeasurePreserving (E := ℂ) (p := 2) (haarRotate_preserves a)
  exact h.comp (phaseBoundedSubmodule.subtypeₗᵢ.isometry)

theorem rotate_zero (f : PhaseBoundedL2) : rotate 0 f = f := by
  apply Subtype.ext
  apply Lp.ext
  exact (rotate_ae 0 f).mono fun x h => by simpa [haarRotate] using h

theorem rotate_eval (a : UnitAddCircle) (P : ℂ[X]) :
    rotate a (evalBounded P) = evalBounded (P.comp (C (circleCoord a)*X)) := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [rotate_ae a (evalBounded P),
    (haarRotate_preserves a).quasiMeasurePreserving.tendsto_ae (evalBounded_ae P),
    evalBounded_ae (P.comp (C (circleCoord a)*X))] with x hr hp hq
  rw [hr, hq]
  change (evalBounded P).1 (haarRotate a x) = _
  rw [hp]
  change P.eval (circleCoord (haarRotate a x)) = (P.comp (C (circleCoord a)*X)).eval (circleCoord x)
  rw [circleCoord_add, eval_comp, eval_mul, eval_C, eval_X]

theorem circleCoord_nsmul (a : UnitAddCircle) (i : ℕ) :
    circleCoord (i • a) = circleCoord a ^ i := by
  induction i with
  | zero => simp [circleCoord]
  | succ i ih =>
    rw [succ_nsmul, ← show haarRotate (i • a) a = i • a + a from rfl, circleCoord_add, ih, pow_succ]

def circleModel (a : UnitAddCircle) : RotationModel PhaseBoundedL2 where
  ev := evalLinear
  ev_inj := evalBounded_injective
  ev_one := evalBounded_one
  ev_mul := evalBounded_mul
  ev_norm := evalBounded_pow_norm
  ω := circleCoord a
  ω_ne := norm_pos_iff.1 (by rw [circleCoord_norm]; norm_num)
  R i := rotate (i • a)
  cont_rot i := (rotate_isometry _).continuous
  rot_poly i P := by
    change rotate (i • a) (evalBounded P) = evalBounded (P.comp (C (circleCoord a ^ i)*X))
    rw [rotate_eval, circleCoord_nsmul]
  cont_mul := continuous_mul_const

end Shifts.PhaseBoundedL2
