import Shifts.PhaseCircleHaarMoments
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.InnerProductSpace.Subspace

noncomputable section
namespace Shifts
open MeasureTheory Filter
open scoped ENNReal InnerProductSpace

/-- The bounded part of scalar L², with its L² metric, not its L∞ metric. -/
def phaseBoundedSubmodule : Submodule ℂ PhaseL2 where
  carrier := {f | MemLp f ∞ circleHaar}
  zero_mem' := (memLp_top_const (0 : ℂ) : MemLp (0 : UnitAddCircle → ℂ) ∞ circleHaar).ae_eq
    (Lp.coeFn_zero ℂ 2 circleHaar).symm
  add_mem' := fun hf hg => (hf.add hg).ae_eq (Lp.coeFn_add _ _).symm
  smul_mem' := fun a _ hf => (hf.const_smul a).ae_eq (Lp.coeFn_smul a _).symm

abbrev PhaseBoundedL2 := ↥phaseBoundedSubmodule

namespace PhaseBoundedL2

def bounded (f : PhaseBoundedL2) : MemLp (f.1 : UnitAddCircle → ℂ) ∞ circleHaar := f.2

private theorem one_memLp : MemLp (fun _ : UnitAddCircle => (1 : ℂ)) 2 circleHaar :=
  memLp_const _

private def mkOne : PhaseBoundedL2 :=
  ⟨one_memLp.toLp _, (memLp_top_const (1 : ℂ)).ae_eq one_memLp.coeFn_toLp.symm⟩

private theorem mul_memLp (f g : PhaseBoundedL2) :
    MemLp (fun x => f.1 x * g.1 x) 2 circleHaar :=
  (Lp.memLp g.1).mul' f.bounded

private def mkMul (f g : PhaseBoundedL2) : PhaseBoundedL2 :=
  ⟨(mul_memLp f g).toLp _, (g.bounded.mul' f.bounded).ae_eq (mul_memLp f g).coeFn_toLp.symm⟩

private theorem mkOne_ae : (mkOne.1 : UnitAddCircle → ℂ) =ᵐ[circleHaar] fun _ => 1 :=
  one_memLp.coeFn_toLp

private theorem mkMul_ae (f g : PhaseBoundedL2) :
    (mkMul f g).1 =ᵐ[circleHaar] fun x => f.1 x * g.1 x :=
  (mul_memLp f g).coeFn_toLp

instance : CommMonoid PhaseBoundedL2 where
  one := mkOne
  mul := mkMul
  one_mul f := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [mkMul_ae mkOne f, mkOne_ae] with x hx ho
    change (mkMul mkOne f).1 x = f.1 x
    rw [hx, ho, one_mul]
  mul_one f := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [mkMul_ae f mkOne, mkOne_ae] with x hx ho
    change (mkMul f mkOne).1 x = f.1 x
    rw [hx, ho, mul_one]
  mul_assoc f g h := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [mkMul_ae (mkMul f g) h, mkMul_ae f (mkMul g h), mkMul_ae f g, mkMul_ae g h]
      with x hl hr hfg hgh
    change (mkMul (mkMul f g) h).1 x = (mkMul f (mkMul g h)).1 x
    rw [hl, hr, hfg, hgh, mul_assoc]
  mul_comm f g := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [mkMul_ae f g, mkMul_ae g f] with x h1 h2
    change (mkMul f g).1 x = (mkMul g f).1 x
    rw [h1, h2, mul_comm]

theorem one_ae : ((1 : PhaseBoundedL2).1 : UnitAddCircle → ℂ) =ᵐ[circleHaar] fun _ => 1 := mkOne_ae

theorem mul_ae (f g : PhaseBoundedL2) : (f*g).1 =ᵐ[circleHaar] fun x => f.1 x * g.1 x := mkMul_ae f g

end PhaseBoundedL2
end Shifts
