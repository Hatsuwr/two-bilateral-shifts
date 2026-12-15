import Shifts.A2EventuallyRestricted
import Mathlib.Algebra.Algebra.NonUnitalSubalgebra

noncomputable section
namespace Shifts.A2ScalarAdjoin

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
local notation "Op" => E →L[ℂ] E

/-- Add scalars *after* constructing uniformly bounded nonunital lifts.
This does not presume that the unitalized stage maps are contractions. -/
def addScalars (S : NonUnitalSubalgebra ℂ Op) : Subalgebra ℂ Op where
  carrier := {B | ∃ c : ℂ, ∃ C ∈ S, B = algebraMap ℂ Op c + C}
  zero_mem' := ⟨0,0,S.zero_mem,by simp⟩
  one_mem' := ⟨1,0,S.zero_mem,by simp⟩
  algebraMap_mem' c := ⟨c,0,S.zero_mem,by simp⟩
  add_mem' := by
    rintro _ _ ⟨c,C,hC,rfl⟩ ⟨d,D,hD,rfl⟩
    refine ⟨c+d,C+D,S.add_mem hC hD,?_⟩
    rw [map_add]
    abel
  mul_mem' := by
    rintro _ _ ⟨c,C,hC,rfl⟩ ⟨d,D,hD,rfl⟩
    refine ⟨c*d,c • D + d • C + C*D,
      S.add_mem (S.add_mem (S.smul_mem c hD) (S.smul_mem d hC)) (S.mul_mem hC hD),?_⟩
    rw [map_mul, add_mul, mul_add, mul_add, Algebra.smul_def, Algebra.smul_def, ← Algebra.commutes d C]
    abel

theorem sub_mem_addScalars (S : NonUnitalSubalgebra ℂ Op) {B : Op} (hB : B ∈ S) :
    B ∈ addScalars S :=
  ⟨0,B,hB,by simp⟩

/-- A linear separating functional needs only annihilate the bounded
nonunital branch and the identity separately. -/
theorem linear_vanishes (S : NonUnitalSubalgebra ℂ Op) (f : Op →ₗ[ℂ] ℂ)
    (hS : ∀ B ∈ S, f B = 0) (h1 : f 1 = 0) :
    ∀ B ∈ addScalars S, f B = 0 := by
  rintro B ⟨c,C,hC,rfl⟩
  rw [map_add, hS _ hC, add_zero, Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]

end Shifts.A2ScalarAdjoin

#print axioms Shifts.A2ScalarAdjoin.addScalars
#print axioms Shifts.A2ScalarAdjoin.linear_vanishes
