import Shifts.A2InstalledCrossGlue
import Mathlib.Algebra.Algebra.NonUnitalSubalgebra

noncomputable section
set_option maxHeartbeats 2500000
namespace Shifts.A2SuccessorAlgebra
open A2InvariantFamily A2ActualDiagonal A2InstalledDiagonal
  A2MixedForkClosure A2InstalledCrossGlue
open scoped InnerProductSpace

section Core
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem mixed_zero :
    mixed (0 : E →L[ℂ] E) (0 : E →L[ℂ] F) (0 : F →L[ℂ] F) = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  apply (WithLp.equiv 2 (E × F)).injective
  exact Prod.ext (by simp) (by simp)

theorem mixed_add (A A' : E →L[ℂ] E) (X X' : E →L[ℂ] F) (B B' : F →L[ℂ] F) :
    mixed A X B + mixed A' X' B' = mixed (A+A') (X+X') (B+B') := by
  apply ContinuousLinearMap.ext
  intro x
  apply (WithLp.equiv 2 (E × F)).injective
  exact Prod.ext (by simp) (by simp [add_assoc, add_left_comm, add_comm])

theorem mixed_smul (c : ℂ) (A : E →L[ℂ] E) (X : E →L[ℂ] F) (B : F →L[ℂ] F) :
    c • mixed A X B = mixed (c • A) (c • X) (c • B) := by
  apply ContinuousLinearMap.ext
  intro x
  apply (WithLp.equiv 2 (E × F)).injective
  exact Prod.ext (by simp) (by simp [smul_add])

def triangular (L : NonUnitalSubalgebra ℂ (E →L[ℂ] E))
    (R : NonUnitalSubalgebra ℂ (F →L[ℂ] F)) (C : Submodule ℂ (E →L[ℂ] F))
    (hleft : ∀ a ∈ L, ∀ x ∈ C, x.comp a ∈ C)
    (hright : ∀ b ∈ R, ∀ x ∈ C, b.comp x ∈ C) :
    NonUnitalSubalgebra ℂ (L2Pair E F →L[ℂ] L2Pair E F) where
  carrier := {T | ∃ a ∈ L, ∃ b ∈ R, ∃ x ∈ C, mixed a x b = T}
  zero_mem' := ⟨0,L.zero_mem,0,R.zero_mem,0,C.zero_mem,mixed_zero⟩
  add_mem' := by
    rintro _ _ ⟨a,ha,b,hb,x,hx,rfl⟩ ⟨a',ha',b',hb',x',hx',rfl⟩
    exact ⟨a+a',L.add_mem ha ha',b+b',R.add_mem hb hb',x+x',C.add_mem hx hx',
      (mixed_add a a' x x' b b').symm⟩
  smul_mem' := by
    rintro c _ ⟨a,ha,b,hb,x,hx,rfl⟩
    exact ⟨c • a,L.smul_mem c ha,c • b,R.smul_mem c hb,c • x,C.smul_mem c hx,
      (mixed_smul c a x b).symm⟩
  mul_mem' := by
    rintro _ _ ⟨a,ha,b,hb,x,hx,rfl⟩ ⟨a',ha',b',hb',x',hx',rfl⟩
    exact ⟨a*a',L.mul_mem ha ha',b*b',R.mul_mem hb hb',x.comp a' + b.comp x',
      C.add_mem (hleft a' ha' x hx) (hright b hb x' hx'),
      (mixed_mul a a' x x' b b').symm⟩
end Core

section Installed
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {r : ℕ}

def crossSubmodule (D E : Submodule ℂ (Tuples r H)) (U : D →ₗ[ℂ] D)
    (V : E →ₗ[ℂ] E) (δ : ℂ) :
    Submodule ℂ (Side H D r →L[ℂ] Side H E r) where
  carrier := {X | CrossCondition D E U V δ X}
  zero_mem' := by
    intro z hz
    have hz0 : tupleMap (r := r) (0 : Side H D r →ₗ[ℂ] Side H E r) z = 0 := by
      apply (WithLp.equiv 2 _).injective
      funext i
      rfl
    change tupleMap (r := r) (0 : Side H D r →ₗ[ℂ] Side H E r) z ∈ _
    rw [hz0]
    exact Submodule.zero_mem _
  add_mem' := by
    intro X Y hX hY z hz
    have h : tupleMap (X+Y).toLinearMap z = tupleMap X.toLinearMap z + tupleMap Y.toLinearMap z := by
      apply (WithLp.equiv 2 _).injective
      funext i
      rfl
    rw [h]
    exact Submodule.add_mem _ (hX z hz) (hY z hz)
  smul_mem' := by
    intro c X hX z hz
    have h : tupleMap (c • X).toLinearMap z = c • tupleMap X.toLinearMap z := by
      apply (WithLp.equiv 2 _).injective
      funext i
      rfl
    rw [h]
    exact Submodule.smul_mem _ c (hX z hz)

def installedSuccessor (D E : Submodule ℂ (Tuples r H))
    (U : D →ₗ[ℂ] D) (V : E →ₗ[ℂ] E) (δ : ℂ)
    (L : NonUnitalSubalgebra ℂ (Side H D r →L[ℂ] Side H D r))
    (R : NonUnitalSubalgebra ℂ (Side H E r →L[ℂ] Side H E r))
    (hL : ∀ a ∈ L, ∀ z ∈ LinearMap.range (graphSide D U δ),
      tupleAction r a z ∈ LinearMap.range (graphSide D U δ))
    (hR : ∀ b ∈ R, ∀ z ∈ (LinearMap.range (graphSide E V δ))ᗮ,
      tupleAction r b z ∈ (LinearMap.range (graphSide E V δ))ᗮ) :
    NonUnitalSubalgebra ℂ (ForkSpace H (Tuples r D) (Tuples r E) →L[ℂ]
      ForkSpace H (Tuples r D) (Tuples r E)) :=
  triangular L R (crossSubmodule D E U V δ)
    (fun a ha x hx z hz => hXcompRight x a (hL a ha z hz) hx)
    (fun b hb x hx z hz => hXcompLeft b x (hR b hb _ (hx z hz)))
where
  hXcompRight (x : Side H D r →L[ℂ] Side H E r)
      (a : Side H D r →L[ℂ] Side H D r) {z : Tuples r (Side H D r)}
      (hz : tupleAction r a z ∈ LinearMap.range (graphSide D U δ))
      (hx : CrossCondition D E U V δ x) :
      tupleMap (x.comp a).toLinearMap z ∈ (LinearMap.range (graphSide E V δ))ᗮ :=
    hx _ hz
  hXcompLeft (b : Side H E r →L[ℂ] Side H E r)
      (x : Side H D r →L[ℂ] Side H E r) {z : Tuples r (Side H D r)}
      (hz : tupleAction r b (tupleMap x.toLinearMap z) ∈ (LinearMap.range (graphSide E V δ))ᗮ) :
      tupleMap (b.comp x).toLinearMap z ∈ (LinearMap.range (graphSide E V δ))ᗮ :=
    hz

#print axioms triangular
#print axioms crossSubmodule
#print axioms installedSuccessor
end Installed
end Shifts.A2SuccessorAlgebra
