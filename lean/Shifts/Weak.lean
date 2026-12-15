import Shifts.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Weak operator closure, defined via the product of all scalar matrix
coefficients. In particular the quantifier over operators in the closure
does not presume a bound on approximating nets. -/
noncomputable section
namespace Shifts
open scoped InnerProductSpace
open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def coeff (B : E →L[ℂ] E) : E × E → ℂ := fun z => ⟪B z.1, z.2⟫_ℂ

def wotClosure (A : Set (E →L[ℂ] E)) : Set (E →L[ℂ] E) :=
  coeff ⁻¹' closure (coeff '' A)

theorem wotClosure_eq (A : Set (E →L[ℂ] E)) :
    wotClosure A = @closure _ (TopologicalSpace.induced (coeff (E := E)) inferInstance) A := by
  ext B
  exact closure_induced.symm

theorem subset_wotClosure {A : Set (E →L[ℂ] E)} : A ⊆ wotClosure A :=
  fun _ hb => subset_closure (mem_image_of_mem coeff hb)

theorem wotClosure_idem (A : Set (E →L[ℂ] E)) : wotClosure (wotClosure A) = wotClosure A := by
  simp only [wotClosure_eq, closure_closure]

theorem wotClosure_weak {A : Set (E →L[ℂ] E)} {B : E →L[ℂ] E} (hb : B ∈ wotClosure A) :
    WeakAdherent A B := by
  intro k u v
  let f : (E × E → ℂ) → ℂ := fun a => ∑ i, a (u i, v i)
  have hf : Continuous f := continuous_finset_sum _ fun i _ => continuous_apply _
  have h : MapsTo f (coeff '' A)
      ((fun C : E →L[ℂ] E => ∑ i, ⟪C (u i), v i⟫_ℂ) '' A) := by
    rintro _ ⟨C, hC, rfl⟩
    exact ⟨C, hC, rfl⟩
  exact h.closure hf (show coeff B ∈ closure (coeff '' A) from hb)

private theorem pass {A : Set (E →L[ℂ] E)} {B : E →L[ℂ] E} (hb : B ∈ wotClosure A)
    (F : (E →L[ℂ] E) → (E →L[ℂ] E)) (f : (E × E → ℂ) → (E × E → ℂ))
    (hf : Continuous f) (he : ∀ C, f (coeff C) = coeff (F C))
    (h : ∀ C ∈ A, F C ∈ wotClosure A) : F B ∈ wotClosure A := by
  have hm : MapsTo f (coeff '' A) (closure (coeff '' A)) := by
    rintro _ ⟨C, hc, rfl⟩
    rw [he]
    exact h C hc
  have h' := hm.closure hf (show coeff B ∈ closure (coeff '' A) from hb)
  rw [he, closure_closure] at h'
  exact h'

variable [CompleteSpace E]

/-- The weak closure is again a unital algebra. Products use two separate
applications of continuity, not joint continuity of multiplication. -/
def wotAlgebra (A : Subalgebra ℂ (E →L[ℂ] E)) : Subalgebra ℂ (E →L[ℂ] E) where
  carrier := wotClosure (A : Set (E →L[ℂ] E))
  zero_mem' := subset_wotClosure A.zero_mem
  one_mem' := subset_wotClosure A.one_mem
  algebraMap_mem' c := subset_wotClosure (A.algebraMap_mem c)
  add_mem' := by
    intro B C hb hc
    refine pass hb (fun V => V + C) (fun v => v + coeff C)
      (continuous_id.add continuous_const) (fun V => ?_) ?_
    · ext z
      simp [coeff, inner_add_left]
    intro V hv
    refine pass hc (fun U => V + U) (fun u => coeff V + u)
      (continuous_const.add continuous_id) (fun U => ?_) ?_
    · ext z
      simp [coeff, inner_add_left]
    exact fun U hu => subset_wotClosure (A.add_mem hv hu)
  mul_mem' := by
    intro B C hb hc
    refine pass hb (fun V => V * C) (fun v z => v (C z.1, z.2))
      (continuous_pi fun _ => continuous_apply _) (fun _ => rfl) ?_
    intro V hv
    refine pass hc (fun U => V * U)
      (fun u z => u (z.1, ContinuousLinearMap.adjoint V z.2))
      (continuous_pi fun _ => continuous_apply _) (fun U => ?_) ?_
    · funext z
      exact ContinuousLinearMap.adjoint_inner_right V _ _
    exact fun U hu => subset_wotClosure (A.mul_mem hv hu)

/-- Pointwise norm convergence of operators implies matrix coefficient convergence. -/
def sotClosure (A : Set (E →L[ℂ] E)) : Set (E →L[ℂ] E) :=
  (fun B : E →L[ℂ] E => (B : E → E)) ⁻¹'
    closure ((fun B : E →L[ℂ] E => (B : E → E)) '' A)

omit [CompleteSpace E] in
theorem sotClosure_subset_wotClosure (A : Set (E →L[ℂ] E)) : sotClosure A ⊆ wotClosure A := by
  let f : (E → E) → (E × E → ℂ) := fun g z => ⟪g z.1, z.2⟫_ℂ
  have hf : Continuous f := continuous_pi fun z => (continuous_apply z.1).inner continuous_const
  have hm : MapsTo f ((fun B : E →L[ℂ] E => (B : E → E)) '' A) (coeff '' A) := by
    rintro _ ⟨C, hc, rfl⟩
    exact ⟨C, hc, rfl⟩
  intro B hb
  exact hm.closure hf (show (B : E → E) ∈ closure ((fun A : E →L[ℂ] E => (A : E → E)) '' A) from hb)

end Shifts
