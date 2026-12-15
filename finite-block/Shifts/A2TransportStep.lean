import Shifts.A2TransportAlgebra

noncomputable section
namespace Shifts.A2TransportStep
open Shifts.A2TransportAlgebra

variable {E E' F F' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup F'] [NormedSpace ℂ F']

def push (A : NonUnitalSubalgebra ℂ (E →L[ℂ] E)) (e : E ≃ₗᵢ[ℂ] F) :
    A →ₙₐ[ℂ] (F →L[ℂ] F) := (conj e).comp (NonUnitalSubalgebraClass.subtype A)

abbrev Image (A : NonUnitalSubalgebra ℂ (E →L[ℂ] E)) (e : E ≃ₗᵢ[ℂ] F) :=
  NonUnitalAlgHom.range (R := ℂ) (push A e)

variable (A : NonUnitalSubalgebra ℂ (E →L[ℂ] E)) (B : NonUnitalSubalgebra ℂ (E' →L[ℂ] E'))
variable (e : E ≃ₗᵢ[ℂ] F) (e' : E' ≃ₗᵢ[ℂ] F')

def pre (a : Image A e) : A :=
  Classical.choose ((NonUnitalAlgHom.mem_range (R := ℂ) (push A e)).mp a.property)

theorem push_pre (a : Image A e) : push A e (pre A e a) = a :=
  Classical.choose_spec ((NonUnitalAlgHom.mem_range (R := ℂ) (push A e)).mp a.property)

def step (φ : A → B) (a : Image A e) : Image B e' :=
  ⟨push B e' (φ (pre A e a)), NonUnitalAlgHom.mem_range_self (R := ℂ) (push B e') _⟩

theorem step_norm (φ : A → B)
    (hn : ∀ a, ‖(φ a : E' →L[ℂ] E')‖ ≤ ‖(a : E →L[ℂ] E)‖) (a : Image A e) :
    ‖(step A B e e' φ a : F' →L[ℂ] F')‖ ≤ ‖(a : F →L[ℂ] F)‖ := by
  rw [← push_pre A e a]
  change ‖conj e' (φ (pre A e a) : E' →L[ℂ] E')‖ ≤ ‖conj e (pre A e a : E →L[ℂ] E)‖
  rw [conj_norm,conj_norm]
  exact hn _

theorem step_apply (φ : A → B) (i : E →ₗᵢ[ℂ] E') (j : F →ₗᵢ[ℂ] F')
    (hc : ∀ x, j (e x) = e' (i x))
    (hi : ∀ a x, (φ a : E' →L[ℂ] E') (i x) = i ((a : E →L[ℂ] E) x))
    (a : Image A e) (y : F) :
    (step A B e e' φ a : F' →L[ℂ] F') (j y) = j ((a : F →L[ℂ] F) y) := by
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [hc, ← push_pre A e a]
  change conj e' (φ (pre A e a) : E' →L[ℂ] E') (e' (i x)) =
    j (conj e (pre A e a : E →L[ℂ] E) (e x))
  rw [conj_apply,conj_apply,hi,hc]

end Shifts.A2TransportStep

#print axioms Shifts.A2TransportStep.step_norm
#print axioms Shifts.A2TransportStep.step_apply
