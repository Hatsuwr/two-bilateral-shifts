import Shifts.Reduction

noncomputable section
namespace Shifts.B4CoefficientCandidate
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {n s : ℕ}

def scalarTuple (e : E) : (Fin n → ℂ) →ₗ[ℂ] (Fin n → E) where
  toFun a i := a i • e
  map_add' a b := by
    funext i
    exact add_smul (a i) (b i) e
  map_smul' c a := by
    funext i
    exact mul_smul c (a i) e

def coeffFibre (D : Submodule ℂ (Fin n → E)) (e : E) :
    Submodule ℂ (Fin n → ℂ) :=
  D.comap (scalarTuple e)

theorem inner_mem (D : Submodule ℂ (Fin n → E)) (e : E)
    (hD : ∀ C : E →L[ℂ] E, Preserves D C)
    {x : Fin n → E} (hx : x ∈ D) (y : E) :
    (fun i => ⟪y, x i⟫_ℂ) ∈ coeffFibre D e := by
  change (fun i => ⟪y,x i⟫_ℂ • e) ∈ D
  exact hD ((innerSL ℂ y).smulRight e) x hx

theorem fibre_smul_mem (D : Submodule ℂ (Fin n → E)) {e : E}
    (he : ⟪e,e⟫_ℂ = 1)
    (hD : ∀ C : E →L[ℂ] E, Preserves D C)
    {a : Fin n → ℂ} (ha : a ∈ coeffFibre D e) (y : E) :
    (fun i => a i • y) ∈ D := by
  let C : E →L[ℂ] E := (innerSL ℂ e).smulRight y
  have ha' : (fun i => a i • e) ∈ D := ha
  have h := hD C _ ha'
  have hC : C e = y := by
    change ⟪e,e⟫_ℂ • y = y
    rw [he, one_smul]
  have hh : (fun i => C (a i • e)) = (fun i => a i • y) := by
    funext i
    rw [map_smul, hC]
  change (fun i => C (a i • e)) ∈ D at h
  rwa [hh] at h

def mix (b : Fin s → Fin n → ℂ) (u : Fin s → E) : Fin n → E :=
  fun i => ∑ j, b j i • u j

theorem mix_mem (D : Submodule ℂ (Fin n → E)) {e : E}
    (he : ⟪e,e⟫_ℂ = 1)
    (hD : ∀ C : E →L[ℂ] E, Preserves D C)
    (b : Fin s → Fin n → ℂ) (hb : ∀ j, b j ∈ coeffFibre D e)
    (u : Fin s → E) : mix b u ∈ D := by
  have h : (∑ j : Fin s, fun i : Fin n => b j i • u j) ∈ D :=
    D.sum_mem (fun j _ => fibre_smul_mem D he hD (hb j) (u j))
  convert h using 1
  funext i
  simp [mix, Finset.sum_apply]

end Shifts.B4CoefficientCandidate
