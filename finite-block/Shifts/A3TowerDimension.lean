import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

noncomputable section
namespace Shifts
open scoped InnerProductSpace

variable {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Two orthogonal primary copies double the dimension, without an
additional positivity proof for each orthogonal increment. -/
theorem a3_two_primary_finrank [FiniteDimensional ℂ E] [FiniteDimensional ℂ H]
    (U V : E →ₗᵢ[ℂ] H) (h : ∀ x y, ⟪U x, V y⟫_ℂ = 0) :
    2 * Module.finrank ℂ E ≤ Module.finrank ℂ H := by
  let L : E × E →ₗ[ℂ] H := U.toLinearMap.coprod V.toLinearMap
  have hL : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨x,y⟩ he
    change U x + V y = 0 at he
    have hx : ⟪U x, U x + V y⟫_ℂ = 0 := by rw [he,inner_zero_right]
    rw [inner_add_right, h, add_zero, U.inner_map_map] at hx
    have hx0 := inner_self_eq_zero.mp hx
    subst x
    simp only [map_zero, zero_add] at he
    have hy0 : y = 0 := V.injective (by simpa only [map_zero] using he)
    subst y
    rfl
  have hd := LinearMap.finrank_le_finrank_of_injective hL
  rw [Module.finrank_prod] at hd
  omega

/-- A common carrier containing all finite stages of a doubling tower is
infinite-dimensional. The hypothesis requires no basis index transport. -/
theorem a3_tower_not_finiteDimensional {K : ℕ → Type*}
    [∀ j, NormedAddCommGroup (K j)] [∀ j, InnerProductSpace ℂ (K j)]
    [∀ j, FiniteDimensional ℂ (K j)]
    (J : ∀ j, K j →ₗᵢ[ℂ] H)
    (h₀ : 0 < Module.finrank ℂ (K 0))
    (hgrow : ∀ j, 2 * Module.finrank ℂ (K j) ≤ Module.finrank ℂ (K (j+1))) :
    ¬ FiniteDimensional ℂ H := by
  intro hH
  letI : FiniteDimensional ℂ H := hH
  have hd (j : ℕ) : j + 1 ≤ Module.finrank ℂ (K j) := by
    induction j with
    | zero => omega
    | succ j ih =>
      have hstep := hgrow j
      omega
  let d := Module.finrank ℂ H
  have hbound : Module.finrank ℂ (K d) ≤ d :=
    LinearMap.finrank_le_finrank_of_injective (J d).injective
  have hbad := (hd d).trans hbound
  omega

end Shifts

#print axioms Shifts.a3_two_primary_finrank
#print axioms Shifts.a3_tower_not_finiteDimensional
