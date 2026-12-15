import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Tactic

noncomputable section
namespace Shifts.A2OppositePrimary
open scoped BigOperators InnerProductSpace

variable {I H F G : Type*} [Fintype I]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

def primaryTuple (j : H →ₗᵢ[ℂ] F) (d : PiLp 2 fun _ : I => H) :
    PiLp 2 fun _ : I => F :=
  (WithLp.equiv 2 (I → F)).symm (fun i => j (d i))

@[simp] theorem primaryTuple_apply (j : H →ₗᵢ[ℂ] F) (d : PiLp 2 fun _ : I => H)
    (i : I) : primaryTuple j d i = j (d i) := rfl

theorem primaryTuple_mem_orthogonal_graph
    (D : Submodule ℂ (PiLp 2 fun _ : I => H))
    (P : Submodule ℂ (PiLp 2 fun _ : I => F))
    (j : H →ₗᵢ[ℂ] F) (J : I → G →ₗᵢ[ℂ] F)
    (U : D →ₗ[ℂ] G) (δ : ℂ)
    (horth : ∀ i (v : G) (w : H), ⟪J i v, j w⟫_ℂ = 0)
    (hP : ∀ z ∈ P, ∃ x : D, ∀ i,
      z i = j ((x : PiLp 2 fun _ : I => H) i) + δ • J i (U x))
    {d : PiLp 2 fun _ : I => H} (hd : d ∈ Dᗮ) : primaryTuple j d ∈ Pᗮ := by
  apply (Submodule.mem_orthogonal _ _).mpr
  intro z hz
  obtain ⟨x,hx⟩ := hP z hz
  have Hx : ⟪(x : PiLp 2 fun _ : I => H), d⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hd x x.property
  rw [PiLp.inner_apply] at Hx ⊢
  simp only [hx, primaryTuple_apply, inner_add_left, inner_smul_left, horth,
    mul_zero, add_zero, j.inner_map_map]
  exact Hx

#print axioms primaryTuple_mem_orthogonal_graph
end Shifts.A2OppositePrimary
