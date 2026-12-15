import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section
namespace Shifts.A2GraphOrthogonal
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem adjoint_preserves_orthogonal_of_preserves
    (D : Submodule ℂ H) (A : H →L[ℂ] H)
    (hA : ∀ x ∈ D, A x ∈ D) :
    ∀ y ∈ Dᗮ, A.adjoint y ∈ Dᗮ := by
  intro y hy
  apply (Submodule.mem_orthogonal _ _).mpr
  intro x hx
  rw [A.adjoint_inner_right]
  exact (Submodule.mem_orthogonal _ _).mp hy (A x) (hA x hx)

theorem preserves_orthogonal_of_adjoint_preserves
    (E : Submodule ℂ H) (A : H →L[ℂ] H)
    (hA : ∀ x ∈ E, A.adjoint x ∈ E) :
    ∀ y ∈ Eᗮ, A y ∈ Eᗮ := by
  simpa only [ContinuousLinearMap.adjoint_adjoint] using
    adjoint_preserves_orthogonal_of_preserves E A.adjoint hA

variable {I : Type*} [Fintype I] [CompleteSpace (PiLp 2 (fun _ : I => H))]

theorem diagonal_orthogonal_bridge
    (P : Submodule ℂ (PiLp 2 (fun _ : I => H)))
    (B : PiLp 2 (fun _ : I => H) →L[ℂ] PiLp 2 (fun _ : I => H))
    (A : H →L[ℂ] H)
    (hB : ∀ x : PiLp 2 (fun _ : I => H), ∀ i : I, B.adjoint x i = A.adjoint (x i))
    (hP : ∀ x ∈ P, ∀ y : PiLp 2 (fun _ : I => H),
      (∀ i : I, y i = A.adjoint (x i)) → y ∈ P) :
    ∀ x ∈ Pᗮ, B x ∈ Pᗮ :=
  preserves_orthogonal_of_adjoint_preserves P B fun x hx => hP x hx _ (hB x)

#print axioms adjoint_preserves_orthogonal_of_preserves
#print axioms diagonal_orthogonal_bridge
end Shifts.A2GraphOrthogonal

