import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section
namespace Shifts.A2ConcreteGraph
open scoped InnerProductSpace

variable {I H F G : Type*} [Fintype I]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

abbrev Tuples (K : Type*) [NormedAddCommGroup K] := PiLp 2 (fun _ : I => K)

def installedGraph (P : Submodule ℂ (@Tuples I H _))
    (j : H →ₗ[ℂ] F) (J : I → G →ₗ[ℂ] F) (U : P →ₗ[ℂ] G) (δ : ℂ) :
    P →ₗ[ℂ] @Tuples I F _ where
  toFun d := (WithLp.equiv 2 (I → F)).symm fun i =>
    j ((d : @Tuples I H _) i) + δ • J i (U d)
  map_add' x y := by
    apply (WithLp.equiv 2 _).injective
    funext i
    simp [add_assoc, add_left_comm, smul_add]
  map_smul' c x := by
    apply (WithLp.equiv 2 _).injective
    funext i
    simp [smul_add, smul_comm δ c]

@[simp] theorem installedGraph_apply (P : Submodule ℂ (@Tuples I H _))
    (j : H →ₗ[ℂ] F) (J : I → G →ₗ[ℂ] F) (U : P →ₗ[ℂ] G) (δ : ℂ)
    (d : P) (i : I) :
    installedGraph P j J U δ d i = j ((d : @Tuples I H _) i) + δ • J i (U d) := rfl

theorem installedGraph_injective (P : Submodule ℂ (@Tuples I H _))
    (j : H →ₗ[ℂ] F) (J : I → G →ₗ[ℂ] F) (U : P →ₗ[ℂ] G) (δ : ℂ)
    (p : F →ₗ[ℂ] H) (hp : ∀ x, p (j x) = x)
    (hJ : ∀ i x, p (J i x) = 0) :
    Function.Injective (installedGraph P j J U δ) := by
  intro a b hab
  apply Subtype.ext
  apply (WithLp.equiv 2 _).injective
  funext i
  have h := congrArg (fun t : @Tuples I F _ => p (t i)) hab
  simpa [hp,hJ] using h

theorem installedGraph_intertwines (P : Submodule ℂ (@Tuples I H _))
    (j : H →ₗ[ℂ] F) (J : I → G →ₗ[ℂ] F) (U : P ≃ₗ[ℂ] G) (δ : ℂ)
    (A : Module.End ℂ H) (T : Module.End ℂ P) (L : Module.End ℂ F)
    (hA : ∀ d : P, ∀ i, A ((d : @Tuples I H _) i) = ((T d : P) : @Tuples I H _) i)
    (hj : ∀ x, L (j x) = j (A x))
    (hJ : ∀ i g, L (J i g) = J i (U (T (U.symm g))))
    (d : P) (i : I) :
    L (installedGraph P j J U.toLinearMap δ d i) =
      installedGraph P j J U.toLinearMap δ (T d) i := by
  simp [hj,hA,hJ]

theorem installedGraph_invariant
    (P : Submodule ℂ (@Tuples I H _))
    (j : H →ₗ[ℂ] F) (J : I → G →ₗ[ℂ] F) (U : P ≃ₗ[ℂ] G) (δ : ℂ)
    (A : Module.End ℂ H) (T : Module.End ℂ P) (L : Module.End ℂ F)
    (Lr : Module.End ℂ (@Tuples I F _))
    (hLr : ∀ x : @Tuples I F _, ∀ i, Lr x i = L (x i))
    (hA : ∀ d : P, ∀ i, A ((d : @Tuples I H _) i) = ((T d : P) : @Tuples I H _) i)
    (hj : ∀ x, L (j x) = j (A x))
    (hJ : ∀ i g, L (J i g) = J i (U (T (U.symm g)))) :
    ∀ z ∈ LinearMap.range (installedGraph P j J U.toLinearMap δ),
      Lr z ∈ LinearMap.range (installedGraph P j J U.toLinearMap δ) := by
  intro z hz
  obtain ⟨d,rfl⟩ := hz
  refine ⟨T d, ?_⟩
  apply (WithLp.equiv 2 _).injective
  funext i
  change (installedGraph P j J U.toLinearMap δ (T d)) i =
    (Lr (installedGraph P j J U.toLinearMap δ d)) i
  rw [hLr, installedGraph_intertwines P j J U δ A T L hA hj hJ]

#print axioms installedGraph_injective
#print axioms installedGraph_intertwines
#print axioms installedGraph_invariant
end Shifts.A2ConcreteGraph

