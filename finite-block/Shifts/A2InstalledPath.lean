import Shifts.A2ConcreteGraph
import Shifts.A2GraphPerturbation
import Shifts.A2OppositePrimary
import Shifts.A2BalancedPath

noncomputable section
namespace Shifts.A2InstalledPath
open scoped InnerProductSpace
open Shifts.A2ConcreteGraph Shifts.A2GraphPerturbation Shifts.A2OppositePrimary Shifts.A2BalancedPath

variable {I H L R G V K : Type*} [Fintype I]
 [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [NormedAddCommGroup L] [InnerProductSpace ℂ L]
 [NormedAddCommGroup R] [InnerProductSpace ℂ R]
 [NormedAddCommGroup G] [InnerProductSpace ℂ G]
 [NormedAddCommGroup V] [InnerProductSpace ℂ V]
 [NormedAddCommGroup K] [InnerProductSpace ℂ K]

theorem installed_left_path
    (D E : Submodule ℂ (PiLp 2 fun _ : I => H))
    (u : H →ₗᵢ[ℂ] L) (v : H →ₗᵢ[ℂ] R)
    (J : I → G →ₗᵢ[ℂ] L) (O : I → V →ₗᵢ[ℂ] R)
    (U : D →ₗ[ℂ] G) (Vmap : E →ₗ[ℂ] V)
    (j : (PiLp 2 fun _ : I => L) →ₗᵢ[ℂ] K)
    (k : (PiLp 2 fun _ : I => R) →ₗᵢ[ℂ] K)
    (c δ : ℂ) (d : D)
    (hde : (d : PiLp 2 fun _ : I => H) ∈ Eᗮ)
    (hO : ∀ i (a : V) (b : H), ⟪O i a, v b⟫_ℂ = 0)
    (P : Submodule ℂ K) [P.HasOrthogonalProjection]
    (hP : P =
      (LinearMap.range (installedGraph D u.toLinearMap (fun i => (J i).toLinearMap) U δ)).map j.toLinearMap ⊔
      (LinearMap.range (installedGraph E v.toLinearMap (fun i => (O i).toLinearMap) Vmap δ))ᗮ.map k.toLinearMap) :
    let x := balance j k c (primaryTuple u d) (primaryTuple v d)
    ‖x - (P.orthogonalProjection x : K)‖ ≤
      ‖c‖ * (Real.sqrt (Fintype.card I : ℝ) * (‖δ‖ * ‖U d‖)) := by
  let a := primaryTuple u (d : PiLp 2 fun _ : I => H)
  let b := primaryTuple v (d : PiLp 2 fun _ : I => H)
  let z := installedGraph D u.toLinearMap (fun i => (J i).toLinearMap) U δ d
  have hz : j z ∈ P := by
    rw [hP]
    apply Submodule.mem_sup_left
    exact ⟨z, ⟨d,rfl⟩,rfl⟩
  have hb0 : b ∈
      (LinearMap.range (installedGraph E v.toLinearMap (fun i => (O i).toLinearMap) Vmap δ))ᗮ := by
    apply primaryTuple_mem_orthogonal_graph E _ v O Vmap δ hO _ hde
    rintro _ ⟨x,rfl⟩
    exact ⟨x, installedGraph_apply E v.toLinearMap (fun i => (O i).toLinearMap) Vmap δ x⟩
  have hb : k b ∈ P := by
    rw [hP]
    apply Submodule.mem_sup_right
    exact ⟨b,hb0,rfl⟩
  have hcandidate : balance j k c z b ∈ P := P.smul_mem c (P.add_mem hz hb)
  have hpath := projected_left_path P j k c a z b hcandidate
  have hdist : ‖z-a‖ = Real.sqrt (Fintype.card I : ℝ) * (‖δ‖ * ‖U d‖) := by
    apply graph_displacement_bound J (U d) δ a z
    intro i
    change (u ((d : PiLp 2 fun _ : I => H) i) + δ • J i (U d)) -
      u ((d : PiLp 2 fun _ : I => H) i) = _
    abel
  simpa only [norm_sub_rev a z, hdist] using hpath

#print axioms installed_left_path
end Shifts.A2InstalledPath
