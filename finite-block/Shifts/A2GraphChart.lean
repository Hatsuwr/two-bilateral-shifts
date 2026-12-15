import Shifts.A2CrossGlue
import Shifts.A2ConcreteGraph

noncomputable section
namespace Shifts.A2GraphChart
open scoped InnerProductSpace
open Shifts.A2InvariantFamily Shifts.A2InstalledDiagonal Shifts.A2CrossGlue Shifts.A2ConcreteGraph

variable {E F X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
variable {r : ℕ}

theorem tupleMap_inner_of_isometry (e : E ≃ₗᵢ[ℂ] X) (u v : Tuples r E) :
    ⟪tupleMap e.toLinearEquiv.toLinearMap u, tupleMap e.toLinearEquiv.toLinearMap v⟫_ℂ =
      ⟪u,v⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl (fun i _ => e.inner_map_map (u i) (v i))

/-- Pullback preserves the rectangular operator norm bound. -/
def pullCross (e : E ≃ₗᵢ[ℂ] X) (f : F ≃ₗᵢ[ℂ] Y) (C : X →L[ℂ] Y) : E →L[ℂ] F :=
  f.symm.toLinearIsometry.toContinuousLinearMap.comp (C.comp e.toLinearIsometry.toContinuousLinearMap)

theorem pullCross_norm_le (e : E ≃ₗᵢ[ℂ] X) (f : F ≃ₗᵢ[ℂ] Y) (C : X →L[ℂ] Y) :
    ‖pullCross e f C‖ ≤ ‖C‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg C)
  intro x
  change ‖f.symm (C (e x))‖ ≤ ‖C‖ * ‖x‖
  rw [f.symm.norm_map, ← e.norm_map x]
  exact C.le_opNorm (e x)

theorem pullCross_inner (e : E ≃ₗᵢ[ℂ] X) (f : F ≃ₗᵢ[ℂ] Y) (C : X →L[ℂ] Y)
    (x : E) (y : F) : ⟪pullCross e f C x, y⟫_ℂ = ⟪C (e x), f y⟫_ℂ := by
  rw [← f.inner_map_map]
  change ⟪f (f.symm (C (e x))), f y⟫_ℂ = _
  rw [f.apply_symm_apply]

/-- The corner detected in an orthonormal coordinate chart is admissible
in the original binary L² chart, with no loss of inner product or norm. -/
theorem pullCross_admissible
    (e : E ≃ₗᵢ[ℂ] X) (f : F ≃ₗᵢ[ℂ] Y)
    (P : Submodule ℂ (Tuples r E)) (Q : Submodule ℂ (Tuples r F))
    (C : X →L[ℂ] Y)
    (hC : C ∈ crossAdmissible
      (P.map (tupleMap e.toLinearEquiv.toLinearMap))
      (Q.map (tupleMap f.toLinearEquiv.toLinearMap))) :
    pullCross e f C ∈ crossAdmissible P Q := by
  intro z hz
  apply (Q.mem_orthogonal _).mpr
  intro w hw
  have hz' : tupleMap e.toLinearEquiv.toLinearMap z ∈
      P.map (tupleMap e.toLinearEquiv.toLinearMap) := ⟨z,hz,rfl⟩
  have hw' : tupleMap f.toLinearEquiv.toLinearMap w ∈
      Q.map (tupleMap f.toLinearEquiv.toLinearMap) := ⟨w,hw,rfl⟩
  have hh := ((Q.map (tupleMap f.toLinearEquiv.toLinearMap)).mem_orthogonal _).mp
    (hC _ hz') _ hw'
  have hcomp :
      tupleMap f.toLinearEquiv.toLinearMap (tupleMap (pullCross e f C).toLinearMap z) =
      tupleMap C.toLinearMap (tupleMap e.toLinearEquiv.toLinearMap z) := by
    apply (WithLp.equiv 2 (Fin r → Y)).injective
    funext i
    change f (f.symm (C (e (z i)))) = C (e (z i))
    rw [f.apply_symm_apply]
  rw [← hcomp, tupleMap_inner_of_isometry] at hh
  exact hh

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- A chart transports the whole installed graph, not only its auxiliary
basis coefficients. It need only agree on the two kinds of injections. -/
theorem installedGraph_range_map
    (P : Submodule ℂ (Tuples r H)) (j : H →ₗ[ℂ] E) (J : Fin r → G →ₗ[ℂ] E)
    (j' : H →ₗ[ℂ] X) (J' : Fin r → G →ₗ[ℂ] X)
    (U : P →ₗ[ℂ] G) (δ : ℂ) (e : E ≃ₗᵢ[ℂ] X)
    (hj : ∀ x, e (j x) = j' x) (hJ : ∀ i x, e (J i x) = J' i x) :
    (LinearMap.range (installedGraph P j J U δ)).map
      (tupleMap e.toLinearEquiv.toLinearMap) = LinearMap.range (installedGraph P j' J' U δ) := by
  rw [← LinearMap.range_comp]
  congr 1
  apply LinearMap.ext
  intro z
  apply (WithLp.equiv 2 (Fin r → X)).injective
  funext i
  change e (installedGraph P j J U δ z i) = installedGraph P j' J' U δ z i
  simp [installedGraph_apply, hj, hJ]

end Shifts.A2GraphChart

#print axioms Shifts.A2GraphChart.tupleMap_inner_of_isometry
#print axioms Shifts.A2GraphChart.pullCross_norm_le
#print axioms Shifts.A2GraphChart.pullCross_inner
#print axioms Shifts.A2GraphChart.pullCross_admissible
#print axioms Shifts.A2GraphChart.installedGraph_range_map
