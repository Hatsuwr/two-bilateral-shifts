import Shifts.Orbit
import Shifts.Wandering

/-! The nonreducing subspace in the first failed amplification supplies a
normalized obstruction on the entire generated algebra. -/

noncomputable section
namespace Shifts
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {r : ℕ}

/-- Convert a nonreducing invariant subspace into the normalized tuple used in
the separation argument. The product topology is used for the hypothesis,
and the orthogonal difference is taken in the equivalent Hilbert norm. -/
theorem geometric_witness (S T : E ≃ₗᵢ[ℂ] E) (D : Submodule ℂ (Fin r → E))
    (hc : IsClosed (D : Set (Fin r → E)))
    (hs : Preserves D S.toContinuousLinearEquiv.toContinuousLinearMap)
    (ht : Preserves D T.toContinuousLinearEquiv.toContinuousLinearMap)
    (hn : ¬ Preserves D S.symm.toContinuousLinearEquiv.toContinuousLinearMap) :
    ∃ x : Fin r → E, (∑ i, ‖x i‖ ^ 2) = 1 ∧
      ∀ B ∈ generated S.toContinuousLinearEquiv.toContinuousLinearMap
        T.toContinuousLinearEquiv.toContinuousLinearMap,
        ∑ i, ⟪B (x i), S.symm (x i)⟫_ℂ = 0 := by
  let F := PiLp.continuousLinearEquiv (p := 2) (𝕜 := ℂ) (β := fun _ : Fin r => E)
  let U := LinearIsometryEquiv.piLpCongrRight 2 (fun _ : Fin r => S)
  let M := D.comap F.toLinearEquiv.toLinearMap
  letI : CompleteSpace (PiLp 2 (fun _ : Fin r => E)) :=
    inferInstanceAs (CompleteSpace (Fin r → E))
  have hmc : IsClosed (M : Set (PiLp 2 (fun _ : Fin r => E))) := hc.preimage F.continuous
  have hmi : ∀ v ∈ M, U v ∈ M := fun v hv => hs (F v) hv
  have hmn : ¬ ∀ v ∈ M, U.symm v ∈ M := by
    intro hred
    exact hn (fun v hv => hred (F.symm v) hv)
  obtain ⟨w, hw, hnorm, _⟩ := Wold.exists_wandering U M hmc hmi hmn
  obtain ⟨hwm, horth⟩ := (Wold.mem_wander U M).mp hw
  refine ⟨F w, ?_, ?_⟩
  · change (∑ i, ‖w i‖ ^ 2) = 1
    rw [← PiLp.norm_sq_eq_of_L2, hnorm, one_pow]
  · intro B hB
    let v := F.symm (fun i => B (F w i))
    have hv : v ∈ M := preserves_generated hs ht B hB (F w) hwm
    change ⟪v, U.symm w⟫_ℂ = 0
    rw [← U.inner_map_map, U.apply_symm_apply]
    exact horth v hv

end Shifts
