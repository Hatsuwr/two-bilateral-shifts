import Shifts.A2ActualAmbientExhaustion

noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000
namespace Shifts.A2AdjointProjectionCoordinates
open Shifts Shifts.A2PackedStage Shifts.A2PackedTower Shifts.A2ActualAmbientExhaustion
open scoped InnerProductSpace

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem project_range (J : E →ₗᵢ[ℂ] H) (P : Submodule ℂ H) [P.HasOrthogonalProjection]
    (hP : LinearMap.range J.toLinearMap = P) (x : H) :
    J (J.toContinuousLinearMap.adjoint x) = (P.orthogonalProjection x : H) := by
  have hmem : J (J.toContinuousLinearMap.adjoint x) ∈ P :=
    (le_of_eq hP) ⟨_,rfl⟩
  symm
  apply Submodule.eq_orthogonalProjection_of_mem_of_inner_eq_zero hmem
  intro y hy
  obtain ⟨z,rfl⟩ := (le_of_eq hP.symm) hy
  change ⟪x - J (J.toContinuousLinearMap.adjoint x), J z⟫_ℂ = 0
  rw [inner_sub_left,J.inner_map_map]
  have ha := J.toContinuousLinearMap.adjoint_inner_left z x
  exact sub_eq_zero.mpr ha.symm

universe u
variable {r : ℕ} (s : Packed.{u} r) (policy : ℕ → Packed.{u} r → StepParameters)

theorem finite_base_as_pullbacks {a b : ℕ}
    (X : Fin a → Carrier s policy) (Y : Fin b → Carrier s policy) (start : ℕ) :
    ∃ n ≥ start,
       (∑ i, ‖X i - place s policy n ((place s policy n).toContinuousLinearMap.adjoint (X i))‖^2) +
       (∑ i, ‖Y i - place s policy n ((place s policy n).toContinuousLinearMap.adjoint (Y i))‖^2)
       < 1/4096 := by
  let J := fun j => stepInclusion s policy j Shifts.A2ActualTerminalLeaves.coeff Shifts.A2ActualTerminalLeaves.coeff_ok
  let P := Shifts.A2A3CarrierAdapter.ambientStage (Shifts.A2AmbientCoordinates.V J)
  obtain ⟨n,hn,h⟩ := a3_two_frames_choose_stage P
    (Shifts.A2A3CarrierAdapter.ambientStage_mono _) (Shifts.A2A3CarrierAdapter.ambientStage_dense _)
    X Y start (1/4096) (by norm_num)
  refine ⟨n,hn,?_⟩
  have hr := Shifts.A2AmbientCoordinates.ambient_ranges J n
  have hp (z : Carrier s policy) :
      place s policy n ((place s policy n).toContinuousLinearMap.adjoint z) =
        (P n).orthogonalProjection z := project_range _ _ hr z
  simpa only [hp,a3FrameEnergy] using h

end Shifts.A2AdjointProjectionCoordinates

#print axioms Shifts.A2AdjointProjectionCoordinates.project_range
#print axioms Shifts.A2AdjointProjectionCoordinates.finite_base_as_pullbacks
