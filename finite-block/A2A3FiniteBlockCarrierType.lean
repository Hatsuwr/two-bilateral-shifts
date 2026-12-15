import A2A3FiniteBlockSeparation

noncomputable section
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 180000
namespace Shifts.A2A3FiniteBlockCarrierType
open Shifts Shifts.A2PackedStage Shifts.A2PackedTower Shifts.A2ConcreteInitialWitness
open Shifts.A2AmbientCoordinates Shifts.A2A3CarrierAdapter Shifts.A2HilbertTowerCarrier
open Shifts.A2AdaptiveTowerRecursion Shifts.A2A3AdaptiveDetectorWitness
open Shifts.A2ActualAmbientExhaustion Shifts.A2A3FiniteBlockSeparation
open scoped InnerProductSpace

def initialPolicy (k : ℕ) : ℕ → Packed (k+1) → StepParameters :=
  policy (schedule (weight (k+1)) (weight_ge _) (motion (k+1)) (motion_pos _)) (initial (k+1))

abbrev Hblock (k : ℕ) := Carrier (initial (k+1)) (initialPolicy k)

theorem carrier_type (k : ℕ) :
    TopologicalSpace.SeparableSpace (Hblock k) ∧ ¬ FiniteDimensional ℂ (Hblock k) := by
  let s := initial (k+1)
  let p := initialPolicy k
  let J := fun j => stepInclusion s p j Shifts.A2ActualTerminalLeaves.coeff Shifts.A2ActualTerminalLeaves.coeff_ok
  change TopologicalSpace.SeparableSpace (TowerH (V J)) ∧ ¬ FiniteDimensional ℂ (TowerH (V J))
  apply ambientType (V J)
  · rw [← (coord J 0).toLinearEquiv.finrank_eq]
    change 0 < Module.finrank ℂ (EuclideanSpace ℂ (Fin (k+1+(k+1))))
    rw [finrank_euclideanSpace_fin]
    omega
  · intro m
    let U := fun i : Fin 2 => (coord J (m+1)).toLinearIsometry.comp
      ((branch s p m i).comp (coord J m).symm.toLinearIsometry)
    refine ⟨U 0,U 1,fun x y => ?_⟩
    change ⟪coord J (m+1) (branch s p m 0 ((coord J m).symm x)),
      coord J (m+1) (branch s p m 1 ((coord J m).symm y))⟫_ℂ = 0
    rw [LinearIsometryEquiv.inner_map_map]
    exact branch_orthogonal s p m (by decide : (0:Fin 2) ≠ 1) _ _

theorem finite_block_separation_separable (k : ℕ) :
    TopologicalSpace.SeparableSpace (Hblock k) ∧ ¬ FiniteDimensional ℂ (Hblock k) ∧
    ∃ W : Subalgebra ℂ (Hblock k →L[ℂ] Hblock k),
      wotClosure (W : Set (Hblock k →L[ℂ] Hblock k)) = W ∧
      TransitiveAt (W : Set (Hblock k →L[ℂ] Hblock k)) k ∧
      ¬ TransitiveAt (W : Set (Hblock k →L[ℂ] Hblock k)) (k+1) :=
  ⟨(carrier_type k).1,(carrier_type k).2,finite_block_separation k⟩

end Shifts.A2A3FiniteBlockCarrierType

#print axioms Shifts.A2A3FiniteBlockCarrierType.carrier_type
#print axioms Shifts.A2A3FiniteBlockCarrierType.finite_block_separation_separable
