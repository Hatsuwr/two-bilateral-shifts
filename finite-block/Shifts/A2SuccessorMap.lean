import Shifts.A2DiagonalImages

noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 150000
namespace Shifts.A2SuccessorMap
open Shifts.A2InvariantFamily Shifts.A2AuxiliaryOrder Shifts.A2ActualDiagonal
open Shifts.A2InstalledDiagonal Shifts.A2CrossGlue Shifts.A2DiagonalImages

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {r : ℕ}
variable (S : NonUnitalSubalgebra ℂ (H →L[ℂ] H)) (D E : Submodule ℂ (Tuples r H))
variable [CompleteSpace E] [CompleteSpace (Tuples r E)] [CompleteSpace (Side H E r)]
variable [CompleteSpace (Tuples r (Side H E r))]
variable (U Ui : D →L[ℂ] D) (V Vi : E →L[ℂ] E)
variable (hUi : U*Ui = 1) (hIu : Ui*U = 1) (hVi : V*Vi = 1) (hIv : Vi*V = 1)
variable (hD : ∀ A ∈ S, ∀ x ∈ D, tupleAction r A x ∈ D)
variable (hE : ∀ A ∈ S, ∀ x ∈ E, tupleAction r A.adjoint x ∈ E) (δ : ℂ)

local notation "L" => minusSideHom S D U Ui hIu hD
local notation "RH" => plusSideHom S E V Vi hIv hE
local notation "Step" => installedSuccessorAlgebra S D E U Ui V Vi hUi hIu hVi hIv hD hE δ

/-- Two independently chosen old operators lift to one successor operator. -/
def independentLift (a b : S) : Step :=
  ⟨lowerPair (L a) 0 (RH b), by
    exact ⟨L a, NonUnitalAlgHom.mem_range_self (R := ℂ) L a, 0, Submodule.zero_mem _,
      RH b, NonUnitalAlgHom.mem_range_self (R := ℂ) RH b, rfl⟩⟩

theorem independentLift_apply (a b : S) :
    (independentLift S D E U Ui V Vi hUi hIu hVi hIv hD hE δ a b :
      ForkSpace H (Tuples r D) (Tuples r E) →L[ℂ] ForkSpace H (Tuples r D) (Tuples r E)) =
    installedForkDiag D E U Ui V Vi a b (hD _ a.2) (hE _ b.2) := by
  change lowerPair (L a) 0 (RH b) = _
  have hz : pureCross (0 : Side H D r →L[ℂ] Side H E r) = 0 := by ext x; rfl
  unfold lowerPair
  rw [hz, add_zero]
  rfl

theorem independentLift_bounds (a b : S)
    (γ : ℝ) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hU : ‖minusAux D U Ui a (hD _ a.2)‖ ≤ γ * ‖(a : H →L[ℂ] H)‖)
    (hV : ‖plusAux E V Vi b (hE _ b.2)‖ ≤ γ * ‖(b : H →L[ℂ] H)‖) :
    let T := (independentLift S D E U Ui V Vi hUi hIu hVi hIv hD hE δ a b :
      ForkSpace H (Tuples r D) (Tuples r E) →L[ℂ] ForkSpace H (Tuples r D) (Tuples r E))
    let M := max ‖(a : H →L[ℂ] H)‖ ‖(b : H →L[ℂ] H)‖
    ‖T‖ ≤ M ∧
      ‖T - forkDiag a b (0 : Tuples r D →L[ℂ] Tuples r D)
                      (0 : Tuples r E →L[ℂ] Tuples r E)‖ ≤ γ * M := by
  dsimp only
  rw [independentLift_apply]
  exact installedForkDiag_norm_and_error D E U Ui V Vi a b (hD _ a.2) (hE _ b.2)
    γ hγ hγ1 hU hV

/-- Include the old stage by taking identical inputs and zero cross corner. -/
def successorHom : S →ₙₐ[ℂ] Step where
  toFun a := independentLift S D E U Ui V Vi hUi hIu hVi hIv hD hE δ a a
  map_zero' := by
    apply Subtype.ext
    change lowerPair (L 0) 0 (RH 0) = 0
    rw [map_zero L, map_zero RH, lowerPair_zero]
  map_add' a b := by
    apply Subtype.ext
    change lowerPair (L (a+b)) 0 (RH (a+b)) =
      lowerPair (L a) 0 (RH a) + lowerPair (L b) 0 (RH b)
    rw [map_add L a b, map_add RH a b, lowerPair_add, add_zero]
  map_mul' a b := by
    apply Subtype.ext
    change lowerPair (L (a*b)) 0 (RH (a*b)) =
      lowerPair (L a) 0 (RH a) * lowerPair (L b) 0 (RH b)
    simp only [map_mul, lowerPair_mul, ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.comp_zero, add_zero]
  map_smul' c a := by
    apply Subtype.ext
    change lowerPair (L (c • a)) 0 (RH (c • a)) = c • lowerPair (L a) 0 (RH a)
    have hz : c • (0 : Side H D r →L[ℂ] Side H E r) = 0 := by
      apply ContinuousLinearMap.ext
      intro x
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply]
      exact smul_zero (A := Side H E r) c
    rw [map_smul L c a, map_smul RH c a, lowerPair_smul, hz]

/-- The underlying successor operator is exactly the installed fork, not
a conjugated or merely approximate copy. -/
theorem successorHom_apply (a : S) :
    (successorHom S D E U Ui V Vi hUi hIu hVi hIv hD hE δ a :
      ForkSpace H (Tuples r D) (Tuples r E) →L[ℂ] ForkSpace H (Tuples r D) (Tuples r E)) =
    installedForkDiag D E U Ui V Vi a a (hD _ a.2) (hE _ a.2) := by
  exact independentLift_apply S D E U Ui V Vi hUi hIu hVi hIv hD hE δ a a

local notation "P" => LinearMap.range (graphSide D U.toLinearMap δ)
local notation "Q" => LinearMap.range (graphSide E V.toLinearMap δ)

/-- All admissible pure cross corners belong to the same successor stage. -/
theorem pureCross_mem_successor {X : Side H D r →L[ℂ] Side H E r}
    (hX : X ∈ crossAdmissible P Q) : pureCross X ∈ Step := by
  have ha : lowerPair (L 0) X (RH 0) ∈ Step :=
    ⟨L 0, NonUnitalAlgHom.mem_range_self (R := ℂ) L (0 : S), X, hX,
      RH 0, NonUnitalAlgHom.mem_range_self (R := ℂ) RH (0 : S), rfl⟩
  have hz : diagPair (0 : Side H D r →L[ℂ] Side H D r)
      (0 : Side H E r →L[ℂ] Side H E r) = 0 := by ext x; rfl
  rw [map_zero L, map_zero RH, lowerPair, hz, zero_add] at ha
  exact ha

/-- The actual fork graph is invariant for every operator in the successor,
not just for the image of the old algebra. -/
theorem successor_preserves {T : ForkSpace H (Tuples r D) (Tuples r E) →L[ℂ]
      ForkSpace H (Tuples r D) (Tuples r E)} (hT : T ∈ Step) :
    ∀ z ∈ lowerGraphSpace P Q, tupleAction r T z ∈ lowerGraphSpace P Q := by
  unfold installedSuccessorAlgebra at hT
  exact graphLowerAlgebra_preserves _ _ _ _ _ _ hT

variable [CompleteSpace D] [CompleteSpace (Tuples r D)] [CompleteSpace (Side H D r)]
variable [CompleteSpace (ForkSpace H (Tuples r D) (Tuples r E))]

theorem successorHom_exact_reducing (a : S)
    (hU : ‖minusAux D U Ui a (hD _ a.2)‖ ≤ ‖(a : H →L[ℂ] H)‖)
    (hV : ‖plusAux E V Vi a (hE _ a.2)‖ ≤ ‖(a : H →L[ℂ] H)‖)
    (c : ℂ) (hc : ‖c‖ ^ 2 * (2 : ℝ) = 1) :
    let T := (successorHom S D E U Ui V Vi hUi hIu hVi hIv hD hE δ a :
      ForkSpace H (Tuples r D) (Tuples r E) →L[ℂ] ForkSpace H (Tuples r D) (Tuples r E))
    ‖T‖ = ‖(a : H →L[ℂ] H)‖ ∧ ∀ x : H,
      T (balancedPrimary c hc x) = balancedPrimary c hc ((a : H →L[ℂ] H) x) ∧
      T.adjoint (balancedPrimary c hc x) =
        balancedPrimary c hc ((a : H →L[ℂ] H).adjoint x) := by
  dsimp only
  rw [successorHom_apply]
  exact installedForkDiag_equal_reduces D E U Ui V Vi a (hD _ a.2) (hE _ a.2) hU hV c hc

end Shifts.A2SuccessorMap

#print axioms Shifts.A2SuccessorMap.successorHom
#print axioms Shifts.A2SuccessorMap.successorHom_apply
#print axioms Shifts.A2SuccessorMap.successorHom_exact_reducing

#print axioms Shifts.A2SuccessorMap.pureCross_mem_successor
#print axioms Shifts.A2SuccessorMap.successor_preserves

#print axioms Shifts.A2SuccessorMap.independentLift_apply
#print axioms Shifts.A2SuccessorMap.independentLift_bounds
