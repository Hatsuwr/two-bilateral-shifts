import Shifts.A2SuccessorMap
import Shifts.A2PrimaryCopies

noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000
namespace Shifts.A2ActualSiblingError
open Shifts.A2InvariantFamily Shifts.A2AuxiliaryOrder Shifts.A2ActualDiagonal
open Shifts.A2InstalledDiagonal Shifts.A2SuccessorMap Shifts.A2PrimaryCopies A3DescendantEnergy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {r : ℕ}

/-- Apply the already proved max-sibling inequality to the concrete successor
lift, not to an assumed block operator. Taking a and b in the unit ball
gives a successor in the unit ball with local error at most γ. -/
theorem actual_sibling_error
    (S : NonUnitalSubalgebra ℂ (H →L[ℂ] H)) (D E : Submodule ℂ (Tuples r H))
    [CompleteSpace D] [CompleteSpace E] [CompleteSpace (Tuples r D)]
    [CompleteSpace (Tuples r E)] [CompleteSpace (Side H E r)]
    [CompleteSpace (Tuples r (Side H E r))]
    (U Ui : D →L[ℂ] D) (V Vi : E →L[ℂ] E)
    (hUi : U*Ui = 1) (hIu : Ui*U = 1) (hVi : V*Vi = 1) (hIv : Vi*V = 1)
    (hD : ∀ A ∈ S, ∀ x ∈ D, tupleAction r A x ∈ D)
    (hE : ∀ A ∈ S, ∀ x ∈ E, tupleAction r A.adjoint x ∈ E) (δ : ℂ)
    (a b : S) (ha : ‖(a : H →L[ℂ] H)‖ ≤ 1) (hb : ‖(b : H →L[ℂ] H)‖ ≤ 1)
    (γ : ℝ) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hU : ‖minusAux D U Ui a (hD _ a.2)‖ ≤ γ * ‖(a : H →L[ℂ] H)‖)
    (hV : ‖plusAux E V Vi b (hE _ b.2)‖ ≤ γ * ‖(b : H →L[ℂ] H)‖)
    (R : Fin 2 → H →L[ℂ] H) (ε : ℝ) (hε : 0 ≤ ε)
    (hR : ∀ i : Fin 2, ‖(if i = 0 then (a : H →L[ℂ] H) else (b : H →L[ℂ] H)) - R i‖ ≤ ε) :
    let T := (independentLift S D E U Ui V Vi hUi hIu hVi hIv hD hE δ a b :
      ForkSpace H (Tuples r D) (Tuples r E) →L[ℂ] ForkSpace H (Tuples r D) (Tuples r E))
    ‖T‖ ≤ 1 ∧ ‖T - copyBlock (copies H (Tuples r D) (Tuples r E)) R‖ ≤ γ + ε := by
  intro T
  have hM : max ‖(a : H →L[ℂ] H)‖ ‖(b : H →L[ℂ] H)‖ ≤ 1 := max_le ha hb
  obtain ⟨hn, he⟩ := independentLift_bounds S D E U Ui V Vi hUi hIu hVi hIv hD hE δ
      a b γ hγ hγ1 hU hV
  change ‖T‖ ≤ _ at hn
  change ‖T - _‖ ≤ _ at he
  rw [ideal_eq_copyBlock] at he
  have hg := he.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hM hγ)
  exact ⟨hn.trans hM,copyBlock_lift_error _ (orthogonal H (Tuples r D) (Tuples r E))
    _ R T ε γ hε hR hg⟩

end Shifts.A2ActualSiblingError

#print axioms Shifts.A2ActualSiblingError.actual_sibling_error
