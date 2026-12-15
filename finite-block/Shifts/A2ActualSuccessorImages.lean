import Shifts.A2ActualSideAlgebras

noncomputable section
set_option maxHeartbeats 3500000
namespace Shifts.A2ActualSuccessorImages
open A2ActualDiagonal A2InvariantFamily A2AuxiliaryOrder A2InstalledDiagonal
  A2ActualSideAlgebras A2MixedForkClosure A2InstalledCrossGlue A2SuccessorAlgebra
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {r : ℕ}

variable (S : NonUnitalSubalgebra ℂ (H →L[ℂ] H))
variable (D E : Submodule ℂ (Tuples r H)) [CompleteSpace E]
  [CompleteSpace (Tuples r E)] [CompleteSpace (Side H E r)]
  [CompleteSpace (Tuples r (Side H E r))]
variable (U Ui : D →L[ℂ] D) (V Vi : E →L[ℂ] E)
  (hUi : U*Ui = 1) (hIu : Ui*U = 1) (hVi : V*Vi = 1) (hIv : Vi*V = 1)
  (invD : ∀ A ∈ S, Preserves D A)
  (invE : ∀ A ∈ S, Preserves E A.adjoint) (δ : ℂ)

def successor : NonUnitalSubalgebra ℂ
    (ForkSpace H (Tuples r D) (Tuples r E) →L[ℂ] ForkSpace H (Tuples r D) (Tuples r E)) :=
  installedSuccessor D E U.toLinearMap V.toLinearMap δ
    (NonUnitalAlgHom.range (minusHom S D U Ui hIu invD))
    (NonUnitalAlgHom.range (plusHom S E V Vi hIv invE))
    (fun _ ha z hz => by
      obtain ⟨A,rfl⟩ := (NonUnitalAlgHom.mem_range _).1 ha
      exact minusSide_installedGraph D U Ui hUi hIu A (invD A A.property) δ z hz)
    (fun _ hb z hz => by
      obtain ⟨B,rfl⟩ := (NonUnitalAlgHom.mem_range _).1 hb
      exact plusSide_preserves_graph_complement E V Vi hVi hIv B (invE B B.property) δ z hz)

theorem actual_entry_member (a b : S) (X : Side H D r →L[ℂ] Side H E r)
    (hX : CrossCondition D E U.toLinearMap V.toLinearMap δ X) :
    mixed (minusSide D U Ui a (invD a a.property)) X (plusSide E V Vi b (invE b b.property)) ∈
      successor S D E U Ui V Vi hUi hIu hVi hIv invD invE δ :=
  ⟨_, NonUnitalAlgHom.mem_range_self (minusHom S D U Ui hIu invD) a,
    _, NonUnitalAlgHom.mem_range_self (plusHom S E V Vi hIv invE) b, X, hX, rfl⟩

theorem zero_cross_eq_diag (a b : S) :
    mixed (minusSide D U Ui a (invD a a.property)) 0 (plusSide E V Vi b (invE b b.property)) =
      installedForkDiag D E U Ui V Vi a b (invD a a.property) (invE b b.property) := by
  apply ContinuousLinearMap.ext
  intro z
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · rw [WithLp.equiv_fst, WithLp.equiv_fst, mixed_fst]
    rfl
  · rw [WithLp.equiv_snd, WithLp.equiv_snd, mixed_snd]
    simp only [ContinuousLinearMap.zero_apply, zero_add]
    rfl

theorem installed_diag_member (a b : S) :
    installedForkDiag D E U Ui V Vi a b (invD a a.property) (invE b b.property) ∈
      successor S D E U Ui V Vi hUi hIu hVi hIv invD invE δ := by
  rw [← zero_cross_eq_diag S D E U Ui V Vi invD invE]
  exact actual_entry_member S D E U Ui V Vi hUi hIu hVi hIv invD invE δ a b 0
    ((crossSubmodule D E U.toLinearMap V.toLinearMap δ).zero_mem)

#print axioms successor
#print axioms actual_entry_member
#print axioms installed_diag_member
end Shifts.A2ActualSuccessorImages
