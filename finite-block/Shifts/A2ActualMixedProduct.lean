import Shifts.A2InstalledCrossGlue

noncomputable section
set_option maxHeartbeats 3200000
namespace Shifts.A2ActualMixedProduct
open A2InvariantFamily A2ActualDiagonal A2AuxiliaryOrder A2InstalledDiagonal
  A2MixedForkClosure A2InstalledCrossGlue
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {r : ℕ}

theorem minusSide_mul_actual (D : Submodule ℂ (Tuples r H))
    (U Ui : D →L[ℂ] D) (hU : Ui*U = 1) (A A' : H →L[ℂ] H)
    (hA : ∀ x ∈ D, tupleAction r A x ∈ D)
    (hA' : ∀ x ∈ D, tupleAction r A' x ∈ D)
    (hAA' : ∀ x ∈ D, tupleAction r (A*A') x ∈ D) :
    minusSide D U Ui A hA * minusSide D U Ui A' hA' =
      minusSide D U Ui (A*A') hAA' := by
  unfold minusSide
  rw [diagPair_mul]
  have hmap : tupleAction r (minusAux D U Ui A hA) * tupleAction r (minusAux D U Ui A' hA') =
      tupleAction r (minusAux D U Ui A hA * minusAux D U Ui A' hA') :=
    ((tupleActionHom r).map_mul _ _).symm
  rw [hmap, minusAux_mul D U Ui hU A A' hA hA' hAA']

theorem plusSide_mul_actual (E : Submodule ℂ (Tuples r H)) [CompleteSpace E]
    (V Vi : E →L[ℂ] E) (hV : Vi*V = 1) (B B' : H →L[ℂ] H)
    (hB : ∀ x ∈ E, tupleAction r B.adjoint x ∈ E)
    (hB' : ∀ x ∈ E, tupleAction r B'.adjoint x ∈ E)
    (hBB' : ∀ x ∈ E, tupleAction r (B*B').adjoint x ∈ E) :
    plusSide E V Vi B hB * plusSide E V Vi B' hB' =
      plusSide E V Vi (B*B') hBB' := by
  unfold plusSide
  rw [diagPair_mul]
  have hmap : tupleAction r (plusAux E V Vi B hB) * tupleAction r (plusAux E V Vi B' hB') =
      tupleAction r (plusAux E V Vi B hB * plusAux E V Vi B' hB') :=
    ((tupleActionHom r).map_mul _ _).symm
  rw [hmap, plusAux_mul E V Vi hV B B' hB hB' hBB']

theorem actual_mixed_mul (D E : Submodule ℂ (Tuples r H)) [CompleteSpace E]
    (U Ui : D →L[ℂ] D) (V Vi : E →L[ℂ] E)
    (hU : Ui*U = 1) (hV : Vi*V = 1)
    (A B A' B' : H →L[ℂ] H)
    (hA : ∀ x ∈ D, tupleAction r A x ∈ D)
    (hB : ∀ x ∈ E, tupleAction r B.adjoint x ∈ E)
    (hA' : ∀ x ∈ D, tupleAction r A' x ∈ D)
    (hB' : ∀ x ∈ E, tupleAction r B'.adjoint x ∈ E)
    (hAA' : ∀ x ∈ D, tupleAction r (A*A') x ∈ D)
    (hBB' : ∀ x ∈ E, tupleAction r (B*B').adjoint x ∈ E)
    (X X' : Side H D r →L[ℂ] Side H E r) :
    mixed (minusSide D U Ui A hA) X (plusSide E V Vi B hB) *
      mixed (minusSide D U Ui A' hA') X' (plusSide E V Vi B' hB') =
    mixed (minusSide D U Ui (A*A') hAA')
      (X.comp (minusSide D U Ui A' hA') + (plusSide E V Vi B hB).comp X')
      (plusSide E V Vi (B*B') hBB') := by
  rw [mixed_mul, minusSide_mul_actual D U Ui hU A A' hA hA' hAA',
    plusSide_mul_actual E V Vi hV B B' hB hB' hBB']

theorem actual_product_cross_entry (D E : Submodule ℂ (Tuples r H)) [CompleteSpace E]
    [CompleteSpace (Tuples r E)] [CompleteSpace (Side H E r)]
    [CompleteSpace (Tuples r (Side H E r))]
    (U Ui : D →L[ℂ] D) (V Vi : E →L[ℂ] E)
    (hUi : U*Ui = 1) (hIu : Ui*U = 1) (hVi : V*Vi = 1) (hIv : Vi*V = 1)
    (A' B : H →L[ℂ] H)
    (hA' : ∀ x ∈ D, tupleAction r A' x ∈ D)
    (hB : ∀ x ∈ E, tupleAction r B.adjoint x ∈ E) (δ : ℂ)
    (X X' : Side H D r →L[ℂ] Side H E r)
    (hX : CrossCondition D E U.toLinearMap V.toLinearMap δ X)
    (hX' : CrossCondition D E U.toLinearMap V.toLinearMap δ X') :
    CrossCondition D E U.toLinearMap V.toLinearMap δ
      (X.comp (minusSide D U Ui A' hA') + (plusSide E V Vi B hB).comp X') :=
  cross_add_comp D E U.toLinearMap V.toLinearMap δ _ _ X X'
    (minusSide_installedGraph D U Ui hUi hIu A' hA' δ)
    (plusSide_preserves_graph_complement E V Vi hVi hIv B hB δ) hX hX'

#print axioms actual_product_cross_entry
#print axioms actual_mixed_mul
end Shifts.A2ActualMixedProduct
