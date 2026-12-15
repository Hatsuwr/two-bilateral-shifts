import Shifts.A2InvariantFamily
import Shifts.A2UniformShrink

noncomputable section
namespace Shifts.A2RestrictedShrink
open Shifts.A2InvariantFamily

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def forgetOp : (H →L[ℂ] H) →+* Module.End ℂ H where
  toFun A := A.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The algebraic flag theorem may be fed an image of the bounded family. -/
theorem jointNilpotent_toLinearMap {S : Set (H →L[ℂ] H)} {N : ℕ}
    (hS : JointNilpotent S N)
    (w : List (Module.End ℂ H)) (hlen : w.length = N)
    (hw : ∀ A ∈ w, A ∈ forgetOp '' S) : w.prod = 0 := by
  classical
  have hchoice (A : Module.End ℂ H) :
      A ∈ forgetOp '' S → ∃ B ∈ S, forgetOp B = A := fun h => h
  let a (A : Module.End ℂ H) : H →L[ℂ] H :=
    if h : A ∈ forgetOp '' S then (hchoice A h).choose else 0
  have ha (A) (hA : A ∈ forgetOp '' S) : a A ∈ S ∧ forgetOp (a A) = A := by
    simpa only [a, dif_pos hA] using (hchoice A hA).choose_spec
  have he : (w.map a).map forgetOp = w := by
    rw [List.map_map]
    calc
      _ = w.map id := List.map_congr_left fun A hA => (ha A (hw A hA)).2
      _ = w := List.map_id _
  have hz : (w.map a).prod = 0 := hS _ (by simpa using hlen) (fun A hA => by
    obtain ⟨A',hA',rfl⟩ := List.mem_map.mp hA
    exact (ha A' (hw A' hA')).1)
  rw [← he, ← map_list_prod, hz, map_zero]

theorem exists_shrink_of_bounded_family [FiniteDimensional ℂ H]
    (S : Set (H →L[ℂ] H)) (N : ℕ) (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hS : JointNilpotent S N) :
    ∃ U Uinv : H →L[ℂ] H, U * Uinv = 1 ∧ Uinv * U = 1 ∧
      ∀ A ∈ S, ‖U * A * Uinv‖ ≤ γ * ‖A‖ := by
  obtain ⟨U,Uinv,hUi,hIu,h⟩ := A2JointFlag.exists_uniform_family_shrink
    (forgetOp '' S) N γ hγ hγ1 (jointNilpotent_toLinearMap hS)
  exact ⟨U,Uinv,hUi,hIu,fun A hA => h A ⟨A,hA,rfl⟩⟩

/-- Turn the pair of inverses furnished by flag shrinkage into exactly the
linear equivalence needed by the installed graph intertwining lemma. -/
def graphEquivOfInverses (U Uinv : H →L[ℂ] H)
    (hUi : U * Uinv = 1) (hIu : Uinv * U = 1) : H ≃ₗ[ℂ] H where
  toLinearMap := U.toLinearMap
  invFun := Uinv
  left_inv := fun x => DFunLike.congr_fun hIu x
  right_inv := fun x => DFunLike.congr_fun hUi x

@[simp] theorem graphEquivOfInverses_apply (U Uinv : H →L[ℂ] H)
    (hUi : U * Uinv = 1) (hIu : Uinv * U = 1) (x : H) :
    graphEquivOfInverses U Uinv hUi hIu x = U x := rfl

@[simp] theorem graphEquivOfInverses_symm_apply (U Uinv : H →L[ℂ] H)
    (hUi : U * Uinv = 1) (hIu : Uinv * U = 1) (x : H) :
    (graphEquivOfInverses U Uinv hUi hIu).symm x = Uinv x := rfl

/-- Simultaneously shrink both auxiliary restrictions from the *original*
nilpotent word bound. On the plus side the family is adjointed before
restriction, and the outer adjoint restores the multiplication order. -/
theorem exists_two_restricted_shrinks [CompleteSpace H]
    (r : ℕ) (D E : Submodule ℂ (Tuples r H))
    [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
    (S : Set (H →L[ℂ] H))
    (hD : ∀ A ∈ S, ∀ x ∈ D, tupleAction r A x ∈ D)
    (hE : ∀ A ∈ S, ∀ x ∈ E, tupleAction r A.adjoint x ∈ E)
    (N : ℕ) (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hS : JointNilpotent S N) :
    ∃ (U Ui : D →L[ℂ] D) (V Vi : E →L[ℂ] E),
      U * Ui = 1 ∧ Ui * U = 1 ∧ V * Vi = 1 ∧ Vi * V = 1 ∧
      ∀ A hA, ‖U * restrictOp D (tupleAction r A) (hD A hA) * Ui‖ ≤ γ * ‖A‖ ∧
         ‖(V * restrictOp E (tupleAction r A.adjoint) (hE A hA) * Vi).adjoint‖ ≤ γ * ‖A‖ := by
  let B := tupleActionHom r '' S
  let C := tupleActionHom r '' (ContinuousLinearMap.adjoint '' S)
  let hDB : ∀ A ∈ B, ∀ x ∈ D, A x ∈ D := by
    rintro A ⟨A',hA',rfl⟩
    exact hD A' hA'
  let hEC : ∀ A ∈ C, ∀ x ∈ E, A x ∈ E := by
    rintro A ⟨_,⟨A',hA',rfl⟩,rfl⟩
    exact hE A' hA'
  have hb : JointNilpotent B N := jointNilpotent_tupleAction r hS
  have hc : JointNilpotent C N := jointNilpotent_tupleAction r (jointNilpotent_adjoint hS)
  obtain ⟨U,Ui,hUi,hIu,hu⟩ :=
    exists_shrink_of_bounded_family _ N γ hγ hγ1 (jointNilpotent_restrict D B hDB hb)
  obtain ⟨V,Vi,hVi,hIv,hv⟩ :=
    exists_shrink_of_bounded_family _ N γ hγ hγ1 (jointNilpotent_restrict E C hEC hc)
  refine ⟨U,Ui,V,Vi,hUi,hIu,hVi,hIv,fun A hA => ⟨?_,?_⟩⟩
  · have h := hu (restrictOp D (tupleAction r A) (hD A hA))
      ⟨⟨tupleAction r A,⟨A,hA,rfl⟩⟩,rfl⟩
    exact h.trans (mul_le_mul_of_nonneg_left
      ((restrictOp_norm_le _ _ _).trans (tupleAction_norm_le _ _)) hγ.le)
  · have h := hv (restrictOp E (tupleAction r A.adjoint) (hE A hA))
      ⟨⟨tupleAction r A.adjoint,⟨A.adjoint,⟨A,hA,rfl⟩,rfl⟩⟩,rfl⟩
    simpa only [LinearIsometryEquiv.norm_map] using
      h.trans (mul_le_mul_of_nonneg_left
        ((restrictOp_norm_le _ _ _).trans ((tupleAction_norm_le _ _).trans_eq
          (LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint A))) hγ.le)

end Shifts.A2RestrictedShrink

#print axioms Shifts.A2RestrictedShrink.jointNilpotent_toLinearMap
#print axioms Shifts.A2RestrictedShrink.exists_shrink_of_bounded_family
#print axioms Shifts.A2RestrictedShrink.graphEquivOfInverses
#print axioms Shifts.A2RestrictedShrink.exists_two_restricted_shrinks
