import Shifts.B6CircleCoordinateSplit

noncomputable section
namespace Shifts
open MeasureTheory
open scoped InnerProductSpace

/-- Conjugate a bounded operator on the original amplification into the
countable-fibre circle model. -/
def b6_conjAmp {r : ℕ} (U : B6Amp r ≃ₗᵢ[ℂ] B6CircleL2)
    (P : B6Amp r →L[ℂ] B6Amp r) : B6CircleL2 →L[ℂ] B6CircleL2 :=
  U.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (P.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)

@[simp] theorem b6_conjAmp_apply {r : ℕ} (U : B6Amp r ≃ₗᵢ[ℂ] B6CircleL2)
    (P : B6Amp r →L[ℂ] B6Amp r) (y : B6CircleL2) :
    b6_conjAmp U P y = U (P (U.symm y)) := rfl

/-- Operators required for the next descent step, supplied as genuine
bounded operators on the circle model, not yet as measurable fields. -/
structure B6CircleSplit (r : ℕ) (a₀ : Fin r) where
  Z : B6CircleL2 ≃ₗᵢ[ℂ] B6CircleL2
  z_apply : ∀ x, Z x =ᵐ[circleHaar] fun y => circleCoord y • x y
  P : Fin r → B6CircleL2 →L[ℂ] B6CircleL2
  Q : Fin r → (B6CircleL2 ≃ₗᵢ[ℂ] B6CircleL2)
  partition : ∀ x, ∑ a : Fin r, P a x = x
  p_idem : ∀ a x, P a (P a x) = P a x
  p_symmetric : ∀ a x y, ⟪P a x, y⟫_ℂ = ⟪x, P a y⟫_ℂ
  p_commute : ∀ a x, P a (Z x) = Z (P a x)
  q_commute : ∀ a x, Q a (Z x) = Z (Q a x)
  swap_intertwine : ∀ a x, P a (Q a x) = Q a (P a₀ x)

def b6_circleSplit_of_model {T : PhaseL2 ≃ₗᵢ[ℂ] PhaseL2} {r : ℕ} (a₀ : Fin r)
    (U : B6Amp r ≃ₗᵢ[ℂ] B6CircleL2)
    (hU : ∀ x, U (ampShift T r x) =ᵐ[circleHaar] fun y => circleCoord y • U x y) :
    B6CircleSplit r a₀ := by
  let Z := U.symm.trans ((ampShift T r).trans U)
  let P (a : Fin r) := b6_conjAmp U (b6_coordProjection a)
  let Q (a : Fin r) := U.symm.trans ((b6_coordSwap a₀ a).trans U)
  refine ⟨Z, ?_, P, Q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simpa only [Z, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
      using hU (U.symm x)
  · intro x
    simp only [P, b6_conjAmp_apply, ← map_sum, b6_coordProjection_partition,
      LinearIsometryEquiv.apply_symm_apply]
  · intro a x
    simp only [P, b6_conjAmp_apply, LinearIsometryEquiv.symm_apply_apply,
      b6_coordProjection_idem]
  · intro a x y
    simp only [P, b6_conjAmp_apply]
    calc
      _ = ⟪U (b6_coordProjection a (U.symm x)), U (U.symm y)⟫_ℂ := by
        rw [U.apply_symm_apply]
      _ = ⟪b6_coordProjection a (U.symm x), U.symm y⟫_ℂ := U.inner_map_map _ _
      _ = ⟪U.symm x, b6_coordProjection a (U.symm y)⟫_ℂ := b6_coordProjection_symmetric _ _ _
      _ = ⟪U (U.symm x), U (b6_coordProjection a (U.symm y))⟫_ℂ := (U.inner_map_map _ _).symm
      _ = _ := by rw [U.apply_symm_apply]
  · intro a x
    simp only [Z, P, b6_conjAmp_apply, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.symm_apply_apply, b6_coordProjection_amp]
  · intro a x
    simp only [Z, Q, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.symm_apply_apply, b6_coordSwap_amp]
  · intro a x
    simp only [P, Q, b6_conjAmp_apply, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.symm_apply_apply, b6_coordProjection_swap]

theorem phaseB5_transport_circle_split {T : PhaseL2 ≃ₗᵢ[ℂ] PhaseL2} {r : ℕ}
    (a₀ : Fin r) (h : InfiniteShift (ampShift T r)) :
    Nonempty (B6CircleSplit r a₀) := by
  obtain ⟨U, hU⟩ := phaseB5_amp_circle_model h
  exact ⟨b6_circleSplit_of_model a₀ U hU⟩

end Shifts
