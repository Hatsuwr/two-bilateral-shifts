import Shifts.B5FourierLocalization

noncomputable section
namespace Shifts
open Filter MeasureTheory
open scoped InnerProductSpace

/-- The a.e. circle multiplier formula extends to all integer powers. -/
theorem b5_circle_zpow_ae
    (Z : B6CircleL2 ≃ₗᵢ[ℂ] B6CircleL2)
    (hZ : ∀ g : B6CircleL2, Z g =ᵐ[circleHaar] fun y => circleCoord y • g y)
    (n : ℤ) (g : B6CircleL2) :
    ((Z ^ n) g : UnitAddCircle → B6CountableFibre) =ᵐ[circleHaar]
      fun y => fourier (T := (1 : ℝ)) n y • g y := by
  have hZ_inv (v : B6CircleL2) :
      Z.symm v =ᵐ[circleHaar] fun y => (circleCoord y)⁻¹ • v y := by
    filter_upwards [hZ (Z.symm v)] with y hy
    rw [LinearIsometryEquiv.apply_symm_apply] at hy
    have hne : circleCoord y ≠ 0 := norm_ne_zero_iff.mp (by simp [circleCoord_norm])
    change Z.symm v y = (circleCoord y)⁻¹ • v y
    rw [hy, smul_smul, inv_mul_cancel₀ hne, one_smul]
  have H (k : ℤ) : ((Z ^ k) g : UnitAddCircle → B6CountableFibre) =ᵐ[circleHaar]
      fun y => circleCoord y ^ k • g y := by
    induction k using Int.induction_on with
    | hz =>
      rw [zpow_zero]
      exact .of_forall (fun y => by change g y = circleCoord y ^ (0 : ℤ) • g y; rw [zpow_zero, one_smul])
    | hp k ih =>
      rw [add_comm, zpow_add, zpow_one, LinearIsometryEquiv.coe_mul, Function.comp_apply]
      filter_upwards [hZ ((Z ^ (k : ℤ)) g), ih] with y hy hk
      change Z ((Z ^ (k : ℤ)) g) y = circleCoord y ^ (1 + (k : ℤ)) • g y
      have hne : circleCoord y ≠ 0 := norm_ne_zero_iff.mp (by simp [circleCoord_norm])
      rw [hy, hk, smul_smul, zpow_add₀ hne, zpow_one]
    | hn k ih =>
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg, zpow_one,
        LinearIsometryEquiv.coe_mul, Function.comp_apply, LinearIsometryEquiv.coe_inv]
      filter_upwards [hZ_inv ((Z ^ (-(k : ℤ))) g), ih] with y hy hk
      change Z.symm ((Z ^ (-(k : ℤ))) g) y =
        circleCoord y ^ (-(1 : ℤ) + -(k : ℤ)) • g y
      have hne : circleCoord y ≠ 0 := norm_ne_zero_iff.mp (by simp [circleCoord_norm])
      rw [hy, hk, smul_smul, zpow_add₀ hne, zpow_neg_one]
  exact (H n).trans (.of_forall fun y =>
    congrArg (fun c : ℂ => c • g y) (phaseFourier_zpow n y).symm)

/-- Commuting with a unitary gives commutation with positive and negative powers. -/
theorem b5_commutes_zpow (Z : B6CircleL2 ≃ₗᵢ[ℂ] B6CircleL2)
    (C : B6CircleL2 →L[ℂ] B6CircleL2) (h : ∀ g, C (Z g) = Z (C g))
    (n : ℤ) (g : B6CircleL2) : C ((Z ^ n) g) = (Z ^ n) (C g) := by
  have h_inv (v : B6CircleL2) : C (Z.symm v) = Z.symm (C v) := by
    apply Z.injective
    rw [← h, Z.apply_symm_apply, Z.apply_symm_apply]
  induction n using Int.induction_on with
  | hz => simp
  | hp k ih =>
    rw [add_comm, zpow_add, zpow_one, LinearIsometryEquiv.coe_mul, Function.comp_apply]
    change C (Z ((Z ^ (k : ℤ)) g)) = Z ((Z ^ (k : ℤ)) (C g))
    exact (h _).trans (congrArg Z ih)
  | hn k ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg, zpow_one,
      LinearIsometryEquiv.coe_mul, Function.comp_apply, LinearIsometryEquiv.coe_inv]
    change C (Z.symm ((Z ^ (-(k : ℤ))) g)) = Z.symm ((Z ^ (-(k : ℤ))) (C g))
    exact (h_inv _).trans (congrArg Z.symm ih)

theorem b5_ae_adjoint_pairing_of_circle_commute
    (Z : B6CircleL2 ≃ₗᵢ[ℂ] B6CircleL2)
    (hZ : ∀ g : B6CircleL2, Z g =ᵐ[circleHaar] fun y => circleCoord y • g y)
    (C : B6CircleL2 →L[ℂ] B6CircleL2) (h : ∀ g, C (Z g) = Z (C g))
    (f g : B6CircleL2) : ∀ᵐ y ∂circleHaar,
    ⟪f y, C g y⟫_ℂ = ⟪(ContinuousLinearMap.adjoint C f) y, g y⟫_ℂ :=
  b5_ae_adjoint_pairing_of_moments Z (b5_circle_zpow_ae Z hZ) C (b5_commutes_zpow Z C h) f g

theorem b5_commutes_measurable_indicator
    (Z : B6CircleL2 ≃ₗᵢ[ℂ] B6CircleL2)
    (hZ : ∀ g : B6CircleL2, Z g =ᵐ[circleHaar] fun y => circleCoord y • g y)
    (C : B6CircleL2 →L[ℂ] B6CircleL2) (h : ∀ g, C (Z g) = Z (C g))
    {s : Set UnitAddCircle} (hs : MeasurableSet s) (g : B6CircleL2) :
    C (b5_restrictL2 hs g) = b5_restrictL2 hs (C g) := by
  exact b5_commutes_indicator_of_pairing C
    (b5_ae_adjoint_pairing_of_moments Z (b5_circle_zpow_ae Z hZ) C (b5_commutes_zpow Z C h)) hs g

end Shifts
