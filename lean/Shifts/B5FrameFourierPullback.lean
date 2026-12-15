import Shifts.B5ProjectionRange

noncomputable section
namespace Shifts
open Set Filter MeasureTheory
open scoped InnerProductSpace

/-- Desired output of measurable Gram–Schmidt, stored directly as L²
columns. The final totality condition is confined to the projected fibre. -/
structure B5MeasurableFrame {r : ℕ} {a₀ : Fin r} {M : B6CircleSplit r a₀}
    (F : B5FieldSplit M) where
  w : ℕ → B6CircleL2
  gram : ∀ᵐ y ∂circleHaar, Orthonormal ℂ (fun j => w j y)
  fixed : ∀ j, M.P a₀ (w j) = w j
  total : ∀ᵐ y ∂circleHaar, ∀ v : B6CountableFibre,
    F.P a₀ y v = v → (∀ j, ⟪w j y,v⟫_ℂ = 0) → v = 0

/-- All integer Fourier monomials have the expected Haar mean. -/
theorem b5_circle_fourier_mean (n : ℤ) :
    (∫ y, fourier (T := (1 : ℝ)) n y ∂circleHaar) = if n = 0 then 1 else 0 := by
  have h := orthonormal_iff_ite.mp (orthonormal_fourier (T := (1 : ℝ))) 0 n
  change ⟪fourierLp 2 0, fourierLp 2 n⟫_ℂ = if (0 : ℤ) = n then 1 else 0 at h
  rw [show ⟪fourierLp 2 0, fourierLp 2 n⟫_ℂ =
    ∫ y, fourier (T := (1 : ℝ)) n y * (starRingEnd ℂ) (fourier (T := (1 : ℝ)) 0 y) ∂circleHaar
    from ContinuousMap.inner_toLp circleHaar (fourier 0) (fourier n)] at h
  have h0 : ∀ y : UnitAddCircle, (starRingEnd ℂ) (fourier (T := (1 : ℝ)) 0 y) = 1 := by
    intro y
    rw [fourier_zero, map_one]
  simpa only [h0, mul_one, eq_comm] using h

/-- Any pointwise orthonormal frame has orthonormal circle translates
under the bilateral multiplier, independent of measurable selection. -/
theorem b5_frame_orbit_inner {r : ℕ} {a₀ : Fin r} {M : B6CircleSplit r a₀}
    {F : B5FieldSplit M} (W : B5MeasurableFrame F) (m n : ℤ) (i j : ℕ) :
    ⟪(M.Z ^ m) (W.w i),(M.Z ^ n) (W.w j)⟫_ℂ =
      if i = j ∧ m = n then 1 else 0 := by
  have hpow (x : B6CircleL2) : (M.Z ^ n) x = (M.Z ^ m) ((M.Z ^ (n-m)) x) := by
    have hmn : m + (n-m) = n := by omega
    change (M.Z ^ n) x = (M.Z ^ m * M.Z ^ (n-m)) x
    rw [← zpow_add,hmn]
  rw [hpow, LinearIsometryEquiv.inner_map_map, ← b5_inner_fourier_moment M.Z
    (b5_circle_zpow_ae M.Z M.z_apply)]
  have hgram : ∀ᵐ y ∂circleHaar, ⟪W.w i y,W.w j y⟫_ℂ = if i = j then 1 else 0 :=
    W.gram.mono (fun _ h => orthonormal_iff_ite.mp h i j)
  have heq : (∫ y, fourier (T := (1 : ℝ)) (n-m) y * ⟪W.w i y,W.w j y⟫_ℂ ∂circleHaar) =
      ∫ y, fourier (T := (1 : ℝ)) (n-m) y * (if i = j then 1 else 0) ∂circleHaar := by
    apply integral_congr_ae
    filter_upwards [hgram] with y hy
    rw [hy]
  rw [heq, integral_mul_const, b5_circle_fourier_mean]
  by_cases h : i = j <;> by_cases h' : m = n <;> simp [h,h',sub_eq_zero,Ne.symm]

/-- Fourier separation upgrades fibrewise totality to totality for
the actual transported L² summand. -/
theorem b5_frame_orbit_total {r : ℕ} {a₀ : Fin r} {M : B6CircleSplit r a₀}
    {F : B5FieldSplit M} (W : B5MeasurableFrame F) (g : B6CircleL2)
    (hg : M.P a₀ g = g)
    (horth : ∀ j : ℕ, ∀ n : ℤ, ⟪(M.Z ^ n) (W.w j),g⟫_ℂ = 0) : g = 0 := by
  have h (j : ℕ) : ∀ᵐ y ∂circleHaar, ⟪W.w j y,g y⟫_ℂ = 0 := by
    apply B4.ae_zero_of_fourier_tests circleHaar _ (L2.integrable_inner (W.w j) g)
    intro n
    rw [b5_inner_fourier_moment M.Z (b5_circle_zpow_ae M.Z M.z_apply)]
    rw [← LinearIsometryEquiv.inner_map_map (M.Z ^ (-n))]
    have he : (M.Z ^ (-n)) ((M.Z ^ n) g) = g := by
      change (M.Z ^ (-n) * M.Z ^ n) g = g
      rw [← zpow_add, neg_add_cancel, zpow_zero]
      rfl
    rw [he]
    exact horth j (-n)
  have hf := F.p_apply a₀ g
  rw [hg] at hf
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr h,W.total,hf,Lp.coeFn_zero B6CountableFibre 2 circleHaar]
    with y hy htot hfix h0
  rw [h0]
  exact htot _ hfix.symm hy

end Shifts
