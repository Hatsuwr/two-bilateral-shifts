import Shifts.B5FrameFourierPullback
import Shifts.PhaseB4ConstantFibreIntertwiner

noncomputable section
namespace Shifts
open Set Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

/-- The a.e. circle multiplier formula extends to all integer powers. -/
theorem phaseB4_scalar_zpow_ae
    (Z : PhaseL2 ≃ₗᵢ[ℂ] PhaseL2)
    (hZ : ∀ g : PhaseL2, Z g =ᵐ[circleHaar] fun y => circleCoord y • g y)
    (n : ℤ) (g : PhaseL2) :
    ((Z ^ n) g : UnitAddCircle → ℂ) =ᵐ[circleHaar]
      fun y => fourier (T := (1 : ℝ)) n y • g y := by
  have hZ_inv (v : PhaseL2) :
      Z.symm v =ᵐ[circleHaar] fun y => (circleCoord y)⁻¹ • v y := by
    filter_upwards [hZ (Z.symm v)] with y hy
    rw [LinearIsometryEquiv.apply_symm_apply] at hy
    have hne : circleCoord y ≠ 0 := norm_ne_zero_iff.mp (by simp [circleCoord_norm])
    change Z.symm v y = (circleCoord y)⁻¹ • v y
    rw [hy, smul_smul, inv_mul_cancel₀ hne, one_smul]
  have H (k : ℤ) : ((Z ^ k) g : UnitAddCircle → ℂ) =ᵐ[circleHaar]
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

theorem phaseB4_scalar_fourier_power (n : ℤ) (g : PhaseL2) :
    ((phaseCircleS ^ n) g : UnitAddCircle → ℂ) =ᵐ[circleHaar]
      fun y => fourier (T := (1 : ℝ)) n y • g y :=
  phaseB4_scalar_zpow_ae phaseCircleS (fun f => circleFourierUnitary_ae f) n g

/-- Finite-coordinate orbit Gram expansion in the scalar L² model. -/
theorem phaseB4_finite_gram_moment {s : ℕ}
    (f g : PhaseHilbertFamily (Fin s)) (n : ℤ) :
    (∫ y, fourier (T := (1 : ℝ)) n y *
      (∑ j : Fin s, conj (f j y) * g j y) ∂circleHaar) =
      ⟪f, (ampShift phaseCircleS s ^ n) g⟫_ℂ := by
  have hinner (j : Fin s) :
      (∫ y, fourier (T := (1 : ℝ)) n y * (conj (f j y) * g j y) ∂circleHaar) =
        ⟪f j,(phaseCircleS ^ n) (g j)⟫_ℂ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [phaseB4_scalar_fourier_power n (g j)] with y hy
    rw [hy, inner_smul_right, RCLike.inner_apply']
  have hint (j : Fin s) :
      Integrable (fun y => fourier (T := (1 : ℝ)) n y * (conj (f j y) * g j y)) circleHaar := by
    have hi := L2.integrable_inner (𝕜 := ℂ) (f j) (g j)
    simp only [RCLike.inner_apply'] at hi
    exact hi.bdd_mul' (fourier n).continuous.aestronglyMeasurable
      (.of_forall fun y => by simpa only [fourier_norm] using (fourier n).norm_coe_le_norm y)
  rw [PiLp.inner_apply]
  simp_rw [ampShift_zpow_apply, Finset.mul_sum]
  rw [integral_finset_sum _ (fun j _ => hint j)]
  exact Finset.sum_congr rfl (fun j _ => hinner j)

set_option maxHeartbeats 1200000 in
theorem phaseB4_finite_gram_of_orbit {s t : ℕ}
    (u : Fin t → PhaseHilbertFamily (Fin s))
    (hu : Orthonormal ℂ (fun p : ℤ × Fin t => (ampShift phaseCircleS s ^ p.1) (u p.2))) :
    ∀ᵐ y ∂circleHaar, ∀ i j : Fin t,
      (∑ l : Fin s, conj (u i l y) * u j l y) = if i = j then 1 else 0 := by
  classical
  have h (i j : Fin t) : ∀ᵐ y ∂circleHaar,
      (∑ l : Fin s, conj (u i l y) * u j l y) = if i = j then 1 else 0 := by
    let c : ℂ := if i = j then 1 else 0
    let G (y : UnitAddCircle) := ∑ l : Fin s, conj (u i l y) * u j l y
    have hG : Integrable G circleHaar := by
      apply integrable_finset_sum
      intro l _
      simpa only [RCLike.inner_apply'] using L2.integrable_inner (𝕜 := ℂ) (u i l) (u j l)
    have hd : Integrable (fun y => G y - c) circleHaar := hG.sub (integrable_const c)
    have hm (n : ℤ) : (∫ y, fourier (T := (1 : ℝ)) n y * (G y-c) ∂circleHaar) = 0 := by
      let χ := fourier (T := (1 : ℝ)) n
      have hχ (q : UnitAddCircle → ℂ) (hq : Integrable q circleHaar) :
          Integrable (fun y => χ y * q y) circleHaar :=
        hq.bdd_mul' χ.continuous.aestronglyMeasurable
          (.of_forall fun y => by simpa only [χ,fourier_norm] using χ.norm_coe_le_norm y)
      simp only [mul_sub]
      rw [integral_sub (hχ G hG) (hχ (fun _ => c) (integrable_const c)),
        integral_mul_const,b5_circle_fourier_mean]
      change (∫ y, fourier (T := (1 : ℝ)) n y *
        (∑ l : Fin s, conj (u i l y) * u j l y) ∂circleHaar) - _ = 0
      rw [phaseB4_finite_gram_moment]
      have ho := orthonormal_iff_ite.mp hu (0,i) (n,j)
      change ⟪(ampShift phaseCircleS s ^ (0 : ℤ)) (u i),(ampShift phaseCircleS s ^ n) (u j)⟫_ℂ =
        if (0,i) = (n,j) then 1 else 0 at ho
      simp only [zpow_zero] at ho
      change ⟪u i,(ampShift phaseCircleS s ^ n) (u j)⟫_ℂ = _ at ho
      rw [ho]
      by_cases h0 : n = 0 <;> by_cases hij : i = j <;> simp [h0,hij,c,eq_comm]
    filter_upwards [B4.ae_zero_of_fourier_tests circleHaar _ hd hm] with y hy
    exact sub_eq_zero.mp hy
  exact ae_all_iff.mpr (fun i => ae_all_iff.mpr (h i))

end Shifts

noncomputable section
namespace Shifts
open Set
open scoped InnerProductSpace

/-- Convert lifted wandering columns into exactly the B4 frame record.
No pointwise Gram premise or equality of column count and fibre width
is assumed: both are consequences of the lifted bilateral orbit. -/
theorem phaseB4_ready_of_lifted_wandering_orbit {n s t : ℕ}
    (M : Submodule ℂ (Fin n → PhaseL2))
    (K : PhaseHilbertFamily (Fin s) →ₗᵢ[ℂ] PhaseHilbertFamily (Fin n))
    (C : Matrix (Fin n) (Fin s) ℂ)
    (hK : ∀ f i, K f i = ∑ j, C i j • f j)
    (w : Fin t → PhaseHilbertFamily (Fin n))
    (u : Fin t → PhaseHilbertFamily (Fin s)) (hu : ∀ j, K (u j) = w j)
    (hmem : ∀ j, w j ∈ Wold.wander (ampShift phaseCircleS n) (hilbertCopy M))
    (hw : Orthonormal ℂ (fun p : ℤ × Fin t => (ampShift phaseCircleS n ^ p.1) (w p.2)))
    (hd : LinearMap.range K.toLinearMap ≤ (Submodule.span ℂ
      (range (fun p : ℤ × Fin t => (ampShift phaseCircleS n ^ p.1) (w p.2)))).topologicalClosure) :
    Nonempty (PhaseReadySquareFrame M t) := by
  have hst := phaseConstantFibre_square_count K C hK w u hu hw hd
  subst t
  have huOrtho := phaseConstantFibre_orbit_orthonormal K C hK w u hu hw
  refine ⟨phaseReadySquareFrame_of_columns M K C hK u ?_ (phaseB4_finite_gram_of_orbit u huOrtho)⟩
  intro j
  rw [hu j]
  exact ⟨hmem j, by simpa using hw.norm_eq_one (0,j)⟩

end Shifts
