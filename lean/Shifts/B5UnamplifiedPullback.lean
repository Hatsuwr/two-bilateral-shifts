import Shifts.B5FrameFourierPullback

noncomputable section
namespace Shifts
open MeasureTheory
open scoped InnerProductSpace

def b5_insertAmp {r : ℕ} (a : Fin r) (x : PhaseL2) : B6Amp r :=
  (WithLp.equiv 2 (Fin r → PhaseL2)).symm (Pi.single a x)

@[simp] theorem b5_insertAmp_apply {r : ℕ} (a i : Fin r) (x : PhaseL2) :
    b5_insertAmp a x i = if i = a then x else 0 := by
  change (Pi.single a x : Fin r → PhaseL2) i = if i = a then x else 0
  exact Pi.single_apply a x i

theorem b5_insertAmp_coordProjection {r : ℕ} (a : Fin r) (x : B6Amp r) :
    b5_insertAmp a (x a) = b6_coordProjection a x := by
  apply (WithLp.equiv 2 (Fin r → PhaseL2)).injective
  funext i
  change b5_insertAmp a (x a) i = b6_coordProjection a x i
  rw [b5_insertAmp_apply,b6_coordProjection_apply]

theorem b5_insertAmp_inner {r : ℕ} (a : Fin r) (x y : PhaseL2) :
    ⟪b5_insertAmp a x,b5_insertAmp a y⟫_ℂ = ⟪x,y⟫_ℂ := by
  rw [PiLp.inner_apply,Finset.sum_eq_single a]
  · simp only [b5_insertAmp_apply,if_pos rfl,if_true]
  · intro j _ hj
    rw [b5_insertAmp_apply,if_neg hj,inner_zero_left]
  · intro h
    exact False.elim (h (Finset.mem_univ a))

theorem b5_insertAmp_amp {r : ℕ} (a : Fin r) (T : PhaseL2 ≃ₗᵢ[ℂ] PhaseL2) (x : PhaseL2) :
    b5_insertAmp a (T x) = ampShift T r (b5_insertAmp a x) := by
  apply (WithLp.equiv 2 (Fin r → PhaseL2)).injective
  funext i
  change b5_insertAmp a (T x) i = T (b5_insertAmp a x i)
  by_cases h : i = a <;> simp [b5_insertAmp_apply,h]

/-- A measurable frame for the actual transported coordinate summand
returns an infinite-multiplicity bilateral shift on the original space. -/
theorem b5_unamplified_of_frame {r : ℕ} (a : Fin r) (T : PhaseL2 ≃ₗᵢ[ℂ] PhaseL2)
    (U : B6Amp r ≃ₗᵢ[ℂ] B6CircleL2)
    (hU : ∀ x, U (ampShift T r x) =ᵐ[circleHaar] fun y => circleCoord y • U x y)
    {F : B5FieldSplit (b6_circleSplit_of_model a U hU)}
    (W : B5MeasurableFrame F) : InfiniteShift T := by
  let M := b6_circleSplit_of_model a U hU
  let J (x : PhaseL2) := U (b5_insertAmp a x)
  have hJinner (x y : PhaseL2) : ⟪J x,J y⟫_ℂ = ⟪x,y⟫_ℂ :=
    (U.inner_map_map _ _).trans (b5_insertAmp_inner a x y)
  have hJinj : Function.Injective J := by
    intro x y h
    have hh := congrArg (fun z : B6Amp r => z a) (U.injective h)
    change b5_insertAmp a x a = b5_insertAmp a y a at hh
    simpa only [b5_insertAmp_apply,if_pos rfl,if_true] using hh
  have hJ (x : PhaseL2) : J (T x) = M.Z (J x) := by
    change U (b5_insertAmp a (T x)) = U (ampShift T r (U.symm (U (b5_insertAmp a x))))
    rw [U.symm_apply_apply,b5_insertAmp_amp]
  have hJi (x : PhaseL2) : J (T.symm x) = M.Z.symm (J x) := by
    apply M.Z.injective
    rw [← hJ, T.apply_symm_apply, M.Z.apply_symm_apply]
  have hJp (k : ℤ) (x : PhaseL2) : J ((T ^ k) x) = (M.Z ^ k) (J x) := by
    induction k using Int.induction_on with
    | hz => simp only [zpow_zero]; rfl
    | hp k ih =>
      rw [add_comm,zpow_add,zpow_one,zpow_add,zpow_one,
        LinearIsometryEquiv.coe_mul,Function.comp_apply,LinearIsometryEquiv.coe_mul,Function.comp_apply]
      change J (T ((T ^ (k : ℤ)) x)) = M.Z ((M.Z ^ (k : ℤ)) (J x))
      exact (hJ _).trans (congrArg M.Z ih)
    | hn k ih =>
      rw [sub_eq_add_neg,add_comm,zpow_add,zpow_neg_one,zpow_add,zpow_neg_one]
      change J (T.symm ((T ^ (-(k : ℤ))) x)) = M.Z.symm ((M.Z ^ (-(k : ℤ))) (J x))
      exact (hJi _).trans (congrArg M.Z.symm ih)
  have hP (x : PhaseL2) : M.P a (J x) = J x := by
    change U (b6_coordProjection a (U.symm (U (b5_insertAmp a x)))) = U (b5_insertAmp a x)
    rw [U.symm_apply_apply, ← b5_insertAmp_coordProjection, b5_insertAmp_apply,if_pos rfl]
  let u (j : ℕ) := U.symm (W.w j) a
  have hu (j : ℕ) : J (u j) = W.w j := by
    have hw := W.fixed j
    change U (b6_coordProjection a (U.symm (W.w j))) = W.w j at hw
    change U (b5_insertAmp a (U.symm (W.w j) a)) = W.w j
    rw [b5_insertAmp_coordProjection]
    exact hw
  refine B5.Replay.infiniteShift_of_orthonormal_bilateral T u ?_ ?_ ?_
  · intro j
    have hh := b5_frame_orbit_inner W 0 0 j j
    simp only [zpow_zero, and_self, if_pos rfl] at hh
    change ⟪W.w j,W.w j⟫_ℂ = 1 at hh
    have hsq : ‖u j‖ ^ 2 = 1 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← hJinner, hu, hh]
      rfl
    nlinarith [norm_nonneg (u j)]
  · intro i j m n h
    rw [← hJinner,hJp,hJp,hu,hu,b5_frame_orbit_inner]
    exact if_neg (by rintro ⟨h1,h2⟩; exact h.elim (fun hn => hn h1) (fun hn => hn h2))
  · intro x hx
    apply hJinj
    have hx' := b5_frame_orbit_total W (J x) (hP x) (fun j n => by
      rw [← hu j, ← hJp, hJinner]
      exact hx j n)
    have h0 : J 0 = 0 := by
      change U (b5_insertAmp a 0) = 0
      have hz : b5_insertAmp a (0 : PhaseL2) = 0 := by
        apply (WithLp.equiv 2 (Fin r → PhaseL2)).injective
        funext i
        change b5_insertAmp a 0 i = 0
        simp
      rw [hz,map_zero]
    rw [hx',h0]

end Shifts
