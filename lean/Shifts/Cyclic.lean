import Shifts.Basic

/-! Scalar commutant of a simple bilateral shift and a separating family of
weighted rotations. This argument avoids measurable fields of projections. -/
noncomputable section
namespace Shifts
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Fourier reconstruction in the integer translates of one wandering vector. -/
def FourierGenerator (S : E ≃ₗᵢ[ℂ] E) (e : E) : Prop :=
  ∀ x : E, HasSum (fun k : ℤ => ⟪(S ^ k) e, x⟫_ℂ • (S ^ k) e) x

/-- The same expansion holds with a different origin, after a weighted rotation.
No continuity or differentiability of its weight is required. -/
theorem FourierGenerator.rotate {S : E ≃ₗᵢ[ℂ] E} {e : E} (he : FourierGenerator S e)
    (U : E ≃ₗᵢ[ℂ] E) (a : ℤ → ℂ) (ha : ∀ k, ‖a k‖ = 1)
    (hu : ∀ k : ℤ, ∀ x : E, U ((S ^ k) x) = a k • (S ^ k) (U x)) :
    FourierGenerator S (U e) := by
  intro x
  have h : HasSum (fun k : ℤ => U (⟪(S ^ k) e, U.symm x⟫_ℂ • (S ^ k) e)) (U (U.symm x)) :=
    U.toContinuousLinearEquiv.toContinuousLinearMap.hasSum (he (U.symm x))
  rw [U.apply_symm_apply] at h
  refine h.congr_fun ?_
  intro k
  rw [map_smul, ← U.inner_map_eq_flip, hu, inner_smul_left, smul_smul,
      mul_right_comm, RCLike.conj_mul, ha]
  simp

theorem commute_integer {S : E ≃ₗᵢ[ℂ] E} {B : E →L[ℂ] E}
    (h : ∀ x, B (S x) = S (B x)) (i : ℤ) (x : E) :
    B ((S ^ i) x) = (S ^ i) (B x) := by
  have hinv : ∀ y, B (S.symm y) = S.symm (B y) := by
    intro y
    apply S.injective
    rw [← h, S.apply_symm_apply, S.apply_symm_apply]
  induction i using Int.induction_on with
  | hz => simp
  | hp n ih =>
    rw [add_comm, zpow_add, zpow_one, LinearIsometryEquiv.coe_mul, Function.comp_apply,
        Function.comp_apply, h, ih]
  | hn n ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg, zpow_one,
        LinearIsometryEquiv.coe_mul, LinearIsometryEquiv.coe_inv,
        Function.comp_apply, Function.comp_apply, hinv, ih]

/-- A Fourier coefficient of a shift-commuting operator does not depend on
the particular Fourier generator. Reindex a single convergent series. -/
theorem coefficient_independent {S : E ≃ₗᵢ[ℂ] E} {e f : E} (he : FourierGenerator S e)
    (hf : FourierGenerator S f) (B : E →L[ℂ] E) (hB : ∀ x, B (S x) = S (B x)) (i : ℤ) :
    ⟪(S ^ i) e, B e⟫_ℂ = ⟪(S ^ i) f, B f⟫_ℂ := by
  have hl := (innerSL ℂ ((S ^ i) e)).hasSum (B.hasSum (hf e))
  have hr := (innerSL ℂ ((S ^ i) f)).hasSum (he (B f))
  let r : ℤ ≃ ℤ := { toFun := fun j => i - j, invFun := fun j => i - j,
                      left_inv := fun j => sub_sub_cancel i j,
                      right_inv := fun j => sub_sub_cancel i j }
  refine hl.unique ((r.hasSum_iff.mpr hr).congr_fun ?_)
  intro j
  change ⟪(S ^ i) e, B (⟪(S ^ j) f, e⟫_ℂ • (S ^ j) f)⟫_ℂ =
    ⟪(S ^ i) f, ⟪(S ^ (i-j)) e, B f⟫_ℂ • (S ^ (i-j)) e⟫_ℂ
  rw [map_smul, inner_smul_right, inner_smul_right, commute_integer hB, mul_comm]
  have hl' : ⟪(S ^ i) e, (S ^ j) (B f)⟫_ℂ = ⟪(S ^ (i-j)) e, B f⟫_ℂ := by
    have hh : (S ^ j) ((S ^ (i-j)) e) = (S ^ i) e := by
      change (S ^ j * S ^ (i-j)) e = _
      rw [← zpow_add, add_sub_cancel]
    rw [← (S ^ j).inner_map_map ((S ^ (i-j)) e) (B f), hh]
  have hr' : ⟪(S ^ i) f, (S ^ (i-j)) e⟫_ℂ = ⟪(S ^ j) f, e⟫_ℂ := by
    have hh : (S ^ (i-j)) ((S ^ j) f) = (S ^ i) f := by
      change (S ^ (i-j) * S ^ j) f = _
      rw [← zpow_add, sub_add_cancel]
    rw [← (S ^ (i-j)).inner_map_map ((S ^ j) f) e, hh]
  rw [hl', hr']

/-- Distinct rotations separate every nonzero Fourier index. -/
theorem commutant_scalar {S : E ≃ₗᵢ[ℂ] E} {e : E} (he : FourierGenerator S e)
    (U : ℕ → E ≃ₗᵢ[ℂ] E) (a : ℕ → ℤ → ℂ) (ha : ∀ j k, ‖a j k‖ = 1)
    (hsep : ∀ k : ℤ, k ≠ 0 → ∃ j, a j k ≠ 1)
    (hu : ∀ j (k : ℤ) x, U j ((S ^ k) x) = a j k • (S ^ k) (U j x))
    (B : E →L[ℂ] E) (hB : ∀ x, B (S x) = S (B x))
    (hU : ∀ j x, B (U j x) = U j (B x)) : ∃ c : ℂ, ∀ x, B x = c • x := by
  have vanish (k : ℤ) (hk : k ≠ 0) : ⟪(S ^ k) e, B e⟫_ℂ = 0 := by
    obtain ⟨j, hj⟩ := hsep k hk
    have h := coefficient_independent he (he.rotate (U j) (a j) (ha j) (hu j)) B hB k
    have h' := (U j).inner_map_map ((S ^ k) e) (B e)
    rw [hu, ← hU, inner_smul_left, ← h] at h'
    have hne : (starRingEnd ℂ) (a j k) ≠ 1 := by
      intro hh
      apply hj
      simpa using congrArg (starRingEnd ℂ) hh
    by_contra hn
    exact hne (mul_right_cancel₀ hn (h'.trans (one_mul _).symm))
  let c := ⟪e, B e⟫_ℂ
  have hBe : B e = c • e := by
    have hs := he (B e)
    have ht := hasSum_single (f := fun k : ℤ => ⟪(S ^ k) e, B e⟫_ℂ • (S ^ k) e) 0
      (fun k hk => by simp only [vanish k hk, zero_smul])
    simpa [c] using hs.unique ht
  refine ⟨c, fun x => ?_⟩
  refine (B.hasSum (he x)).unique (((he x).const_smul c).congr_fun ?_)
  intro k
  rw [map_smul, commute_integer hB, hBe, map_smul, smul_comm]

end Shifts
