import Shifts.PhaseActualRawOrder

noncomputable section
namespace Shifts

theorem phase_zpow_covariance {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (S U : E ≃ₗᵢ[ℂ] E) {w : ℂ} (hw : w ≠ 0)
    (h : ∀ f, U (S f) = w • S (U f)) (n : ℤ) (f : E) :
    U ((S^n) f) = w^n • (S^n) (U f) := by
  have hi (g : E) : U (S.symm g) = w⁻¹ • S.symm (U g) := by
    have hh := h (S.symm g)
    rw [S.apply_symm_apply] at hh
    have hc := congrArg S.symm hh
    rw [map_smul, S.symm_apply_apply] at hc
    rw [hc, smul_smul, inv_mul_cancel₀ hw, one_smul]
  induction n using Int.induction_on generalizing f with
  | hz => simp
  | hp n ih =>
    simp only [zpow_add, zpow_one]
    change U ((S^(n : ℤ)) (S f)) = (w^(n : ℤ) * w) • (S^(n : ℤ)) (S (U f))
    rw [ih, h, map_smul, smul_smul]
  | hn n ih =>
    rw [sub_eq_add_neg, zpow_add S, zpow_add₀ hw]
    simp only [zpow_neg_one]
    change U ((S^(-(n : ℤ))) (S.symm f)) =
      (w^(-(n : ℤ)) * w⁻¹) • (S^(-(n : ℤ))) (S.symm (U f))
    rw [ih, hi, map_smul, smul_smul]

end Shifts
