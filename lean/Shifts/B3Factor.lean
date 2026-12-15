import Shifts.B3Correction

/-! The two correctable modes of one disk factor for an order of at least three. -/
noncomputable section
namespace Shifts.B3
open Filter Set
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {S U V W X : E ≃ₗᵢ[ℂ] E} {e : E} {q d D : ℕ} {c t ω : ℂ}


theorem coeff_zero (t : ℂ) (n : ℕ) (H L : E →L[ℂ] E)
    (h : (1 - t ^ (n+3) • H) * L = 1) :
    (1 - t ^ (n+3) • H) * blaschkeCoeff t (n+2) H L 0 =
      t • (1 - t ^ (n+1) • H) := by
  rw [blaschkeCoeff, mul_sub, mul_smul_comm, mul_one, mul_smul_comm, ← mul_assoc,
    h, one_mul, smul_sub, smul_smul, sub_sub, ← add_smul, smul_sub, smul_smul]
  congr 2
  ring

theorem coeff_one (t : ℂ) (n : ℕ) (H L : E →L[ℂ] E)
    (h : (1 - t ^ (n+3) • H) * L = 1) :
    (1 - t ^ (n+3) • H) * blaschkeCoeff t (n+2) H L 1 =
      (-(1 - t ^ 2)) • (1 : E →L[ℂ] E) := by
  rw [blaschkeCoeff, pow_zero, mul_one, mul_smul_comm, h]

theorem corrected_factor [CompleteSpace E]
    (hq : 3 ≤ q) (ho : orderOf ω = q) (hc : op U * op S = ω • (op S * op U))
    (hp : ∀ x, (U ^ q) x = c • (S ^ d) x) (ht : ‖t‖ < 1) (ht0 : t ≠ 0)
    (hv : op V * (1 - t • op U) = t • (1 : E →L[ℂ] E) - op U) :
    Good S V q 1 ∧ Good S V q (op U) := by
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 3 := ⟨q-3, by omega⟩
  let H := op U ^ (n+3)
  have hm : H ∈ poly S := by
    unfold H
    rw [period_op hp]
    exact (poly S).smul_mem ((poly S).pow_mem (generator S) _) _
  have hs (a : ℕ) (ha : 0 < a) : ‖t ^ a • H‖ < 1 := by
    unfold H
    rw [← op_pow]
    exact strict _ (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) ht ha.ne')
  obtain ⟨M, _, hM, hM'⟩ := denominator (generator U) (strict U ht)
  obtain ⟨L, _, hL, hL'⟩ := denominator hm (hs (n+3) (by omega))
  obtain ⟨K, hk, hK, _⟩ := denominator hm (hs (n+1) (by omega))
  have hm' : 1 - t ^ (n+3) • H ∈ poly S :=
    (poly S).sub_mem (poly S).one_mem ((poly S).smul_mem hm _)
  have hcomp (j : ℕ) (hj : j < n+3) : IsRotationComponent (op S) (n+3) (op V)
      (ω ^ j) (blaschkeCoeff t (n+2) H L j * op U ^ j) := by
    rw [disk_left hv hM hM']
    exact IsRotationComponent.blaschke t (n+2) ho hc hM hM' hL hL' hj
  constructor
  · refine ⟨_, _, t⁻¹ • (K * (1 - t ^ (n+3) • H)), hcomp 0 (by omega),
      (poly S).smul_mem ((poly S).mul_mem hk hm') _, ?_⟩
    rw [pow_zero, mul_one, smul_mul_assoc, mul_assoc, coeff_zero t n H L hL',
      mul_smul_comm, hK, inv_smul_smul₀ ht0]
  · have hne : -(1 - t ^ 2) ≠ 0 := by
      apply neg_ne_zero.mpr
      apply sub_ne_zero.mpr
      intro hh
      have hl : ‖t ^ 2‖ < 1 := by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) ht (by decide)
      rw [← hh, norm_one] at hl
      exact lt_irrefl _ hl
    refine ⟨_, _, (-(1 - t ^ 2))⁻¹ • (1 - t ^ (n+3) • H), hcomp 1 (by omega),
      (poly S).smul_mem hm' _, ?_⟩
    rw [pow_one, ← mul_assoc, smul_mul_assoc, coeff_one t n H L hL', inv_smul_smul₀ hne,
      one_mul]

end Shifts.B3
