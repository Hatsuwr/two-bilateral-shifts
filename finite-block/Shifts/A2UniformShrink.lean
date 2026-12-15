import Shifts.A2JointNilpotentFlag
import Shifts.FlintA2FlagBound

namespace Shifts.A2JointFlag
open scoped BigOperators

/-- One similarity simultaneously shrinks every endomorphism of the finite
jointly nilpotent family. The target factor may be arbitrarily small and positive. -/
theorem exists_uniform_family_shrink {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (S : Set (Module.End ℂ H)) (N : ℕ) (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (h : ∀ w : List (Module.End ℂ H), w.length = N →
      (∀ A ∈ w, A ∈ S) → w.prod = 0) :
    ∃ D Dinv : H →L[ℂ] H, D * Dinv = 1 ∧ Dinv * D = 1 ∧
      ∀ A : H →L[ℂ] H, A.toLinearMap ∈ S → ‖D * A * Dinv‖ ≤ γ * ‖A‖ := by
  obtain ⟨P, hP, hI, hprod, hzero⟩ := exists_contracting_flag_layers S N h
  let s : ℝ := γ / ((N : ℝ)^2 + 1)
  have hden : 0 < (N : ℝ)^2 + 1 := by positivity
  have hs : 0 < s := div_pos hγ hden
  have hs1 : s ≤ 1 := (div_le_one hden).2 (hγ1.trans (by nlinarith [sq_nonneg (N : ℝ)]))
  have hratio : (N : ℝ)^2 * s ≤ γ := by
    dsimp [s]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hden).2
    nlinarith [hγ.le]
  let w (i : Fin N) : ℂ := (s ^ i.val : ℝ)
  have hw0 (i : Fin N) : w i ≠ 0 := by
    change ((s ^ i.val : ℝ) : ℂ) ≠ 0
    exact_mod_cast pow_ne_zero i.val hs.ne'
  refine ⟨∑ i, w i • P i, ∑ j, (w j)⁻¹ • P j,
    FlintA2.flag_scale_inverse P w hw0 hI hprod,
    FlintA2.flag_scale_inverse_reverse P w hw0 hI hprod, ?_⟩
  intro A hA
  have hnorm := FlintA2.norm_scaled_flag P A s hs hs1 hP (hzero A hA)
  have hnorm' : ‖(∑ i, w i • P i) * A * (∑ j, (w j)⁻¹ • P j)‖ ≤
      (N : ℝ)^2 * s * ‖A‖ := by
    simpa only [w, Complex.ofReal_inv] using hnorm
  exact hnorm'.trans (mul_le_mul_of_nonneg_right hratio (norm_nonneg A))

#print axioms exists_uniform_family_shrink
end Shifts.A2JointFlag
