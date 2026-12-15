import Shifts.Disk
import Shifts.Prefixes

/-! Both increments of a finite product, with the same disk parameter. -/
noncomputable section
namespace Shifts.B3
open Filter Set
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {S U V W X : E ≃ₗᵢ[ℂ] E} {e : E} {q d D : ℕ} {c t ω : ℂ}

theorem op_mul (U V : E ≃ₗᵢ[ℂ] E) : op (U * V) = op U * op V := rfl

theorem op_pow (U : E ≃ₗᵢ[ℂ] E) (n : ℕ) : op (U ^ n) = op U ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, op_mul, ih, pow_succ]

theorem cancel (W : E ≃ₗᵢ[ℂ] E) : op W * op W.symm = 1 := by
  ext x
  exact W.apply_symm_apply x

theorem cancel' (W : E ≃ₗᵢ[ℂ] E) : op W.symm * op W = 1 := cancel W.symm

theorem period_op (h : ∀ x, (U ^ q) x = c • (S ^ d) x) :
    op U ^ q = c • op S ^ d := by
  rw [← op_pow, ← op_pow]
  ext x
  exact h x

theorem component_commutes {Y A B : E →L[ℂ] E} (h : IsRotationComponent Y D A ω B) :
    Commute A (Y ^ D) := by
  obtain ⟨_, κ, s, j, ξ, F, _, hr, _, hc, _, _, rfl⟩ := h
  unfold Commute SemiconjBy
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => (rotation_pow (hc i hi) D).trans
    (by rw [hr i hi, one_smul])

theorem conj_pow (W U : E ≃ₗᵢ[ℂ] E) (k : ℕ) :
    op (W * U * W.symm) ^ k = op W * op U ^ k * op W.symm := by
  induction k with
  | zero => rw [pow_zero, pow_zero, mul_one, cancel]
  | succ k ih =>
    rw [pow_succ, ih, op_mul, op_mul, pow_succ, ← mul_assoc, ← mul_assoc,
      mul_assoc _ (op W.symm), cancel', mul_one, mul_assoc (op W) (op U ^ k)]

theorem conj_period (hw : Commute (op W) (op S ^ D))
    (h : ∀ x, (U ^ q) x = c • (S ^ d) x) (x : E) :
    ((W * U * W.symm) ^ (q*D)) x = c ^ D • (S ^ (d*D)) x := by
  have hc : Commute (op W) (op S ^ (d * D)) := by
    rw [Nat.mul_comm, pow_mul]
    exact hw.pow_right _
  have hh := period_op (period_iterate h D)
  have g : op ((W * U * W.symm) ^ (q*D)) = c ^ D • op (S ^ (d*D)) := by
    rw [op_pow, conj_pow, hh, mul_smul_comm, smul_mul_assoc, hc.eq, mul_assoc,
      cancel, mul_one, op_pow]
  exact congrArg (fun A : E →L[ℂ] E => A x) g

theorem conj_disk (W : E ≃ₗᵢ[ℂ] E)
    (hv : op V * (1 - t • op U) = t • (1 : E →L[ℂ] E) - op U) :
    op (W * V * W.symm) * (1 - t • op (W * U * W.symm)) =
      t • (1 : E →L[ℂ] E) - op (W * U * W.symm) := by
  have h := congrArg (fun A : E →L[ℂ] E => op W * A * op W.symm) hv
  dsimp only at h
  simp only [mul_sub, mul_one, mul_smul_comm, sub_mul, smul_mul_assoc, cancel,
    ← mul_assoc] at h
  simp only [op_mul]
  rw [mul_sub, mul_one, mul_smul_comm, ← mul_assoc, ← mul_assoc,
    mul_assoc _ (op W.symm), cancel', mul_one]
  exact h

theorem inverse_eq (S : E ≃ₗᵢ[ℂ] E) (e : E) (W V : E ≃ₗᵢ[ℂ] E) :
    multiplierSeminorm S e (op (W*V).symm - op W.symm) =
      multiplierSeminorm S e (op (W * V * W.symm) - 1) := by
  rw [← multiplier_left_isometry S e (W*V), mul_sub, cancel, ← op_mul, ← neg_sub,
    map_neg_eq_map]

theorem small_step [CompleteSpace E] (he : FourierGenerator S e) (hu : ‖e‖ = 1)
    (h : ∀ x, (U ^ q) x = c • (S ^ d) x) (hd : 0 < d)
    (hw : Commute (op W) (op S ^ D)) (hD : 0 < D) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∃ V : E ≃ₗᵢ[ℂ] E,
      op V * (1 - (t : ℂ) • op U) = (t : ℂ) • (1 : E →L[ℂ] E) - op U ∧
      multiplierSeminorm S e (op (W*V) - op W) < ε ∧
      multiplierSeminorm S e (op (W*V).symm - op W.symm) < ε := by
  obtain ⟨a, ha, hs⟩ := blaschke_small_eps he hu h hd hε
  obtain ⟨b, hb, hs'⟩ := blaschke_small_eps he hu (conj_period hw h) (Nat.mul_pos hd hD) hε
  have hab := lt_min ha hb
  obtain ⟨u, ht, ht'⟩ := exists_between (max_lt (show (0:ℝ) < 1 from zero_lt_one)
    (show 1 - min a b < 1 by linarith))
  obtain ⟨ht0, htδ⟩ := max_lt_iff.mp ht
  have ht1 : ‖(u:ℂ)-1‖ < min a b := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (sub_neg.mpr ht')]
    linarith
  obtain ⟨V, hv, _⟩ := disk_unitary U ht0 ht'
  refine ⟨u, ht0, ht', V, hv, ?_, ?_⟩
  · rw [op_mul, ← show op W * (op V - 1) = op W * op V - op W by rw [mul_sub, mul_one],
      multiplier_left_isometry]
    exact (hs _ (lt_min_iff.mp ht1).1 V hv).1
  · rw [inverse_eq]
    exact (hs' _ (lt_min_iff.mp ht1).2 _ (conj_disk W hv)).1

end Shifts.B3
