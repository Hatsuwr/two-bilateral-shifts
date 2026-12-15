import Shifts.B5MeasurablePivot

noncomputable section
namespace Shifts
open Set Filter MeasureTheory
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Scan the input in its original order, writing zero at each dependent
row. The sparse scan avoids searching inside finite basis states. -/
def b5_orthogonalScan (v : ℕ → E) (n : ℕ) : E :=
  let d := v n - ∑ i : Fin n, ⟪b5_orthogonalScan v i, v n⟫_ℂ • b5_orthogonalScan v i
  ((‖d‖ : ℂ)⁻¹) • d
termination_by n
decreasing_by all_goals exact Fin.isLt _

def b5_scanResidual (v : ℕ → E) (n : ℕ) : E :=
  v n - ∑ i : Fin n, ⟪b5_orthogonalScan v i, v n⟫_ℂ • b5_orthogonalScan v i

theorem b5_scan_eq (v : ℕ → E) (n : ℕ) :
    b5_orthogonalScan v n = ((‖b5_scanResidual v n‖ : ℂ)⁻¹) • b5_scanResidual v n := by
  rw [b5_orthogonalScan.eq_def]
  rfl

theorem b5_scan_zero_or_unit (v : ℕ → E) (n : ℕ) :
    b5_orthogonalScan v n = 0 ∨ ‖b5_orthogonalScan v n‖ = 1 := by
  rw [b5_scan_eq]
  by_cases h : b5_scanResidual v n = 0
  · left; simp [h]
  · right
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem b5_scan_orthogonal (v : ℕ → E) (n : ℕ) :
    ∀ i < n, ⟪b5_orthogonalScan v i,b5_orthogonalScan v n⟫_ℂ = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i hi
    rw [b5_scan_eq v n, inner_smul_right]
    suffices hzero : ⟪b5_orthogonalScan v i,b5_scanResidual v n⟫_ℂ = 0 by rw [hzero,mul_zero]
    rcases b5_scan_zero_or_unit v i with h0 | h1
    · simp [h0]
    let k : Fin n := ⟨i,hi⟩
    unfold b5_scanResidual
    rw [inner_sub_right,inner_sum,Finset.sum_eq_single k]
    · change ⟪b5_orthogonalScan v i,v n⟫_ℂ -
        ⟪b5_orthogonalScan v i,⟪b5_orthogonalScan v i,v n⟫_ℂ • b5_orthogonalScan v i⟫_ℂ = 0
      rw [inner_smul_right,inner_self_eq_norm_sq_to_K,h1]
      simp
    · intro j _ hjk
      have hj : (j : ℕ) ≠ i := fun he => hjk (Fin.ext he)
      have horth : ⟪b5_orthogonalScan v i,b5_orthogonalScan v j⟫_ℂ = 0 := by
        by_cases hlt : i < (j : ℕ)
        · exact ih j j.isLt i hlt
        · exact inner_eq_zero_symm.mpr (ih i hi j (by omega))
      rw [inner_smul_right,horth,mul_zero]
    · intro hk; exact False.elim (hk (Finset.mem_univ k))

theorem b5_scan_expansion (v : ℕ → E) (n : ℕ) :
    v n = (‖b5_scanResidual v n‖ : ℂ) • b5_orthogonalScan v n +
      ∑ i : Fin n, ⟪b5_orthogonalScan v i,v n⟫_ℂ • b5_orthogonalScan v i := by
  have hres : (‖b5_scanResidual v n‖ : ℂ) • b5_orthogonalScan v n = b5_scanResidual v n := by
    rw [b5_scan_eq,smul_smul]
    by_cases h : b5_scanResidual v n = 0
    · simp [h]
    · rw [mul_inv_cancel₀ (by exact_mod_cast norm_ne_zero_iff.mpr h),one_smul]
  rw [hres,b5_scanResidual,sub_add_cancel]

theorem b5_scan_aestronglyMeasurable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [MeasurableSpace E] [BorelSpace E] (v : ℕ → X → E)
    (hv : ∀ j, AEStronglyMeasurable (v j) μ) (n : ℕ) :
    AEStronglyMeasurable (fun x => b5_orthogonalScan (fun j => v j x) n) μ := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    simp only [b5_scan_eq]
    apply b5_normalize_aestronglyMeasurable
    unfold b5_scanResidual
    exact b5_finiteResidual_aestronglyMeasurable
      (fun j : Fin n => fun x => b5_orthogonalScan (fun k => v k x) j)
      (v n) (fun j => ih j j.isLt) (hv n)

end Shifts
