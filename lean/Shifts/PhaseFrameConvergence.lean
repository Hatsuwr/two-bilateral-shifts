import Shifts.PhaseFiniteFrame

noncomputable section

namespace Shifts
open MeasureTheory Matrix Filter
open scoped Matrix ENNReal Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace PhaseFrameFactors

variable {δ : ℕ → ℝ} (F : PhaseFrameFactors ι δ)

theorem Θ_increment (n : ℕ) (x : UnitAddCircle) :
    phaseHSNorm (F.Θ (n+1) x - F.Θ n x) = phaseHSNorm (F.H n x - 1) := by
  change phaseHSNorm (F.H n x * F.Θ n x - F.Θ n x) = _
  simpa only [sub_mul, Matrix.one_mul] using
    (phaseHSNorm_right (F.Θ n x) (F.H n x - 1) (F.Θ_unitary n x).2.1)

omit [DecidableEq ι] in theorem abs_entry_le_phaseHSNorm (A : PhaseFrameMatrix ι) (i j : Option ι) :
    ‖A i j‖ ≤ phaseHSNorm A := by
  apply Real.le_sqrt_of_sq_le
  unfold phaseHS2
  exact (Finset.single_le_sum (f := fun k : Option ι => ‖A i k‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun k : Option ι => ∑ l : Option ι, ‖A k l‖^2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))

theorem H_norm_error_integrable_le (n : ℕ) {t : ℝ} (ht : 0 < t) (htδ : δ n ≤ t^2) :
    Integrable (fun x => phaseHSNorm (F.H n x - 1)) circleHaar ∧
      (∫ x, phaseHSNorm (F.H n x - 1) ∂circleHaar) ≤ 2*t := by
  let E := fun x => phaseHS2 (F.H n x - 1)
  have hE : Integrable E circleHaar := F.H_error_integrable n
  have hnon (x : UnitAddCircle) : 0 ≤ E x :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hbd (x : UnitAddCircle) : Real.sqrt (E x) ≤ t + E x/t := by
    calc
      _ ≤ (t^2 + E x) / t := by
        apply (le_div_iff₀ ht).mpr
        nlinarith [sq_nonneg (Real.sqrt (E x) - t), Real.sq_sqrt (hnon x)]
      _ = _ := by field_simp; ring
  have hmaj : Integrable (fun x => t + E x/t) circleHaar :=
    (integrable_const t).add (hE.div_const t)
  have hh : Integrable (fun x => phaseHSNorm (F.H n x - 1)) circleHaar :=
    hmaj.mono' (Real.continuous_sqrt.comp_aestronglyMeasurable hE.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        change ‖Real.sqrt (E x)‖ ≤ t + E x/t
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact hbd x)
  refine ⟨hh, (integral_mono hh hmaj hbd).trans ?_⟩
  rw [integral_add (integrable_const t) (hE.div_const t), integral_const, integral_div]
  have he : (∫ x, E x ∂circleHaar) / t ≤ t := by
    apply (div_le_iff₀ ht).mpr
    have h := (F.H_error n).le.trans htδ
    simpa [E, pow_two] using h
  simpa [measureReal_def, measure_univ, smul_eq_mul] using
    (show t + (∫ x, E x ∂circleHaar) / t ≤ 2*t by linarith)

theorem ae_norm_error_tsum_ne_top (t : ℕ → ℝ) (ht : ∀ n, 0 < t n) (hst : Summable t)
    (hδ : ∀ n, δ n ≤ t n ^ 2) :
    ∀ᵐ x ∂circleHaar,
      (∑' n, ENNReal.ofReal (phaseHSNorm (F.H n x - 1))) ≠ ∞ := by
  let v := fun n x => ENNReal.ofReal (phaseHSNorm (F.H n x - 1))
  have hA (n : ℕ) : Integrable (fun x => phaseHSNorm (F.H n x - 1)) circleHaar :=
    (F.H_norm_error_integrable_le n (ht n) (hδ n)).1
  have hm (n : ℕ) : AEMeasurable (v n) circleHaar :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hA n).aestronglyMeasurable.aemeasurable
  refine (ae_lt_top' (AEMeasurable.ennreal_tsum hm) ?_).mono fun _ hx => hx.ne
  rw [lintegral_tsum hm]
  have hs : (∑' n, ∫⁻ x, v n x ∂circleHaar) ≤ ∑' n, ENNReal.ofReal (2*t n) := by
    apply ENNReal.tsum_le_tsum
    intro n
    unfold v
    rw [← ofReal_integral_eq_lintegral_ofReal (hA n)]
    · exact ENNReal.ofReal_le_ofReal (F.H_norm_error_integrable_le n (ht n) (hδ n)).2
    · exact Eventually.of_forall fun _ => Real.sqrt_nonneg _
  apply ne_top_of_le_ne_top _ hs
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (ht n).le) (hst.mul_left 2)]
  exact ENNReal.ofReal_ne_top

theorem ae_Θ_entries_Cauchy (t : ℕ → ℝ) (ht : ∀ n, 0 < t n) (hst : Summable t)
    (hδ : ∀ n, δ n ≤ t n ^ 2) :
    ∀ᵐ x ∂circleHaar, ∀ i j, CauchySeq fun n => F.Θ n x i j := by
  filter_upwards [F.ae_norm_error_tsum_ne_top t ht hst hδ] with x hx i j
  refine cauchySeq_of_edist_le_of_tsum_ne_top
    (fun n => ENNReal.ofReal (phaseHSNorm (F.H n x - 1))) (fun n => ?_) hx
  rw [edist_comm, edist_dist, dist_eq_norm]
  change ENNReal.ofReal ‖(F.Θ (n+1) x - F.Θ n x) i j‖ ≤
    ENNReal.ofReal (phaseHSNorm (F.H n x - 1))
  rw [← F.Θ_increment n x]
  exact ENNReal.ofReal_le_ofReal (abs_entry_le_phaseHSNorm _ i j)

end PhaseFrameFactors
end Shifts
