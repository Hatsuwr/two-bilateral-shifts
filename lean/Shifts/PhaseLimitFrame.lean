import Shifts.PhaseFrameConvergence
import Mathlib.Topology.Instances.Matrix

noncomputable section
namespace Shifts
open MeasureTheory Matrix Filter
open scoped Matrix Topology ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace PhaseFrameFactors
variable {δ : ℕ → ℝ} (F : PhaseFrameFactors ι δ)

theorem H_measurable (n : ℕ) : Measurable (fun x => fun i j : Option ι => F.H n x i j) := by
  refine measurable_pi_lambda _ (fun i => measurable_pi_lambda _ fun j => ?_)
  have hh := concretePhaseRoot_pow (r := phaseFrameRank ι) (Nat.succ_ne_zero _)
  have hφ : Measurable (F.φ n) :=
    phaseStep_measurable _ (concretePhaseRoot (phaseFrameRank ι)) (by simp [phaseGridSize, pow_mul, hh])
  have hB : Continuous (fun x : UnitAddCircle => F.B n x i j) :=
    ((phaseDilateLaurent (phaseScale (phaseFrameRank ι) n) (F.base n i j) : PhaseLaurent) :
      C(UnitAddCircle, ℂ)).continuous
  change Measurable (fun x => conj (F.φ n x) * F.B n x i j)
  exact (Complex.continuous_conj.measurable.comp hφ).mul hB.measurable

theorem Θ_measurable (n : ℕ) : Measurable (fun x => fun i j : Option ι => F.Θ n x i j) := by
  induction n with
  | zero =>
    change Measurable (fun _ : UnitAddCircle => fun i j : Option ι => (1 : PhaseFrameMatrix ι) i j)
    exact measurable_const
  | succ n ih =>
    refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
    change Measurable (fun x => (F.H n x * F.Θ n x) i j)
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun k _ =>
      (((measurable_pi_apply k).comp ((measurable_pi_apply i).comp (F.H_measurable n))).mul
        ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp ih)))

theorem Θ_exists_limit_at (x : UnitAddCircle)
    (h : ∀ i j, CauchySeq (fun n => F.Θ n x i j)) :
    ∃ M : PhaseFrameMatrix ι, Tendsto (fun n => F.Θ n x) atTop (𝓝 M) := by
  choose a ha using fun i j => cauchySeq_tendsto_of_complete (h i j)
  exact ⟨a, tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ha i j⟩

@[irreducible] def limit (x : UnitAddCircle) : PhaseFrameMatrix ι := by
  classical
  exact if h : ∀ i j, CauchySeq (fun n => F.Θ n x i j) then
    (F.Θ_exists_limit_at x h).choose else 1

theorem tendsto_limit_at (x : UnitAddCircle)
    (h : ∀ i j, CauchySeq (fun n => F.Θ n x i j)) :
    Tendsto (fun n => F.Θ n x) atTop (𝓝 (F.limit x)) := by
  rw [limit, dif_pos h]
  exact (F.Θ_exists_limit_at x h).choose_spec

theorem Θ_tendsto_ae (t : ℕ → ℝ) (ht : ∀ n, 0 < t n) (hst : Summable t)
    (hδ : ∀ n, δ n ≤ t n^2) :
    ∀ᵐ x ∂circleHaar, Tendsto (fun n => F.Θ n x) atTop (𝓝 (F.limit x)) :=
  (F.ae_Θ_entries_Cauchy t ht hst hδ).mono F.tendsto_limit_at

theorem limit_aemeasurable (t : ℕ → ℝ) (ht : ∀ n, 0 < t n) (hst : Summable t)
    (hδ : ∀ n, δ n ≤ t n^2) :
    AEMeasurable (fun x => fun i j : Option ι => F.limit x i j) circleHaar := by
  refine aemeasurable_pi_lambda _ fun i => aemeasurable_pi_lambda _ fun j => ?_
  apply aemeasurable_of_tendsto_metrizable_ae atTop
    (fun n => ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      (F.Θ_measurable n))).aemeasurable)
  exact (F.Θ_tendsto_ae t ht hst hδ).mono fun x hx =>
    (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hx) i)) j

theorem limit_unitary (x : UnitAddCircle) : PhaseDetOneUnitary (F.limit x) := by
  classical
  by_cases h : ∀ i j, CauchySeq (fun n => F.Θ n x i j)
  · have ht := F.tendsto_limit_at x h
    have hstar : Tendsto (fun n => (F.Θ n x)ᴴ) atTop (𝓝 ((F.limit x)ᴴ)) :=
      (continuous_id.matrix_conjTranspose : Continuous (fun M : PhaseFrameMatrix ι => Mᴴ)).continuousAt.tendsto.comp ht
    have hl := hstar.mul ht
    have hr := ht.mul hstar
    have hd : Tendsto (fun n => (F.Θ n x).det) atTop (𝓝 ((F.limit x).det)) :=
      (continuous_id.matrix_det : Continuous (fun M : PhaseFrameMatrix ι => M.det)).continuousAt.tendsto.comp ht
    refine ⟨?_, ?_, ?_⟩
    · exact tendsto_nhds_unique hl
        (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (F.Θ_unitary n x).1.symm))
    · exact tendsto_nhds_unique hr
        (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (F.Θ_unitary n x).2.1.symm))
    · exact tendsto_nhds_unique hd
        (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (F.Θ_unitary n x).2.2.symm))
  · simp [limit, h, PhaseDetOneUnitary]

end PhaseFrameFactors
end Shifts
