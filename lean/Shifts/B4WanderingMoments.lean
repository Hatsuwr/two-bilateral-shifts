import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Function.L2Space

/-! From global orthogonality to L¹ moments. Tern #11096 with Codex generalization. -/
namespace Shifts.B4

open MeasureTheory
open scoped InnerProductSpace

theorem wandering_gram_continuous_test
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (ψ : ℤ → C(X, ℂ)) (hnorm : ∀ n, ‖ψ n‖ = 1)
    (μ : Measure X) [IsProbabilityMeasure μ]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (f g : Lp E 2 μ) (rotate : ℤ → Lp E 2 μ → Lp E 2 μ) (c : ℂ)
    (hrep : ∀ n : ℤ, (fun x => rotate n g x) =ᵐ[μ]
      (fun x => ψ n x • g x))
    (horth : ∀ n : ℤ, ⟪f, rotate n g⟫_ℂ = if n = 0 then c else 0)
    (hhaar : ∀ n : ℤ, (∫ x, ψ n x ∂μ) =
      if n = 0 then 1 else 0) (n : ℤ) :
    (∫ x, ψ n x * (⟪f x, g x⟫_ℂ - c) ∂μ) = 0 := by
  let χ := ψ n
  have hg : Integrable (fun x => ⟪f x, g x⟫_ℂ) μ := L2.integrable_inner f g
  have hχ (x : X) : ‖χ x‖ ≤ 1 := by
    calc
      ‖χ x‖ ≤ ‖χ‖ := χ.norm_coe_le_norm x
      _ = 1 := hnorm n
  have hd {h : X → ℂ} (hh : Integrable h μ) :
      Integrable (fun x => χ x * h x) μ :=
    hh.bdd_mul' χ.continuous.aestronglyMeasurable (Filter.Eventually.of_forall hχ)
  have hp : (∫ x, χ x * ⟪f x, g x⟫_ℂ ∂μ) = ⟪f, rotate n g⟫_ℂ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hrep n] with x hx
    rw [hx, inner_smul_right]
  change (∫ x, χ x * (⟪f x, g x⟫_ℂ - c) ∂μ) = 0
  simp only [mul_sub]
  rw [integral_sub (hd hg) (hd (integrable_const c)), hp, integral_mul_const, horth]
  change (if n = 0 then c else 0) - (∫ x, ψ n x ∂μ) * c = 0
  rw [hhaar]
  by_cases hn : n = 0 <;> simp [hn]

end Shifts.B4
