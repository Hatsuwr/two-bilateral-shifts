import Mathlib.Analysis.Fourier.AddCircle
import Shifts.B4WanderingMoments
import Shifts.B4ContinuousTests
import Shifts.B4ContinuousSeparation
import Shifts.B4FiniteColumns

/-! Fourier L¹ separation and pointwise orthonormality. Tern #11096, Flint #11098 and Codex. -/
namespace Shifts.B4

open Filter MeasureTheory
open scoped InnerProductSpace

theorem continuous_tests_of_fourier_zero {T : ℝ} [Fact (0 < T)]
    (μ : Measure (AddCircle T)) (g : AddCircle T → ℂ) (hg : Integrable g μ)
    (hf : ∀ n : ℤ, (∫ x, fourier (T := T) n x * g x ∂μ) = 0) :
    ∀ φ : C(AddCircle T, ℂ), (∫ x, φ x * g x ∂μ) = 0 :=
  continuous_tests_of_dense_zero (@fourier T) span_fourier_closure_eq_top μ g hg hf

theorem wandering_gram_fourier_test
    {T : ℝ} [Fact (0 < T)] (μ : Measure (AddCircle T)) [IsProbabilityMeasure μ]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (f g : Lp E 2 μ) (rotate : ℤ → Lp E 2 μ → Lp E 2 μ) (c : ℂ)
    (hrep : ∀ n : ℤ, (fun x => rotate n g x) =ᵐ[μ]
      (fun x => fourier (T := T) n x • g x))
    (horth : ∀ n : ℤ, ⟪f, rotate n g⟫_ℂ = if n = 0 then c else 0)
    (hhaar : ∀ n : ℤ, (∫ x, fourier (T := T) n x ∂μ) =
      if n = 0 then 1 else 0) (n : ℤ) :
    (∫ x, fourier (T := T) n x * (⟪f x, g x⟫_ℂ - c) ∂μ) = 0 := by
  exact wandering_gram_continuous_test (@fourier T) (fun k => fourier_norm k)
    μ f g rotate c hrep horth hhaar n

theorem ae_zero_of_fourier_tests
    {T : ℝ} [Fact (0 < T)] [HasOuterApproxClosed (AddCircle T)]
    (μ : Measure (AddCircle T)) (g : AddCircle T → ℂ)
    (hg : Integrable g μ)
    (hf : ∀ n : ℤ, (∫ x, fourier (T := T) n x * g x ∂μ) = 0) :
    g =ᵐ[μ] 0 :=
  ae_zero_of_integral_continuous_mul_complex hg
    (continuous_tests_of_fourier_zero μ g hg hf)

theorem finite_wandering_columns_of_fourier
    {T : ℝ} [Fact (0 < T)] [HasOuterApproxClosed (AddCircle T)]
    (μ : Measure (AddCircle T)) [IsProbabilityMeasure μ] (s t : ℕ)
    (u : Fin t → AddCircle T → EuclideanSpace ℂ (Fin s))
    (hint : ∀ i j, Integrable
      (fun x => ⟪u i x, u j x⟫_ℂ - (if i = j then 1 else 0)) μ)
    (hFourier : ∀ i j (n : ℤ),
      (∫ x, fourier (T := T) n x *
        (⟪u i x, u j x⟫_ℂ - (if i = j then 1 else 0)) ∂μ) = 0) :
    t ≤ s := by
  classical
  apply finite_wandering_columns_bound μ s t u
  intro i j
  filter_upwards [ae_zero_of_fourier_tests μ _ (hint i j) (hFourier i j)] with x hx
  exact sub_eq_zero.mp hx

/-- No assumption that a Gram entry is square integrable. The L² column
hypotheses and the global inner products suffice. -/
theorem wandering_orthonormal_ae {T : ℝ} [Fact (0 < T)] [HasOuterApproxClosed (AddCircle T)]
    {μ : Measure (AddCircle T)} [IsProbabilityMeasure μ] {t : ℕ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (f : Fin t → Lp E 2 μ) (rotate : ℤ → Lp E 2 μ → Lp E 2 μ)
    (hrep : ∀ j (n : ℤ), (fun x => rotate n (f j) x) =ᵐ[μ]
      (fun x => fourier (T := T) n x • f j x))
    (horth : ∀ i j (n : ℤ), ⟪f i, rotate n (f j)⟫_ℂ =
      if n = 0 then (if i = j then 1 else 0) else 0)
    (hhaar : ∀ n : ℤ, (∫ x, fourier (T := T) n x ∂μ) =
      if n = 0 then 1 else 0) :
    ∀ᵐ x ∂μ, Orthonormal ℂ (fun i => f i x) := by
  have h (i j : Fin t) : ∀ᵐ x ∂μ, ⟪f i x, f j x⟫_ℂ = if i = j then 1 else 0 := by
    let c : ℂ := if i = j then 1 else 0
    have hi : Integrable (fun x => ⟪f i x, f j x⟫_ℂ - c) μ :=
      (L2.integrable_inner (f i) (f j)).sub (integrable_const c)
    have hz := ae_zero_of_fourier_tests μ _ hi
      (wandering_gram_fourier_test μ (f i) (f j) rotate c (hrep j) (horth i j) hhaar)
    filter_upwards [hz] with x hx
    exact sub_eq_zero.mp hx
  have hall : ∀ᵐ x ∂μ, ∀ i j, ⟪f i x, f j x⟫_ℂ = if i = j then 1 else 0 := by
    simpa only [ae_all_iff] using h
  filter_upwards [hall] with x hx
  exact orthonormal_iff_ite.mpr hx

end Shifts.B4
