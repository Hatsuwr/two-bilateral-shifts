import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! Uniform density and L¹ pairing. Tern #11096 with Codex generalization. -/
namespace Shifts.B4

open MeasureTheory

noncomputable section

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

theorem continuous_tests_of_dense_zero
    (χ : ℤ → C(X, ℂ)) (hd : (Submodule.span ℂ (Set.range χ)).topologicalClosure = ⊤)
    (μ : Measure X) (g : X → ℂ) (hg : Integrable g μ)
    (hf : ∀ n : ℤ, (∫ x, χ n x * g x ∂μ) = 0) :
    ∀ φ : C(X, ℂ), (∫ x, φ x * g x ∂μ) = 0 := by
  have hint (φ : C(X, ℂ)) : Integrable (fun x => φ x * g x) μ :=
    hg.bdd_mul' φ.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => φ.norm_coe_le_norm x)
  let L : C(X, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun φ => ∫ x, φ x * g x ∂μ
      map_add' := by
        intro φ ψ
        change (∫ x, (φ x + ψ x) * g x ∂μ) =
          (∫ x, φ x * g x ∂μ) + ∫ x, ψ x * g x ∂μ
        simp only [add_mul]
        exact integral_add (hint φ) (hint ψ)
      map_smul' := by
        intro c φ
        change (∫ x, (c * φ x) * g x ∂μ) = c * ∫ x, φ x * g x ∂μ
        simp only [mul_assoc, integral_const_mul] }
  let F := L.mkContinuous (∫ x, ‖g x‖ ∂μ) (by
    intro φ
    change ‖∫ x, φ x * g x ∂μ‖ ≤ (∫ x, ‖g x‖ ∂μ) * ‖φ‖
    calc
      _ ≤ ∫ x, ‖φ x * g x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, ‖φ‖ * ‖g x‖ ∂μ := by
        apply integral_mono (hint φ).norm (hg.norm.const_mul ‖φ‖)
        intro x
        change ‖φ x * g x‖ ≤ ‖φ‖ * ‖g x‖
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm x) (norm_nonneg _)
      _ = _ := by rw [integral_const_mul, mul_comm])
  let S : Submodule ℂ C(X, ℂ) := Submodule.span ℂ (Set.range χ)
  have hS : S ≤ (LinearMap.ker F.toLinearMap) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    exact LinearMap.mem_ker.mpr (hf n)
  have hc : IsClosed (((LinearMap.ker F.toLinearMap) : Submodule ℂ C(X, ℂ)) : Set C(X, ℂ)) := by
    change IsClosed {φ : C(X, ℂ) | F φ = 0}
    exact isClosed_eq F.continuous continuous_const
  have hall := S.topologicalClosure_minimal hS hc
  rw [show S.topologicalClosure = ⊤ from hd] at hall
  intro φ
  exact LinearMap.mem_ker.mp (hall (show φ ∈ (⊤ : Submodule ℂ C(X, ℂ)) from trivial))

end

end Shifts.B4
