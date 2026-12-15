import Shifts.Basic
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith

/-!
# The interpolation obstruction

The scalar pairing can be tested on the original operators, even when
the approximation is attempted in their weak operator closure. No
completeness assumption on the ambient inner product space is needed.
-/

noncomputable section
namespace Shifts
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {r : ℕ} {x y : Fin r → E}
variable {A : Set (E →L[ℂ] E)} {B : E →L[ℂ] E}

/-- A vanishing finite matrix coefficient persists under weak adherence. -/
theorem weak_sum_zero
    (h : ∀ C ∈ A, ∑ i, ⟪C (x i), y i⟫_ℂ = 0)
    (hB : WeakAdherent A B) : ∑ i, ⟪B (x i), y i⟫_ℂ = 0 := by
  have hsub : ((fun C : E →L[ℂ] E => ∑ i, ⟪C (x i), y i⟫_ℂ) '' A) ⊆ {(0 : ℂ)} := by
    rintro _ ⟨C, hC, rfl⟩
    exact h C hC
  exact closure_minimal hsub isClosed_singleton (hB r x y)

/-- A normalized target orthogonal to every simultaneous image is outside the
closure, in the ordinary topology on finite tuples. -/
theorem target_notMem_closure_orbit (hy : ∑ i, ‖y i‖ ^ 2 = 1)
    (h : ∀ C ∈ A, ∑ i, ⟪C (x i), y i⟫_ℂ = 0) : y ∉ closure (orbit A x) := by
  let f : (Fin r → E) → ℂ := fun v => ∑ i, ⟪v i, y i⟫_ℂ
  have hf : Continuous f := by
    apply continuous_finset_sum
    exact fun i _ => (continuous_apply i).inner continuous_const
  have hsub : orbit A x ⊆ {v | f v = 0} := by
    rintro _ ⟨C, hC, rfl⟩
    exact h C hC
  intro hmem
  have hz : ∑ i, ⟪y i, y i⟫_ℂ = 0 :=
    closure_minimal hsub (isClosed_eq hf continuous_const) hmem
  have hreal : ∑ i, ‖y i‖ ^ 2 = 0 := by
    simp only [norm_sq_eq_re_inner (𝕜 := ℂ), ← map_sum, hz, map_zero]
  exact one_ne_zero (hy.symm.trans hreal)

/-- Pythagoras in the product, written coordinate by coordinate. -/
theorem sum_error_identity (hy : ∑ i, ‖y i‖ ^ 2 = 1)
    (h : ∑ i, ⟪x i, y i⟫_ℂ = 0) :
    (∑ i, ‖x i - y i‖ ^ 2) = 1 + ∑ i, ‖x i‖ ^ 2 := by
  have hreal : ∑ i, RCLike.re ⟪x i, y i⟫_ℂ = 0 := by
    rw [← map_sum, h, map_zero]
  simp only [norm_sub_sq (𝕜 := ℂ), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hreal, hy, mul_zero, sub_zero]
  exact add_comm _ _

variable (S : E ≃ₗᵢ[ℂ] E)

/-- The exact interpolation error for the inverse of a unitary shift. -/
theorem shift_error_identity (hx : ∑ i, ‖x i‖ ^ 2 = 1)
    (h : ∀ C ∈ A, ∑ i, ⟪C (x i), S.symm (x i)⟫_ℂ = 0) (hB : WeakAdherent A B) :
    (∑ i, ‖B (x i) - S.symm (x i)‖ ^ 2) = 1 + ∑ i, ‖B (x i)‖ ^ 2 := by
  apply sum_error_identity (x := fun i => B (x i)) (y := fun i => S.symm (x i))
  · simpa only [S.symm.norm_map] using hx
  · exact weak_sum_zero (x := x) (y := fun i => S.symm (x i)) h hB

/-- The target remains unattainable even by simultaneous approximation with
weakly adherent operators. -/
theorem shift_target_excluded (hx : ∑ i, ‖x i‖ ^ 2 = 1)
    (h : ∀ C ∈ A, ∑ i, ⟪C (x i), S.symm (x i)⟫_ℂ = 0) :
    (fun i => S.symm (x i)) ∉ closure (orbit {C | WeakAdherent A C} x) := by
  apply target_notMem_closure_orbit
  · simpa only [S.symm.norm_map] using hx
  · exact fun _ hB => weak_sum_zero (x := x) (y := fun i => S.symm (x i)) h hB

/-- The displayed infimum in Theorem 1. Zero realizes the minimum. -/
theorem shift_error_infimum (hx : ∑ i, ‖x i‖ ^ 2 = 1)
    (h : ∀ C ∈ A, ∑ i, ⟪C (x i), S.symm (x i)⟫_ℂ = 0) (h0 : 0 ∈ A) :
    sInf ((fun B : E →L[ℂ] E => ∑ i, ‖B (x i) - S.symm (x i)‖ ^ 2) ''
      {C | WeakAdherent A C}) = 1 := by
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨0, fun _ _ _ => subset_closure ⟨0, h0, rfl⟩, ?_⟩
    simpa using hx
  · rintro _ ⟨C, hC, rfl⟩
    change 1 ≤ ∑ i, ‖C (x i) - S.symm (x i)‖ ^ 2
    rw [shift_error_identity S hx h hC]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- A unit gap in operator norm, proved by summing the pointwise operator
norm bounds on the normalized input tuple. -/
theorem shift_norm_lower (hx : ∑ i, ‖x i‖ ^ 2 = 1)
    (h : ∀ C ∈ A, ∑ i, ⟪C (x i), S.symm (x i)⟫_ℂ = 0) (hB : WeakAdherent A B) :
    1 ≤ ‖B - S.symm.toContinuousLinearEquiv.toContinuousLinearMap‖ := by
  let D := B - S.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hsq : 1 ≤ ‖D‖ ^ 2 := by
    calc
      (1 : ℝ) ≤ 1 + ∑ i, ‖B (x i)‖ ^ 2 :=
        le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = ∑ i, ‖D (x i)‖ ^ 2 := (shift_error_identity S hx h hB).symm
      _ ≤ ∑ i, (‖D‖ * ‖x i‖) ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (D.le_opNorm (x i)) 2
      _ = ‖D‖ ^ 2 := by simp only [mul_pow, ← Finset.mul_sum, hx, mul_one]
  change 1 ≤ ‖D‖
  nlinarith [norm_nonneg D]

/-- For any family containing zero, the preceding lower bound is sharp. -/
theorem shift_infDist_eq_one (hx : ∑ i, ‖x i‖ ^ 2 = 1)
    (h : ∀ C ∈ A, ∑ i, ⟪C (x i), S.symm (x i)⟫_ℂ = 0) (h0 : 0 ∈ A) :
    Metric.infDist S.symm.toContinuousLinearEquiv.toContinuousLinearMap
      {C | WeakAdherent A C} = 1 := by
  let D := S.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hzero : (0 : E →L[ℂ] E) ∈ {C | WeakAdherent A C} :=
    fun _ _ _ => subset_closure ⟨0, h0, rfl⟩
  apply le_antisymm
  · refine (Metric.infDist_le_dist_of_mem hzero).trans ?_
    rw [dist_zero_right]
    exact D.opNorm_le_bound zero_le_one fun z => by
      change ‖S.symm z‖ ≤ 1 * ‖z‖
      rw [S.symm.norm_map, one_mul]
  · apply (Metric.le_infDist ⟨0, hzero⟩).2
    intro C hC
    rw [dist_comm, dist_eq_norm]
    exact shift_norm_lower S hx h hC

end Shifts
