import Shifts.B3Products

/-! A schedule fixed before the finite products. The entry tolerance can be any
positive function, e.g. b2Tolerance. Constants depending on a subsequently chosen
invariant subspace are absorbed eventually. -/
noncomputable section
namespace Shifts.B3
open Filter Set
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {S U V W X : E ≃ₗᵢ[ℂ] E} {e : E} {q d D : ℕ} {c t ω : ℂ}

open Topology
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CommMonoid F]

theorem schedule (τ : ℕ → ℕ → ℝ) (hτ : ∀ s k, 0 < τ s k) :
    ∃ ε : ℕ → ℝ, (∀ k, 0 < ε k) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ s : ℕ, ∀ C : ℝ, ∀ᶠ k in atTop, C * ε k ≤ τ s k := by
  choose i hi hmin using fun k => Finset.exists_min_image (Finset.range (k+1)) (fun s => τ s k)
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  let ε := fun k => min 1 (τ (i k) k) / ((k:ℝ)+1)
  have hp (k : ℕ) : 0 < ε k := div_pos (lt_min zero_lt_one (hτ _ _)) (by positivity)
  refine ⟨ε, hp, ?_, ?_⟩
  · exact squeeze_zero (fun k => (hp k).le)
      (fun k => div_le_div_of_nonneg_right (min_le_left _ _) (by positivity))
      tendsto_one_div_add_atTop_nhds_zero_nat
  · intro s C
    obtain ⟨m, hm⟩ := exists_nat_gt C
    filter_upwards [eventually_ge_atTop s, eventually_ge_atTop m] with k hsk hmk
    have hck : C ≤ (k:ℝ)+1 := by
      have : (m:ℝ) ≤ k := Nat.cast_le.mpr hmk
      linarith
    calc
      C * ε k ≤ ((k:ℝ)+1) * ε k := mul_le_mul_of_nonneg_right hck (hp k).le
      _ = min 1 (τ (i k) k) := mul_div_cancel₀ _ (by positivity)
      _ ≤ τ s k := (min_le_right _ _).trans (hmin k s (Finset.mem_range.mpr (by omega)))

theorem stage_schedule (A : ℕ → ℕ → Stage F) (η : ℝ → ℝ) (hη : ∀ x, 0 < x → 0 < η x)
    (cost : ℕ → ℕ → ℝ) :
    ∃ ε : ℕ → ℝ, (∀ k, 0 < ε k) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ s : ℕ, ∀ C : ℝ, ∀ᶠ k in atTop,
        C * ε k * (|cost s k|+1) ≤ η (A s k).tolerance := by
  let τ := fun s k => η (A s k).tolerance / (|cost s k|+1)
  have ht (s k) : 0 < τ s k :=
    div_pos (hη _ (A s k).tolerance_pos) (by positivity)
  obtain ⟨ε, hp, he, hb⟩ := schedule τ ht
  refine ⟨ε, hp, he, fun s C => ?_⟩
  filter_upwards [hb s C] with k hk
  exact (le_div_iff₀ (by positivity : 0 < |cost s k|+1)).mp hk

end Shifts.B3
