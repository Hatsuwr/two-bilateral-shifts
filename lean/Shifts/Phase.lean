import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Analysis.Complex.Basic

/-!
# The two-mass obstruction in the determinant test

All norms here are genuine L² seminorms with respect to the supplied measure.
We use the extended nonnegative reals so that no unrelated finiteness
hypothesis on the measure is needed.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Shifts.Phase

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A measurable region of mass at least δ on which a phase takes the given
value almost everywhere. -/
def Mass (μ : Measure Ω) (δ : ℝ≥0∞) (C : Ω → ℂ) (a : ℂ) : Prop :=
  ∃ A : Set Ω, MeasurableSet A ∧ δ ≤ μ A ∧ ∀ᵐ x ∂μ, x ∈ A → C x = a

/-- Lower bound obtained by restricting to a single constant region. -/
theorem Mass.lower {δ : ℝ≥0∞} {C : Ω → ℂ} {a : ℂ} (h : Mass μ δ C a)
    (s : ℕ) (z : ℂ) :
    ‖a^s - z‖ₑ * δ ^ (1 / (2 : ℝ≥0∞).toReal) ≤
      eLpNorm (fun x => C x ^ s - z) 2 μ := by
  obtain ⟨A, hA, hδ, ha⟩ := h
  refine le_trans (mul_le_mul_left' (ENNReal.rpow_le_rpow hδ
    (one_div_nonneg.mpr ENNReal.toReal_nonneg)) _) ?_
  rw [← eLpNorm_indicator_const (c := a^s - z) hA (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num)]
  apply eLpNorm_mono_ae
  filter_upwards [ha] with x hx
  by_cases h : x ∈ A
  · simp [h, hx h]
  · simp [h]

/-- Two phase values give a lower bound independent of the test constant. -/
theorem two_mass_bound {δ : ℝ≥0∞} {C : Ω → ℂ} {ξ : ℂ}
    (h1 : Mass μ δ C 1) (hξ : Mass μ δ C ξ) (s : ℕ) (z : ℂ) :
    ‖ξ ^ s - 1‖ₑ * δ ^ (1 / (2 : ℝ≥0∞).toReal) ≤
      eLpNorm (fun x => C x ^ s - z) 2 μ + eLpNorm (fun x => C x ^ s - z) 2 μ := by
  have ht : ‖ξ ^ s - 1‖ₑ ≤ ‖ξ ^ s - z‖ₑ + ‖1 - z‖ₑ := by
    have h := enorm_add_le (ξ ^ s - z) (-(1 - z))
    rw [enorm_neg, neg_sub, sub_add_sub_cancel] at h
    exact h
  apply le_trans (mul_le_mul_right' ht _)
  rw [add_mul]
  exact add_le_add (hξ.lower s z) (by simpa using h1.lower s z)

/-- Remove a perturbing unit factor from the determinant test. -/
theorem phase_error {C U : Ω → ℂ} (s : ℕ) (z : ℂ)
    (hc : AEStronglyMeasurable C μ) (hu : AEStronglyMeasurable U μ)
    (hn : ∀ᵐ x ∂μ, ‖C x‖ = 1) :
    eLpNorm (fun x => C x ^ s - z) 2 μ ≤
    eLpNorm (fun x => C x ^ s * U x - z) 2 μ +
    eLpNorm (fun x => U x - 1) 2 μ := by
  let f : Ω → ℂ := fun x => C x ^ s * U x - z
  let g : Ω → ℂ := fun x => C x ^ s * (1 - U x)
  have hf : AEStronglyMeasurable f μ := ((hc.pow s).mul hu).sub aestronglyMeasurable_const
  have hg : AEStronglyMeasurable g μ := (hc.pow s).mul (aestronglyMeasurable_const.sub hu)
  have he : (fun x => C x ^ s - z) = f + g := by
    funext x
    simp only [Pi.add_apply, f, g, mul_sub, mul_one]
    abel
  rw [he]
  refine (eLpNorm_add_le hf hg (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans
    (add_le_add le_rfl ?_)
  apply eLpNorm_mono_ae
  filter_upwards [hn] with x hx
  simp [g, norm_mul, norm_pow, hx, norm_sub_rev (U x)]

/-- Final step of the determinant argument. A vanishing distance to constants
for the perturbed phase powers forces the wandering multiplicity to be a
multiple of the order of the original root of unity. -/
theorem dvd_of_two_masses {δ : ℝ≥0∞} {ξ : ℂ} {r s : ℕ}
    (horder : orderOf ξ = r) (hδ : 0 < δ)
    (C U : ℕ → Ω → ℂ) (z : ℕ → ℂ)
    (hc : ∀ k, AEStronglyMeasurable (C k) μ)
    (hu : ∀ k, AEStronglyMeasurable (U k) μ)
    (hn : ∀ k, ∀ᵐ x ∂μ, ‖C k x‖ = 1)
    (hm : ∀ᶠ k in atTop, Mass μ δ (C k) 1 ∧ Mass μ δ (C k) ξ)
    (hdet : Tendsto (fun k => eLpNorm (fun x => C k x ^ s * U k x - z k) 2 μ)
      atTop (𝓝 0))
    (hrot : Tendsto (fun k => eLpNorm (fun x => U k x - 1) 2 μ) atTop (𝓝 0)) :
    r ∣ s := by
  rw [← horder, orderOf_dvd_iff_pow_eq_one]
  by_contra hne
  have hp : 0 < ‖ξ ^ s - 1‖ₑ * δ ^ (1 / (2 : ℝ≥0∞).toReal) :=
    ENNReal.mul_pos_iff.mpr ⟨enorm_pos.mpr (sub_ne_zero.mpr hne),
      ENNReal.rpow_pos_of_nonneg hδ (one_div_nonneg.mpr ENNReal.toReal_nonneg)⟩
  have hlim := (hdet.add hrot).add (hdet.add hrot)
  simp only [add_zero] at hlim
  apply not_le_of_gt hp
  apply ge_of_tendsto hlim
  filter_upwards [hm] with k hk
  have h := phase_error s (z k) (hc k) (hu k) (hn k)
  exact (two_mass_bound hk.1 hk.2 s (z k)).trans (add_le_add h h)

open scoped ComplexConjugate

/-- Equation (11) with the monomial and phase folded into m. The function
v k represents the rotated determinant of the wandering frame. Constants
approximating the determinant may depend on k and need only exist eventually. -/
theorem dvd_of_determinant {δ : ℝ≥0∞} {ξ : ℂ} {r s : ℕ}
    (horder : orderOf ξ = r) (hδ : 0 < δ)
    (C m D : ℕ → Ω → ℂ) (u : Ω → ℂ) (v : ℕ → Ω → ℂ)
    (hc : ∀ k, AEStronglyMeasurable (C k) μ)
    (hu : AEStronglyMeasurable u μ) (hv : ∀ k, AEStronglyMeasurable (v k) μ)
    (hn : ∀ k, ∀ᵐ x ∂μ, ‖C k x‖ = 1)
    (hnu : ∀ᵐ x ∂μ, ‖u x‖ = 1) (hnm : ∀ k, ∀ᵐ x ∂μ, ‖m k x‖ = 1)
    (hm : ∀ᶠ k in atTop, Mass μ δ (C k) 1 ∧ Mass μ δ (C k) ξ)
    (hid : ∀ k, ∀ᵐ x ∂μ, D k x = m k x * C k x ^ s * conj (u x) * v k x)
    (ε : ℕ → ℝ≥0∞) (hε : Tendsto ε atTop (𝓝 0))
    (hdet : ∀ᶠ k in atTop, ∃ z : ℂ,
      eLpNorm (fun x => D k x - m k x * z) 2 μ ≤ ε k)
    (hrot : Tendsto (fun k => eLpNorm (fun x => v k x - u x) 2 μ) atTop (𝓝 0)) :
    r ∣ s := by
  let U := fun k x => conj (u x) * v k x
  let z := fun k => Classical.epsilon fun a : ℂ =>
    eLpNorm (fun x => D k x - m k x * a) 2 μ ≤ ε k
  refine dvd_of_two_masses horder hδ C U z hc ?_ hn hm ?_ ?_
  · intro k
    exact (Complex.continuous_conj.comp_aestronglyMeasurable hu).mul (hv k)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hε
      (Eventually.of_forall fun _ => zero_le _) ?_
    filter_upwards [hdet] with k hk
    have hz : eLpNorm (fun x => D k x - m k x * z k) 2 μ ≤ ε k :=
      Classical.epsilon_spec hk
    refine le_trans ?_ hz
    apply eLpNorm_mono_ae
    filter_upwards [hid k, hnm k] with x hx hmx
    have he : D k x - m k x * z k = m k x * (C k x ^ s * U k x - z k) := by
      simp only [hx, U, mul_sub, mul_assoc]
    rw [he, norm_mul, hmx, one_mul]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrot
      (fun _ => zero_le _) ?_
    intro k
    apply eLpNorm_mono_ae
    filter_upwards [hnu] with x hx
    have he : U k x - 1 = conj (u x) * (v k x - u x) := by
      simp [U, mul_sub, Complex.conj_mul', hx]
    rw [he, norm_mul, Complex.norm_conj, hx, one_mul]

end Shifts.Phase

