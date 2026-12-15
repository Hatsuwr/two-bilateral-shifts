import Shifts.Determinant
import Shifts.Analytic

/-! From bounded-entry estimates and orbit identities to divisibility.
Only the entrywise polynomial approximants are inputs to the stability
argument. Their accuracy is selected before the functions are supplied. -/

noncomputable section
namespace Shifts
open Polynomial Filter Set MeasureTheory
open scoped Topology ENNReal ComplexConjugate

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CommMonoid F]

/-- Data fixed before selecting the accuracy for one finite rotation.
Here I and J index terms and factors in the Leibniz expansion, with
natural numbers used to enumerate the two finite sets. -/
structure Stage (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CommMonoid F] where
  model : RotationModel F
  rules : FourierRules model
  q : ℕ
  hq : 0 < q
  d : ℕ
  I : Finset ℕ
  J : Finset ℕ
  c : ℕ → ℂ
  hc : ∀ i ∈ I, ‖c i‖ = 1
  ρ : ℝ
  hρ : 0 < ρ

namespace Stage
open FourierRules
variable (A : Stage F)

/-- The tolerances depend on the entire finite stage, including q and d. -/
def tolerance : ℝ :=
  (A.rules.stability_of_bounded_entries A.hq A.d A.I A.J A.c A.hc A.hρ).choose

theorem tolerance_pos : 0 < A.tolerance :=
  (A.rules.stability_of_bounded_entries A.hq A.d A.I A.J A.c A.hc A.hρ).choose_spec.1

def Entries (f : F) : Prop :=
  A.model.OrbitData A.q A.d f ∧
  ∃ (x : ℕ → ℕ → ℕ → F) (P : ℕ → ℕ → ℕ → ℂ[X]),
    (∀ r < A.q, A.model.R r f = signedProducts A.I A.J A.c (x r)) ∧
    (∀ r < A.q, ∀ i ∈ A.I, ∀ j ∈ A.J, MultBound (x r i j) 1) ∧
    (∀ r < A.q, ∀ i ∈ A.I, ∀ j ∈ A.J, MultBound (A.model.ev (P r i j)) 1) ∧
    (∀ r < A.q, ∀ i ∈ A.I, ∀ j ∈ A.J,
      dist (x r i j) (A.model.ev (P r i j)) ≤ A.tolerance)

theorem stable {f : F} (h : A.Entries f) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ dist f (z • A.model.ev (X ^ A.d)) < A.ρ := by
  obtain ⟨hf, x, P, hdet, hx, hp, he⟩ := h
  exact (A.rules.stability_of_bounded_entries A.hq A.d A.I A.J A.c A.hc A.hρ).choose_spec.2
    f hf x P hdet hx hp he

end Stage

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {r s : ℕ}

/-- Link a model of bounded functions to the L² seminorm. The monomial
and determinant representatives are m and D. The entries, functions and
identities at each stage remain concrete proof obligations. -/
def FrameEstimates (P : PhaseSource μ r) (A : ℕ → Stage F) (s : ℕ) : Prop :=
  ∃ (m D : ℕ → Ω → ℂ) (u : Ω → ℂ) (v : ℕ → Ω → ℂ) (f : ℕ → F),
    AEStronglyMeasurable u μ ∧ (∀ k, AEStronglyMeasurable (v k) μ) ∧
    (∀ᵐ x ∂μ, ‖u x‖ = 1) ∧ (∀ k, ∀ᵐ x ∂μ, ‖m k x‖ = 1) ∧
    (∀ k, ∀ᵐ x ∂μ, D k x = m k x * P.C k x ^ s * conj (u x) * v k x) ∧
    Tendsto (fun k => eLpNorm (fun x => v k x - u x) 2 μ) atTop (𝓝 0) ∧
    (∀ k z, eLpNorm (fun x => D k x - m k x * z) 2 μ ≤
      ENNReal.ofReal (dist (f k) (z • (A k).model.ev (X ^ (A k).d)))) ∧
    (∀ᶠ k in atTop, (A k).Entries (f k))

theorem FrameEstimates.test {P : PhaseSource μ r} {A : ℕ → Stage F}
    (h : FrameEstimates P A s) (hρ : Tendsto (fun k => (A k).ρ) atTop (𝓝 0)) :
    DeterminantTest P s := by
  obtain ⟨m, D, u, v, f, hu, hv, hnu, hnm, hid, hrot, hmetric, happ⟩ := h
  refine ⟨m, D, u, v, fun k => ENNReal.ofReal (A k).ρ, hu, hv, hnu, hnm, hid,
    ?_, ?_, hrot⟩
  · simpa using (ENNReal.continuous_ofReal.tendsto 0).comp hρ
  filter_upwards [happ] with k hk
  obtain ⟨z, _, hz⟩ := (A k).stable hk
  exact ⟨z, (hmetric k z).trans (ENNReal.ofReal_le_ofReal hz.le)⟩

end Shifts
