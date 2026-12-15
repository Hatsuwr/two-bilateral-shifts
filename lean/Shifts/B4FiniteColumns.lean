import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! Tern #11096. Finite-column bounds without measurable choice over a Hilbert basis. -/
namespace Shifts.B4

open Filter MeasureTheory
open scoped InnerProductSpace

theorem finite_wandering_columns_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (s t : ℕ)
    (u : Fin t → X → EuclideanSpace ℂ (Fin s))
    (h : ∀ i j, ∀ᵐ x ∂μ,
      ⟪u i x, u j x⟫_ℂ = if i = j then 1 else 0) : t ≤ s := by
  classical
  have h' : ∀ᵐ x ∂μ, ∀ i j,
      ⟪u i x, u j x⟫_ℂ = if i = j then 1 else 0 := by
    simpa only [ae_all_iff] using h
  obtain ⟨x,hx⟩ := h'.exists
  have ho : Orthonormal ℂ (fun i => u i x) := orthonormal_iff_ite.mpr hx
  simpa [finrank_euclideanSpace_fin] using ho.linearIndependent.fintype_card_le_finrank

theorem not_rank_ge_succ_of_no_on_family
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (s : ℕ)
    (stop : ∀ u : Fin (s+1) → E, ¬ Orthonormal ℂ u) :
    ¬ ((s+1 : ℕ) : Cardinal) ≤ Module.rank ℂ E := by
  classical
  intro h
  obtain ⟨t,ht,hli⟩ := exists_finset_linearIndependent_of_le_rank h
  let e := (Finset.equivFinOfCardEq ht).symm
  have hv : LinearIndependent ℂ (fun x : ↥t => (x : E)) := by
    simpa [LinearIndepOn] using hli
  have hf := hv.comp e e.injective
  exact stop _ (gramSchmidt_orthonormal hf)

end Shifts.B4
