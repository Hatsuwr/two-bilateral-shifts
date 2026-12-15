import Shifts.B5FieldSplit

noncomputable section
namespace Shifts
open Set Filter MeasureTheory
open scoped InnerProductSpace

/-- A continuous idempotent has a closed range, equal to its fixed space. -/
theorem b5_closed_range_of_idem (P : B5FibreOp) (h : P.comp P = P) :
    IsClosed ((LinearMap.range P.toLinearMap : Submodule ℂ B6CountableFibre) : Set B6CountableFibre) := by
  have hR : ((LinearMap.range P.toLinearMap : Submodule ℂ B6CountableFibre) : Set B6CountableFibre) =
      {v | P v = v} := by
    ext v
    constructor
    · rintro ⟨w,rfl⟩
      exact congrArg (fun Q : B5FibreOp => Q w) h
    · intro hv
      exact ⟨v,hv⟩
  rw [hR]
  exact isClosed_eq P.continuous continuous_id

/-- The images of the fixed standard Hilbert basis have dense span in
the range of a bounded idempotent. This is the countable family needed
by discrete Gram–Schmidt on each fibre. -/
theorem b5_projected_basis_total (P : B5FibreOp) (h : P.comp P = P)
    {v : B6CountableFibre} (hv : v ∈ LinearMap.range P.toLinearMap)
    (hz : ∀ j, ⟪P (b5_fibreBasis j),v⟫_ℂ = 0) : v = 0 := by
  have hd := b5_hilbertBasis_dense_span b5_fibreBasis
  have hl (x : B6CountableFibre) : ⟪P x,v⟫_ℂ = 0 := by
    have hc : IsClosed {u : B6CountableFibre | ⟪P u,v⟫_ℂ = 0} :=
      isClosed_eq (P.continuous.inner continuous_const) continuous_const
    apply hc.closure_subset_iff.mpr _ (hd x)
    intro u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨i,rfl⟩
      exact hz i
    · simp
    · intro u w _ _ hu hw
      change ⟪P u,v⟫_ℂ = 0 at hu
      change ⟪P w,v⟫_ℂ = 0 at hw
      change ⟪P (u+w),v⟫_ℂ = 0
      rw [map_add, inner_add_left,hu,hw,add_zero]
    · intro c u _ hu
      change ⟪P u,v⟫_ℂ = 0 at hu
      change ⟪P (c • u),v⟫_ℂ = 0
      rw [map_smul,inner_smul_left,hu,mul_zero]
  obtain ⟨w,hw⟩ := hv
  have he : P v = v := by
    change P w = v at hw
    rw [← hw]
    exact congrArg (fun Q : B5FibreOp => Q w) h
  exact inner_self_eq_zero.mp (by simpa only [he] using hl v)

end Shifts
