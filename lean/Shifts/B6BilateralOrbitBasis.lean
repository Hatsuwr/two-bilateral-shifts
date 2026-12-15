import Shifts.Wandering
import Mathlib.Analysis.InnerProductSpace.l2Space

noncomputable section
namespace Shifts
open Set
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A bilateral wandering-space model with a natural-number-indexed
Hilbert basis gives the explicit shift basis indexed by ℤ × ℕ. -/
theorem b6_bilateral_orbit_basis {T : E ≃ₗᵢ[ℂ] E}
    {K : Submodule ℂ E} (hK : Wold.IsBilateralWith T K) (b : HilbertBasis ℕ ℂ K) :
    ∃ B : HilbertBasis (ℤ × ℕ) ℂ E, ∀ i j, T (B (i,j)) = B (i+1,j) := by
  let v (p : ℤ × ℕ) : E := (T ^ p.1) (b p.2 : E)
  let c := b.orthonormal.comp_linearIsometry K.subtypeₗᵢ
  have hv : Orthonormal ℂ v := by
    constructor
    · intro p
      change ‖(T ^ p.1) (b p.2 : E)‖ = 1
      rw [(T ^ p.1).norm_map]
      exact c.1 p.2
    · rintro ⟨i, j⟩ ⟨k, l⟩ hij
      change ⟪(T ^ i) (b j : E), (T ^ k) (b l : E)⟫_ℂ = 0
      by_cases hik : i = k
      · subst k
        rw [LinearIsometryEquiv.inner_map_map]
        exact c.2 (show j ≠ l from fun h => hij (Prod.ext rfl h))
      · exact hK.2.1 _ (b j).property _ (b l).property _ _ hik
  let W := Submodule.span ℂ (range v)
  have hsub (i : ℤ) : K.map ((T ^ i).toLinearEquiv : E →ₗ[ℂ] E) ≤ W.topologicalClosure := by
    let L := ((T ^ i).toLinearEquiv : E →ₗ[ℂ] E).comp K.subtype
    have hL : Continuous L := (T ^ i).continuous.comp continuous_subtype_val
    have hb : Submodule.span ℂ (range b) ≤ W.topologicalClosure.comap L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact W.le_topologicalClosure (Submodule.subset_span (mem_range_self (i,j)))
    have hc := (Submodule.span ℂ (range b)).topologicalClosure_minimal hb
      (W.isClosed_topologicalClosure.preimage hL)
    rw [b.dense_span] at hc
    rintro _ ⟨y, hy, rfl⟩
    exact hc (show (⟨y, hy⟩ : K) ∈ (⊤ : Submodule ℂ K) from Submodule.mem_top)
  have hd : Dense (W.topologicalClosure : Set E) := hK.2.2.mono (show (⨆ i : ℤ, K.map ((T ^ i).toLinearEquiv : E →ₗ[ℂ] E)) ≤ W.topologicalClosure from iSup_le hsub)
  have hW : ⊤ ≤ W.topologicalClosure := by
    intro x _
    have hx := hd x
    rwa [W.isClosed_topologicalClosure.closure_eq] at hx
  let B := HilbertBasis.mk hv hW
  refine ⟨B, ?_⟩
  intro i j
  change T ((HilbertBasis.mk hv hW) (i,j)) = (HilbertBasis.mk hv hW) (i+1,j)
  rw [show (HilbertBasis.mk hv hW) (i,j) = v (i,j) from congrFun (HilbertBasis.coe_mk hv hW) _,
    show (HilbertBasis.mk hv hW) (i+1,j) = v (i+1,j) from congrFun (HilbertBasis.coe_mk hv hW) _]
  change T ((T ^ i) (b j : E)) = (T ^ (i+1)) (b j : E)
  rw [zpow_add, zpow_one, ← (Commute.self_zpow T i).eq]
  rfl

end Shifts
