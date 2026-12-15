import Shifts.Models
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! The Fourier definition of a simple shift agrees with the intrinsic
one-dimensional wandering-space definition. -/

noncomputable section
namespace Shifts
open Set
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem simpleShift_iff_rank_one (S : H ≃ₗᵢ[ℂ] H) :
    SimpleShift S ↔ ∃ K : Submodule ℂ H, Wold.IsBilateralWith S K ∧ Module.finrank ℂ K = 1 := by
  constructor
  · rintro ⟨e, hu, he⟩
    exact he.simple hu
  rintro ⟨K, hK, hk⟩
  obtain ⟨y, hy, _⟩ := finrank_eq_one_iff'.mp hk
  let w := (‖y‖ : ℂ)⁻¹ • y
  have hn : ‖w‖ = 1 := by simp [w, norm_smul, hy]
  have hne : w ≠ 0 := fun h => by simp [h] at hn
  let v : ℤ → H := fun k => (S ^ k) (w : H)
  have hv : Orthonormal ℂ v := by
    refine ⟨fun i => ?_, fun i j hij => hK.2.1 _ w.property _ w.property i j hij⟩
    exact ((S ^ i).norm_map _).trans hn
  let M := Submodule.span ℂ (range v)
  have hle (i : ℤ) : K.map ((S ^ i).toLinearEquiv : H →ₗ[ℂ] H) ≤ M := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' w hne).mp hk ⟨x,hx⟩
    have he : c • (w : H) = x := congrArg Subtype.val hc
    change (S ^ i) x ∈ M
    rw [← he, map_smul]
    exact M.smul_mem _ (Submodule.subset_span (mem_range_self i))
  have hd : Dense (M : Set H) := hK.2.2.mono (show (⨆ i : ℤ,
    K.map ((S ^ i).toLinearEquiv : H →ₗ[ℂ] H)) ≤ M from iSup_le hle)
  have htop : ⊤ ≤ M.topologicalClosure := fun x _ => hd x
  let b := HilbertBasis.mk hv htop
  have hb (k : ℤ) : b k = (S ^ k) (w : H) := congrFun (HilbertBasis.coe_mk hv htop) k
  refine ⟨(w : H), hn, fun x => ?_⟩
  simpa only [HilbertBasis.repr_apply_apply, hb] using b.hasSum_repr x

end Shifts
