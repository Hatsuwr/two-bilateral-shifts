import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Logic.Denumerable

noncomputable section
namespace Shifts
open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι : Type*}

theorem b6_countable_of_orthonormal [TopologicalSpace.SeparableSpace E]
    {v : ι → E} (hv : Orthonormal ℂ v) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint
    (s := fun i => Metric.ball (v i) (1/2)) ?_ (fun _ => Metric.isOpen_ball)
    (fun _ => Metric.nonempty_ball.mpr (by norm_num))
  intro i j hij
  refine Set.disjoint_left.mpr ?_
  intro y hi hj
  have hlt : dist (v i) (v j) < 1 := by
    calc
      dist (v i) (v j) ≤ dist (v i) y + dist y (v j) := dist_triangle _ _ _
      _ < 1 := by
        rw [dist_comm (v i) y]
        have hi' := Metric.mem_ball.mp hi
        have hj' := Metric.mem_ball.mp hj
        linarith
  rw [dist_eq_norm] at hlt
  have hsq : ‖v i - v j‖ ^ 2 = 2 := by
    rw [@norm_sub_sq ℂ, hv.1 i, hv.1 j, hv.2 hij]
    norm_num
  nlinarith [norm_nonneg (v i - v j)]

/-- A norm-closed infinite-dimensional subspace of a separable complex
Hilbert space has an explicit natural-number-indexed Hilbert basis. -/
theorem b6_nat_hilbertBasis_of_closed [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (K : Submodule ℂ E) (hclosed : IsClosed (K : Set E)) (hinf : ¬ FiniteDimensional ℂ K) :
    Nonempty (HilbertBasis ℕ ℂ K) := by
  classical
  letI : CompleteSpace K := hclosed.completeSpace_coe
  obtain ⟨s, b, _⟩ := exists_hilbertBasis ℂ K
  letI : Countable s := b6_countable_of_orthonormal (b.orthonormal.comp_linearIsometry K.subtypeₗᵢ)
  haveI : Infinite s := by
    rw [← not_finite_iff_infinite]
    intro hf
    letI : Fintype s := Fintype.ofFinite s
    exact hinf (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)
  obtain ⟨e⟩ : Nonempty (ℕ ≃ s) := inferInstance
  have h : Set.range (b ∘ e) = Set.range b := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e i, rfl⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨j, rfl⟩ := e.surjective i
      exact ⟨j, rfl⟩
  refine ⟨HilbertBasis.mk (b.orthonormal.comp _ e.injective) ?_⟩
  rw [h]
  exact le_of_eq b.dense_span.symm

end Shifts
