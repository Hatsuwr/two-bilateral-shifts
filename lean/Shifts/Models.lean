import Shifts.Threshold
import Shifts.Multiplicity

/-! Intrinsic shift models and a precise target. All definitions use the same
complex Hilbert space for both generators and all simultaneous inputs. -/

noncomputable section
namespace Shifts
open scoped InnerProductSpace
open Set Filter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {S : E ≃ₗᵢ[ℂ] E} {e : E}

/-- A unit Fourier generator has orthonormal iterates. The term at i already
uses all the Parseval mass of the i-th basis vector. -/
theorem FourierGenerator.orthonormal (he : FourierGenerator S e) (hu : ‖e‖ = 1) :
    Orthonormal ℂ (fun i : ℤ => (S ^ i) e) := by
  refine ⟨fun i => by rw [(S ^ i).norm_map, hu], ?_⟩
  intro i j hij
  have hs := he.parseval ((S ^ j) e)
  have h := hs.summable.sum_le_tsum ({i,j} : Finset ℤ) (fun _ _ => sq_nonneg _)
  rw [hs.tsum_eq, Finset.sum_pair hij, inner_self_eq_norm_sq_to_K, (S ^ j).norm_map, hu]
    at h
  simp only [map_one, one_pow, norm_one, add_le_iff_nonpos_left] at h
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))

theorem FourierGenerator.simple (he : FourierGenerator S e) (hu : ‖e‖ = 1) :
    ∃ K : Submodule ℂ E, Wold.IsBilateralWith S K ∧ Module.finrank ℂ K = 1 := by
  let K := Submodule.span ℂ ({e} : Set E)
  have hne : e ≠ 0 := fun h => by simp [h] at hu
  refine ⟨K, ⟨K.closed_of_finiteDimensional, ?_, ?_⟩, finrank_span_singleton hne⟩
  · intro x hx y hy i j hij
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hy
    have h : ⟪(S ^ i) e, (S ^ j) e⟫_ℂ = 0 := (he.orthonormal hu).2 hij
    rw [map_smul, map_smul, inner_smul_left, inner_smul_right, h, mul_zero, mul_zero]
  · intro x
    let M := ⨆ i : ℤ, K.map ((S ^ i).toLinearEquiv : E →ₗ[ℂ] E)
    change x ∈ closure (M : Set E)
    apply isClosed_closure.mem_of_tendsto (he x)
    refine Eventually.of_forall fun t => subset_closure (M.sum_mem ?_)
    intro i _
    apply M.smul_mem
    exact (le_iSup (fun k : ℤ => K.map ((S ^ k).toLinearEquiv : E →ₗ[ℂ] E)) i)
      (Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self e))

theorem FourierGenerator.infinite (he : FourierGenerator S e) (hu : ‖e‖ = 1) :
    ¬ FiniteDimensional ℂ E := by
  intro h
  exact Module.Finite.not_linearIndependent_of_infinite _ (he.orthonormal hu).linearIndependent

/-- Infinite multiplicity in an intrinsic orthogonal shift model. On a separable
space the multiplicity is countable. -/
def InfiniteShift (T : E ≃ₗᵢ[ℂ] E) : Prop :=
  ∃ K : Submodule ℂ E, Wold.IsBilateralWith T K ∧ ¬ FiniteDimensional ℂ K

/-- The multiplicity-one hypothesis expressed by Fourier reconstruction. -/
def SimpleShift (S : E ≃ₗᵢ[ℂ] E) : Prop :=
  ∃ e : E, ‖e‖ = 1 ∧ FourierGenerator S e

/-- The target for any given ambient Hilbert space.
*Definition only.* The existence assertion is not an available lemma. -/
def ShiftSeparation (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Prop :=
  ∀ S : H ≃ₗᵢ[ℂ] H, SimpleShift S → ∀ n : ℕ, 1 ≤ n →
    ∃ T : H ≃ₗᵢ[ℂ] H, InfiniteShift T ∧ ExactOrder S T n

theorem adjoint_op [CompleteSpace E] (U : E ≃ₗᵢ[ℂ] E) :
    ContinuousLinearMap.adjoint (op U) = op U.symm := by
  ext x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact U.inner_map_eq_flip _ _

end Shifts
