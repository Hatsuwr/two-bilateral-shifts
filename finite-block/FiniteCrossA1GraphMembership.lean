import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.ConjTranspose
import FiniteCrossA1Coordinates

namespace NousphereA1

open scoped InnerProductSpace

theorem mem_graph_cross_iff {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (g : ι → E) (x : E) :
    x ∈ (Submodule.span ℂ (Set.range g))ᗮ ↔ ∀ i, ⟪x, g i⟫_ℂ = 0 := by
  rw [Submodule.mem_orthogonal']
  constructor
  · intro h i
    exact h (g i) (Submodule.subset_span ⟨i,rfl⟩)
  · intro h y hy
    have hk : Submodule.span ℂ (Set.range g) ≤ LinearMap.ker (innerₛₗ ℂ x) := by
      apply Submodule.span_le.mpr
      rintro z ⟨j,rfl⟩
      exact LinearMap.mem_ker.mpr (h j)
    exact LinearMap.mem_ker.mp (hk hy)

theorem trace_graph_coefficient {m n r : ℕ}
    (Y : Fin r → Fin m → ℂ) (Z : Fin r → Fin n → ℂ)
    (X : Matrix (Fin m) (Fin n) ℂ) :
    Matrix.trace
      ((show Matrix (Fin m) (Fin n) ℂ from
        fun i j => ∑ t, Y t i * star (Z t j)).conjTranspose * X) =
        ∑ t : Fin r, ∑ j : Fin n, ∑ i : Fin m, (Z t j * star (Y t i)) * X i j := by
  classical
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  simp_rw [star_sum, star_mul, star_star, Finset.sum_mul]
  calc
    _ = ∑ j : Fin n, ∑ t : Fin r, ∑ i : Fin m, (Z t j * star (Y t i)) * X i j := by
      refine Finset.sum_congr rfl ?_
      intro j _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem rectHS_inner_eq_trace {m n : ℕ} (M X : Matrix (Fin m) (Fin n) ℂ) :
    ⟪rectHS M, rectHS X⟫_ℂ = Matrix.trace (M.conjTranspose * X) := by
  classical
  change ⟪(WithLp.equiv 2 _).symm (fun ij : Fin m × Fin n => M ij.1 ij.2),
    (WithLp.equiv 2 _).symm (fun ij : Fin m × Fin n => X ij.1 ij.2)⟫_ℂ = _
  rw [EuclideanSpace.inner_piLp_equiv_symm]
  change (∑ ij : Fin m × Fin n, X ij.1 ij.2 * star (M ij.1 ij.2)) =
    ∑ j : Fin n, ∑ i : Fin m, star (M i j) * X i j
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j _
  refine Finset.sum_congr rfl ?_
  intro i _
  exact mul_comm _ _


/-- In graph coordinates, the tested pure-cross matrices are precisely
the orthogonal complement of the span of the basis coefficient matrices. -/
theorem graph_cross_iff_pairings {m n r d e : ℕ}
    (Y : Fin e → Fin r → Fin m → ℂ)
    (Z : Fin d → Fin r → Fin n → ℂ)
    (X : Matrix (Fin m) (Fin n) ℂ) :
    rectHS X ∈ (Submodule.span ℂ (Set.range
      (fun (k : Fin e × Fin d) => rectHS (show Matrix (Fin m) (Fin n) ℂ from
        fun i j => ∑ t, Y k.1 t i * star (Z k.2 t j)))))ᗮ ↔
      ∀ k : Fin e, ∀ h : Fin d,
        (∑ t : Fin r, ∑ j : Fin n, ∑ i : Fin m,
          (Z h t j * star (Y k t i)) * X i j) = 0 := by
  rw [mem_graph_cross_iff]
  constructor
  · intro hx k h
    have hp := (inner_eq_zero_symm.mp (hx (k,h)))
    simpa only [rectHS_inner_eq_trace, trace_graph_coefficient] using hp
  · intro hx kh
    rcases kh with ⟨k,h⟩
    apply inner_eq_zero_symm.mp
    simpa only [rectHS_inner_eq_trace, trace_graph_coefficient] using hx k h


end NousphereA1
