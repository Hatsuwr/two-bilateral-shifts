import Shifts.A3SimultaneousDescendantsRectangular
import Shifts.A3ProjectionLoss

noncomputable section
namespace A3DescendantEnergy
open scoped InnerProductSpace

variable {E H ι κ η : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [Fintype ι] [Fintype κ] [Fintype η]

theorem terminal_projection_norm_le (K : Submodule ℂ H) [CompleteSpace K] (x : H) :
    ‖K.orthogonalProjection x‖ ≤ ‖x‖ :=
  (K.orthogonalProjection.le_opNorm x).trans
    ((mul_le_mul_of_nonneg_right K.orthogonalProjection_norm_le (norm_nonneg x)).trans_eq
      (one_mul _))

theorem terminal_projection_reduces_deviation (K : Submodule ℂ H) [CompleteSpace K]
    (x : H) (z : K) : ‖K.orthogonalProjection x - z‖ ≤ ‖x - (z : H)‖ := by
  calc
    _ = ‖K.orthogonalProjection (x - (z : H))‖ := by
      rw [map_sub,K.orthogonalProjection_mem_subspace_eq_self]
    _ ≤ _ := terminal_projection_norm_le K _

theorem terminal_projection_bessel (K : Submodule ℂ H) [CompleteSpace K]
    (v : κ → H) (hv : Shifts.A3Bessel v) :
    Shifts.A3Bessel (fun i => K.orthogonalProjection (v i)) := by
  intro z
  simp_rw [K.inner_orthogonalProjection_eq_of_mem_right]
  exact hv (z : H)

/-- At a late terminal stage, first project the ambient tests into K.
This can only decrease their distances to the earlier balanced copy centers.
Thus the two-frame good-set count applies with the same energy budget. -/
theorem terminal_projected_good_descendants (K : Submodule ℂ H) [CompleteSpace K]
    (U : ι → E →ₗᵢ[ℂ] K)
    (hU : OrthogonalFamily ℂ (fun _ : ι => E) U) (c : ℂ) (hc : c ≠ 0)
    (hn : ‖c⁻¹‖ ^ 2 = Fintype.card ι)
    (x : κ → H) (y : η → H) (a : κ → E) (b : η → E)
    (hclose : ((∑ j, ‖x j - ((c • ∑ i, U i (a j) : K) : H)‖ ^ 2) +
        ∑ j, ‖y j - ((c • ∑ i, U i (b j) : K) : H)‖ ^ 2) < 1/4096) :
    (Fintype.card ι : ℝ)/2 ≤
      ((Finset.univ.filter fun i : ι =>
        (∑ j, ‖c⁻¹ • ContinuousLinearMap.adjoint (U i).toContinuousLinearMap
          (K.orthogonalProjection (x j)) - a j‖ ^ 2) < 1/256 ∧
        (∑ j, ‖c⁻¹ • ContinuousLinearMap.adjoint (U i).toContinuousLinearMap
          (K.orthogonalProjection (y j)) - b j‖ ^ 2) < 1/256).card : ℝ) := by
  apply simultaneous_good_descendants_rectangular U hU c hc hn
    (fun j => K.orthogonalProjection (x j)) (fun j => K.orthogonalProjection (y j)) a b
  refine lt_of_le_of_lt (add_le_add ?_ ?_) hclose
  · refine Finset.sum_le_sum fun j _ => ?_
    exact pow_le_pow_left₀ (norm_nonneg _) (terminal_projection_reduces_deviation K _ _) 2
  · refine Finset.sum_le_sum fun j _ => ?_
    exact pow_le_pow_left₀ (norm_nonneg _) (terminal_projection_reduces_deviation K _ _) 2

/-- A compatible ambient extension has exactly the terminal projected pairing.
No adjoint intertwining is needed for this scalar identity. -/
theorem terminal_pair_eq_of_extension {m n : ℕ} (K : Submodule ℂ H) [CompleteSpace K]
    (B : K →L[ℂ] K) (A : H →L[ℂ] H)
    (hA : ∀ z : K, A (z : H) = (B z : H)) (w : Fin m × Fin n → ℂ)
    (X : Fin m → H) (Y : Fin n → H) :
    Shifts.a3WeightedPair w A (fun i => ↑(K.orthogonalProjection (X i)))
      (fun i => ↑(K.orthogonalProjection (Y i))) =
    Shifts.a3WeightedPair w B (fun i => K.orthogonalProjection (X i))
      (fun i => K.orthogonalProjection (Y i)) := by
  unfold Shifts.a3WeightedPair
  apply Finset.sum_congr rfl
  intro p hp
  rw [hA]
  rfl

end A3DescendantEnergy

#print axioms A3DescendantEnergy.terminal_projection_norm_le
#print axioms A3DescendantEnergy.terminal_projection_reduces_deviation
#print axioms A3DescendantEnergy.terminal_projection_bessel
#print axioms A3DescendantEnergy.terminal_projected_good_descendants

#print axioms A3DescendantEnergy.terminal_pair_eq_of_extension
