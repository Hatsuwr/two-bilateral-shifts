import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Tactic

noncomputable section
namespace Shifts.A2BalancedPath
variable {L R H : Type*} [NormedAddCommGroup L] [NormedSpace ℂ L]
  [NormedAddCommGroup R] [NormedSpace ℂ R]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def balance (j : L →ₗᵢ[ℂ] H) (k : R →ₗᵢ[ℂ] H) (c : ℂ) (x : L) (y : R) : H :=
  c • (j x + k y)

theorem left_only_exact (j : L →ₗᵢ[ℂ] H) (k : R →ₗᵢ[ℂ] H)
    (c : ℂ) (x x' : L) (y : R) :
    ‖balance j k c x y - balance j k c x' y‖ = ‖c‖ * ‖x-x'‖ := by
  have h : balance j k c x y - balance j k c x' y = c • j (x-x') := by
    unfold balance
    rw [← smul_sub, map_sub]
    congr 1
    abel
  rw [h, norm_smul, j.norm_map]

theorem right_only_exact (j : L →ₗᵢ[ℂ] H) (k : R →ₗᵢ[ℂ] H)
    (c : ℂ) (x : L) (y y' : R) :
    ‖balance j k c x y - balance j k c x y'‖ = ‖c‖ * ‖y-y'‖ := by
  simpa only [balance, add_comm] using left_only_exact k j c y y' x

theorem projected_left_path (P : Submodule ℂ H) [P.HasOrthogonalProjection]
    (j : L →ₗᵢ[ℂ] H) (k : R →ₗᵢ[ℂ] H) (c : ℂ) (x x' : L) (y : R)
    (h : balance j k c x' y ∈ P) :
    ‖balance j k c x y - (P.orthogonalProjection (balance j k c x y) : H)‖ ≤
      ‖c‖ * ‖x-x'‖ := by
  rw [Submodule.orthogonalProjection_minimal]
  have hb : BddBelow (Set.range fun z : P => ‖balance j k c x y - (z : H)‖) :=
    ⟨0, by rintro _ ⟨_,rfl⟩; positivity⟩
  exact (ciInf_le hb ⟨_,h⟩).trans (left_only_exact j k c x x' y).le

theorem projected_right_path (P : Submodule ℂ H) [P.HasOrthogonalProjection]
    (j : L →ₗᵢ[ℂ] H) (k : R →ₗᵢ[ℂ] H) (c : ℂ) (x : L) (y y' : R)
    (h : balance j k c x y' ∈ P) :
    ‖balance j k c x y - (P.orthogonalProjection (balance j k c x y) : H)‖ ≤
      ‖c‖ * ‖y-y'‖ := by
  have h' : balance k j c y' x ∈ P := by simpa only [balance, add_comm] using h
  simpa only [balance, add_comm] using projected_left_path P k j c y y' x h'

#print axioms projected_left_path
#print axioms projected_right_path
end Shifts.A2BalancedPath
