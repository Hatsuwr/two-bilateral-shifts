import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Tactic

noncomputable section
namespace Shifts.A2GraphPerturbation
open scoped BigOperators
variable {I E F : Type*} [Fintype I]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem graph_displacement_sq (J : I → E →ₗᵢ[ℂ] F) (v : E) (δ : ℂ)
    (x y : PiLp 2 fun _ : I => F)
    (h : ∀ i, y i - x i = δ • J i v) :
    ‖y - x‖ ^ 2 = (Fintype.card I : ℝ) * (‖δ‖ * ‖v‖) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  have hh (i : I) : (y - x) i = δ • J i v := h i
  simp only [hh, norm_smul, LinearIsometry.norm_map]
  simp

theorem graph_displacement_bound (J : I → E →ₗᵢ[ℂ] F) (v : E) (δ : ℂ)
    (x y : PiLp 2 fun _ : I => F)
    (h : ∀ i, y i - x i = δ • J i v) :
    ‖y - x‖ = Real.sqrt (Fintype.card I : ℝ) * (‖δ‖ * ‖v‖) := by
  have hn : 0 ≤ (Fintype.card I : ℝ) := by positivity
  have hh := graph_displacement_sq J v δ x y h
  have hsq : (Real.sqrt (Fintype.card I : ℝ) * (‖δ‖ * ‖v‖))^2 =
      (Fintype.card I : ℝ) * (‖δ‖ * ‖v‖)^2 := by rw [mul_pow, Real.sq_sqrt hn]
  have hpos : 0 ≤ Real.sqrt (Fintype.card I : ℝ) * (‖δ‖ * ‖v‖) := by positivity
  nlinarith [norm_nonneg (y-x)]

#print axioms graph_displacement_sq
#print axioms graph_displacement_bound
theorem projected_displacement_le (J : I → E →ₗᵢ[ℂ] F) (v : E) (δ : ℂ)
    (x y : PiLp 2 fun _ : I => F)
    (P : Submodule ℂ (PiLp 2 fun _ : I => F)) [P.HasOrthogonalProjection] (hy : y ∈ P)
    (h : ∀ i, y i - x i = δ • J i v) :
    ‖x - (P.orthogonalProjection x : PiLp 2 fun _ : I => F)‖ ≤
      Real.sqrt (Fintype.card I : ℝ) * (‖δ‖ * ‖v‖) := by
  rw [Submodule.orthogonalProjection_minimal]
  have hlow : BddBelow (Set.range fun z : P => ‖x - (z : PiLp 2 fun _ : I => F)‖) :=
    ⟨0, by rintro z ⟨z',rfl⟩; positivity⟩
  have hh := ciInf_le hlow (⟨y,hy⟩ : P)
  exact hh.trans (by simpa only [norm_sub_rev x y] using (graph_displacement_bound J v δ x y h).le)

theorem simultaneous_small_scale (a b eps : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (heps : 0 < eps) :
    ∃ δ : ℝ, 0 < δ ∧ δ * a ≤ eps ∧ δ * b ≤ eps := by
  have hp : 0 < 1 + a + b := by linarith
  refine ⟨eps / (1 + a + b), div_pos heps hp, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ hp]
    exact mul_le_mul_of_nonneg_left (by linarith) heps.le
  · rw [div_mul_eq_mul_div, div_le_iff₀ hp]
    exact mul_le_mul_of_nonneg_left (by linarith) heps.le

#print axioms projected_displacement_le
#print axioms simultaneous_small_scale
end Shifts.A2GraphPerturbation
