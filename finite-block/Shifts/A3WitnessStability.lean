import Shifts.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

noncomputable section
namespace Shifts
open Set Filter
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def a3ProjectedSequence (D : ℕ → Submodule ℂ H) [∀ n, CompleteSpace (D n)]
    (z : H) : ℕ → H :=
  Nat.rec z (fun n w => (D (n + 1)).orthogonalProjection w)

theorem a3ProjectedSequence_mem (D : ℕ → Submodule ℂ H) [∀ n, CompleteSpace (D n)]
    {z : H} (hz : z ∈ D 0) (n : ℕ) : a3ProjectedSequence D z n ∈ D n := by
  cases n with
  | zero => exact hz
  | succ n => exact ((D (n + 1)).orthogonalProjection (a3ProjectedSequence D z n)).property

theorem a3ProjectedSequence_norm_le (D : ℕ → Submodule ℂ H)
    [∀ n, CompleteSpace (D n)] (z : H) (n : ℕ) :
    ‖a3ProjectedSequence D z n‖ ≤ ‖z‖ := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    change ‖(D (n + 1)).orthogonalProjection (a3ProjectedSequence D z n)‖ ≤ ‖z‖
    calc
      _ ≤ ‖(D (n + 1)).orthogonalProjection‖ * ‖a3ProjectedSequence D z n‖ :=
        (D (n + 1)).orthogonalProjection.le_opNorm _
      _ ≤ 1 * ‖a3ProjectedSequence D z n‖ :=
        mul_le_mul_of_nonneg_right (D (n + 1)).orthogonalProjection_norm_le (norm_nonneg _)
      _ ≤ _ := by simpa only [one_mul] using ih

theorem a3ProjectedSequence_limit (D : ℕ → Submodule ℂ H) [∀ n, CompleteSpace (D n)]
    {z : H} (hz : z ∈ D 0) (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n)
    (hs : Summable δ)
    (hstep : ∀ n w, w ∈ D n → ‖w - (D (n + 1)).orthogonalProjection w‖ ≤ δ n * ‖w‖) :
    ∃ u, Tendsto (a3ProjectedSequence D z) atTop (𝓝 u) ∧
      dist z u ≤ (∑' n, δ n) * ‖z‖ := by
  let d := fun n => δ n * ‖z‖
  have hd : Summable d := hs.mul_right _
  have hbound n : dist (a3ProjectedSequence D z n) (a3ProjectedSequence D z n.succ) ≤ d n := by
    rw [dist_eq_norm]
    change ‖a3ProjectedSequence D z n - (D (n + 1)).orthogonalProjection
      (a3ProjectedSequence D z n)‖ ≤ _
    exact (hstep n _ (a3ProjectedSequence_mem D hz n)).trans
      (mul_le_mul_of_nonneg_left (a3ProjectedSequence_norm_le D z n) (hδ n))
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable d hbound hd)
  refine ⟨u, hu, ?_⟩
  have hb := dist_le_tsum_of_dist_le_of_tendsto₀ d hbound hd hu
  rwa [show a3ProjectedSequence D z 0 = z from rfl, show (∑' n, d n) = (∑' n, δ n) * ‖z‖
    from tsum_mul_right] at hb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {r : ℕ}

/-- Perturbing an orthonormal frame by less than one in tuple L² preserves
independence. This compares against the coefficient energy, not each coordinate. -/
theorem a3_independent_of_frame_energy_lt_one {x y : Fin r → E}
    (hx : Orthonormal ℂ x) (hclose : (∑ i, ‖x i - y i‖ ^ 2) < 1) :
    LinearIndependent ℂ y := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hy i
  by_contra hi
  let S := ∑ j, ‖c j‖ ^ 2
  have hS : 0 < S := by
    have h : ‖c i‖ ^ 2 ≤ S :=
      Finset.single_le_sum (fun j _ => sq_nonneg ‖c j‖) (Finset.mem_univ i)
    exact (pow_pos (norm_pos_iff.mpr hi) 2).trans_le h
  have hinit : ‖∑ j, c j • x j‖ ^ 2 = S := by
    simpa only [S, LinearIsometry.toSpanSingleton_apply] using
      hx.orthogonalFamily.norm_sum c Finset.univ
  have hdiff : (∑ j, c j • x j) = ∑ j, c j • (x j - y j) := by
    simp only [smul_sub, Finset.sum_sub_distrib, hy, sub_zero]
  have htri : ‖∑ j, c j • (x j - y j)‖ ≤ ∑ j, ‖c j‖ * ‖x j - y j‖ := by
    simpa only [norm_smul] using norm_sum_le Finset.univ (fun j => c j • (x j - y j))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j => ‖c j‖) (fun j => ‖x j - y j‖)
  have hle : S ≤ S * (∑ j, ‖x j - y j‖ ^ 2) := by
    rw [hdiff] at hinit
    nth_rw 1 [← hinit]
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
  exact (not_lt_of_ge hle) (by simpa only [mul_one] using mul_lt_mul_of_pos_left hclose hS)

/-- L² mask for Lean hierarchical witnesses: the orthonormal seed survives the
limit as soon as the full tuple distance is less than one. -/
theorem a3_independent_of_l2_dist_lt_one
    (x y : PiLp 2 (fun _ : Fin r => E)) (hx : Orthonormal ℂ (fun i => x i))
    (h : dist x y < 1) : LinearIndependent ℂ (fun i => y i) := by
  apply a3_independent_of_frame_energy_lt_one hx
  rw [dist_eq_norm] at h
  have hsq : ‖x - y‖ ^ 2 < 1 := by nlinarith [norm_nonneg (x - y)]
  rw [PiLp.norm_sq_eq_of_L2] at hsq
  exact hsq

/-- A tuple limit lying within a radius strictly smaller than its seed norm
cannot vanish. -/
theorem a3_projected_limit_nonzero (z u : H) (h : dist z u < ‖z‖) : u ≠ 0 := by
  intro hz
  subst u
  exact (lt_irrefl ‖z‖) (by simpa only [dist_zero_right] using h)

end Shifts

#print axioms Shifts.a3ProjectedSequence_mem
#print axioms Shifts.a3ProjectedSequence_norm_le
#print axioms Shifts.a3ProjectedSequence_limit
#print axioms Shifts.a3_independent_of_frame_energy_lt_one
#print axioms Shifts.a3_independent_of_l2_dist_lt_one
#print axioms Shifts.a3_projected_limit_nonzero
