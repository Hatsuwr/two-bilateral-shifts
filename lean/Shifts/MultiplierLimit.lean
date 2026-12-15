import Shifts.Controlled
import Shifts.StrongLimit

/-! Summable multiplier-seminorm increments give a genuine unitary
limit and simultaneous quantitative bounds for both directions. -/

noncomputable section
namespace Shifts
open scoped InnerProductSpace
open Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {S : E ≃ₗᵢ[ℂ] E} {e : E}

/-- A simple shift has a dense set of multiplier inputs. -/
theorem denseRange_multiplierEval (he : FourierGenerator S e) :
    DenseRange (multiplierEval S e) := by
  intro x
  apply isClosed_closure.mem_of_tendsto (he x)
  refine Eventually.of_forall fun t => subset_closure ?_
  let A : E →L[ℂ] E := ∑ k ∈ t, ⟪(S ^ k) e, x⟫_ℂ • op (S ^ k)
  have hA : A ∈ shiftCommutant S := by
    apply (shiftCommutant S).sum_mem
    intro k _
    apply (shiftCommutant S).smul_mem
    intro z
    change (S ^ k * S) z = (S * S ^ k) z
    exact congrArg (fun U : E ≃ₗᵢ[ℂ] E => U z) (Commute.refl S |>.zpow_left k).eq
  refine ⟨⟨A, hA⟩, ?_⟩
  change A e = _
  simp only [A, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
  rfl

namespace StrongLimit

theorem multiplier_increment_bound (W : ℕ → E ≃ₗᵢ[ℂ] E) (d : ℕ → ℝ)
    (hf : ∀ k, multiplierSeminorm S e (op (W (k+1)) - op (W k)) ≤ d k)
    (B : shiftCommutant S) (k : ℕ) :
    dist (W k (B.val e)) (W (k+1) (B.val e)) ≤ d k * ‖B‖ := by
  rw [dist_comm, dist_eq_norm]
  exact (multiplier_bound S e _ B).trans (mul_le_mul_of_nonneg_right (hf k) (norm_nonneg _))

theorem multiplier_cauchy (W : ℕ → E ≃ₗᵢ[ℂ] E) (d : ℕ → ℝ)
    (hs : Summable d)
    (hf : ∀ k, multiplierSeminorm S e (op (W (k+1)) - op (W k)) ≤ d k)
    (x : E) (hx : x ∈ Set.range (multiplierEval S e)) :
    CauchySeq (fun n => W n x) := by
  obtain ⟨B, rfl⟩ := hx
  exact cauchySeq_of_dist_le_of_summable _ (multiplier_increment_bound W d hf B)
    (hs.mul_right ‖B‖)

/-- Pointwise convergence gives a multiplier-seminorm tail bound by
passing to the limit after evaluating at each multiplier. -/
theorem multiplier_tail (W : ℕ → E ≃ₗᵢ[ℂ] E) (d : ℕ → ℝ)
    (hs : Summable d)
    (hf : ∀ k, multiplierSeminorm S e (op (W (k+1)) - op (W k)) ≤ d k)
    (T : E ≃ₗᵢ[ℂ] E) (ht : ∀ x : E, Tendsto (fun k => W k x) atTop (𝓝 (T x)))
    (k : ℕ) :
    multiplierSeminorm S e (op T - op (W k)) ≤ ∑' j : ℕ, d (k+j) := by
  have hd (m : ℕ) : 0 ≤ d m := (apply_nonneg _ _).trans (hf m)
  apply multiplier_le S e _ (tsum_nonneg fun j => hd (k+j))
  intro B
  have h := dist_le_tsum_of_dist_le_of_tendsto _ (multiplier_increment_bound W d hf B)
    (hs.mul_right ‖B‖) (ht (B.val e)) k
  rw [dist_comm, dist_eq_norm, tsum_mul_right] at h
  exact h

/-- No prior existence of a limit is needed. Summable increments for
the operators and their inverses imply strong-star convergence, along
with tail estimates sufficient for extraction in every amplification. -/
theorem exists_of_multiplier [CompleteSpace E] (he : FourierGenerator S e)
    (W : ℕ → E ≃ₗᵢ[ℂ] E) (d : ℕ → ℝ) (hs : Summable d)
    (hf : ∀ k, multiplierSeminorm S e (op (W (k+1)) - op (W k)) ≤ d k)
    (hg : ∀ k, multiplierSeminorm S e (op (W (k+1)).symm - op (W k).symm) ≤ d k) :
    ∃ T : E ≃ₗᵢ[ℂ] E, StrongStar W T ∧
      ∀ k, multiplierSeminorm S e (op T - op (W k)) ≤ (∑' j : ℕ, d (k+j)) ∧
        multiplierSeminorm S e (op T.symm - op (W k).symm) ≤ ∑' j : ℕ, d (k+j) := by
  obtain ⟨T, hT⟩ := exists_of_dense W (denseRange_multiplierEval he)
    (multiplier_cauchy W d hs hf)
    (multiplier_cauchy (fun n => (W n).symm) d hs hg)
  exact ⟨T, hT, fun k => ⟨multiplier_tail W d hs hf T hT.1 k,
    multiplier_tail (fun n => (W n).symm) d hs hg T.symm hT.2 k⟩⟩

end StrongLimit
end Shifts
