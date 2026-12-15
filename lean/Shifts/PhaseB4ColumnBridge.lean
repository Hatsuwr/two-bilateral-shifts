import Shifts.PhaseB4FrameCoordinate
import Shifts.B4Span

noncomputable section
namespace Shifts
open MeasureTheory Polynomial
open scoped ENNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {n : ℕ} {S : E ≃ₗᵢ[ℂ] E} {e : E} {M : Submodule ℂ (Fin n → E)}

def phaseDiagColumn (A : E →L[ℂ] E) (w : B4.Amp n E) : B4.Amp n E :=
  (WithLp.linearEquiv 2 ℂ (Fin n → E)).symm (fun i => A (w i))

theorem phaseDiagColumn_preserves (V : E →L[ℂ] E) (hV : Preserves M V)
    {w : B4.Amp n E} (hw : w ∈ hilbertCopy M) :
    phaseDiagColumn V w ∈ hilbertCopy M :=
  hV _ hw

theorem phaseDiagColumn_dist_sq (V U : E →L[ℂ] E) (w : B4.Amp n E) :
    (dist (phaseDiagColumn U w) (phaseDiagColumn V w))^2 =
      ∑ i, ‖(V-U) (w i)‖^2 := by
  have hN (x : B4.Amp n E) : ‖x‖^2 = ∑ i, ‖x i‖^2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), PiLp.inner_apply]
    change (∑ i, ⟪x i, x i⟫_ℂ).re = _
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl (fun i _ => (norm_sq_eq_re_inner (𝕜 := ℂ) (x i)).symm)
  rw [dist_eq_norm, hN]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ‖U (w i) - V (w i)‖^2 = ‖V (w i) - U (w i)‖^2
  rw [norm_sub_rev]

theorem phaseB4_column_dist_le
    (he : FourierGenerator S e) (hu : ‖e‖ = 1) (hs : Preserves M (op S))
    {w : B4.Amp n E} (hw : w ∈ Wold.wander (ampShift S n) (hilbertCopy M))
    (hn : ‖w‖ = 1) {V U : E →L[ℂ] E} {b ε : ℝ}
    (hb : multiplierSeminorm S e (V-U) ≤ b) (hε : 0 ≤ ε) (hbudget : (n : ℝ)*b^2 ≤ ε^2) :
    dist (phaseDiagColumn U w) (phaseDiagColumn V w) ≤ ε := by
  apply (sq_le_sq₀ dist_nonneg hε).1
  rw [phaseDiagColumn_dist_sq]
  exact (B4.column_error he hu hs hw hn hb).trans hbudget

/-- The extractor estimate and forward preservation yield the exact B2
polynomial-distance bound in a unit wandering row coordinate. -/
theorem phaseB4_recovered_entry_near
    (he : FourierGenerator S e) (hu : ‖e‖ = 1) (hs : Preserves M (op S))
    {w v : B4.Amp n E}
    (hw : w ∈ Wold.wander (ampShift S n) (hilbertCopy M)) (hn : ‖w‖ = 1)
    (hv : v ∈ Wold.wander (ampShift S n) (hilbertCopy M)) (hvn : ‖v‖ = 1)
    {V U : E →L[ℂ] E} (hV : Preserves M V) {b ε : ℝ}
    (hb : multiplierSeminorm S e (V-U) ≤ b) (hε : 0 < ε)
    (hbudget : (n : ℝ)*b^2 ≤ ε^2) :
    let Y := ampShift S n
    let L := phaseBesselCoordinate (fun k : ℤ => (Y^k) v)
      (phaseWandering_orbit_orthonormal Y (hilbertCopy M) (fun _ hx => hs _ hx) hv hvn)
    ∃ P : ℂ[X], dist (L (phaseDiagColumn U w)) (phaseAnalyticEvalLp P) ≤ 2*ε := by
  exact phaseWandering_recovered_near_analytic (ampShift S n) (hilbertCopy M)
    (fun _ hx => hs _ hx) hv hvn (phaseDiagColumn_preserves _ hV hw.1) hε
    (phaseB4_column_dist_le he hu hs hw hn hb hε.le hbudget)

end Shifts
