import Shifts.PhaseWanderingHardyTransfer

noncomputable section
namespace Shifts
open Polynomial
open scoped InnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private def phaseBesselCoeffs (w : ℤ → E) (hw : Orthonormal ℂ w) (v : E) :
    lp (fun _ : ℤ => ℂ) 2 :=
  ⟨fun k => ⟪w k, v⟫_ℂ, memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hw.inner_products_summable v)⟩

def phaseBesselCoordinate (w : ℤ → E) (hw : Orthonormal ℂ w) (v : E) : PhaseL2 :=
  circleFourierBasis.repr.symm (phaseBesselCoeffs w hw v)

theorem phaseBesselCoordinate_coeff (w : ℤ → E) (hw : Orthonormal ℂ w) (k : ℤ) (v : E) :
    ⟪circleFourierBasis k, phaseBesselCoordinate w hw v⟫_ℂ = ⟪w k, v⟫_ℂ := by
  rw [← HilbertBasis.repr_apply_apply]
  unfold phaseBesselCoordinate
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem phaseBesselCoordinate_sub (w : ℤ → E) (hw : Orthonormal ℂ w) (v u : E) :
    phaseBesselCoordinate w hw (v-u) = phaseBesselCoordinate w hw v - phaseBesselCoordinate w hw u := by
  unfold phaseBesselCoordinate
  rw [← map_sub]
  congr 1
  ext k
  change ⟪w k, v-u⟫_ℂ = ⟪w k, v⟫_ℂ - ⟪w k, u⟫_ℂ
  exact inner_sub_right _ _ _

theorem phaseBesselCoordinate_norm_le (w : ℤ → E) (hw : Orthonormal ℂ w) (v : E) :
    ‖phaseBesselCoordinate w hw v‖ ≤ ‖v‖ := by
  unfold phaseBesselCoordinate
  rw [LinearIsometryEquiv.norm_map]
  have hn := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) (phaseBesselCoeffs w hw v)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hn
  have hh := hw.tsum_inner_products_le v
  change (∑' k : ℤ, ‖phaseBesselCoeffs w hw v k‖^2) ≤ ‖v‖^2 at hh
  rw [← hn] at hh
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hh

theorem phaseBesselCoordinate_lipschitz (w : ℤ → E) (hw : Orthonormal ℂ w) :
    LipschitzWith 1 (phaseBesselCoordinate w hw) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro v u
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← phaseBesselCoordinate_sub]
  exact phaseBesselCoordinate_norm_le w hw (v-u)


theorem phaseWandering_orbit_orthonormal
    (Y : E ≃ₗᵢ[ℂ] E) (M : Submodule ℂ E) (hi : ∀ v ∈ M, Y v ∈ M)
    {w : E} (hw : w ∈ Wold.wander Y M) (hn : ‖w‖ = 1) :
    Orthonormal ℂ (fun k : ℤ => (Y^k) w) := by
  refine ⟨fun k => by simp [hn], fun i j hij => ?_⟩
  exact Wold.inner_translate_zero Y M hi hw hw hij

theorem phaseWandering_recovered_near_analytic
    (Y : E ≃ₗᵢ[ℂ] E) (M : Submodule ℂ E) (hi : ∀ v ∈ M, Y v ∈ M)
    {w : E} (hw : w ∈ Wold.wander Y M) (hn : ‖w‖ = 1)
    {v u : E} (hu : u ∈ M) {ε : ℝ} (hε : 0 < ε) (hvu : dist v u ≤ ε) :
    let L := phaseBesselCoordinate (fun k : ℤ => (Y^k) w) (phaseWandering_orbit_orthonormal Y M hi hw hn)
    ∃ P : ℂ[X], dist (L v) (phaseAnalyticEvalLp P) ≤ 2*ε := by
  let b : ℤ → E := fun k => (Y^k) w
  let hb := phaseWandering_orbit_orthonormal Y M hi hw hn
  exact phaseWandering_coordinate_analytic_near Y M hi hw
    (phaseBesselCoordinate b hb) (phaseBesselCoordinate_coeff b hb)
      (phaseBesselCoordinate_lipschitz b hb) hu hε hvu

end Shifts
