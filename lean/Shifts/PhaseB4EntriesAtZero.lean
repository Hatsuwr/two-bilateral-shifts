import Shifts.PhaseB4ConcreteApprox

noncomputable section
namespace Shifts.PhaseBoundedL2
open MeasureTheory Matrix Filter Polynomial
open scoped Matrix

variable {s : ℕ}

def rotateMatrix (a : UnitAddCircle) (M : Matrix (Fin s) (Fin s) PhaseBoundedL2) :
    Matrix (Fin s) (Fin s) PhaseBoundedL2 := Matrix.of fun i j => rotate a (M i j)

theorem boundedDet_rotate (a : UnitAddCircle) (M : Matrix (Fin s) (Fin s) PhaseBoundedL2) :
    rotate a (boundedDet M) = boundedDet (rotateMatrix a M) := by
  apply Subtype.ext
  apply Lp.ext
  have hL := (haarRotate_preserves a).quasiMeasurePreserving.tendsto_ae (boundedDet_ae M)
  have hR := eventually_all.2 fun i => eventually_all.2 fun j => rotate_ae a (M i j)
  filter_upwards [rotate_ae a (boundedDet M), boundedDet_ae (rotateMatrix a M), hL, hR]
    with x h1 h2 h3 h4
  change (rotate a (boundedDet M)).1 x = (boundedDet (rotateMatrix a M)).1 x
  rw [h1, h2]
  change (boundedDet M).1 (haarRotate a x) = _
  rw [h3]
  congr 1
  ext i j
  exact (h4 i j).symm

/-- For the actual concrete circle model the finite orbit introduces no
extra approximation obligation beyond the unrotated square matrix. -/
theorem determinantStage_entries_at_zero {q d : ℕ} {a : UnitAddCircle} {ρ : ℝ}
    (hq : 0 < q) (hρ : 0 < ρ)
    (M : Matrix (Fin s) (Fin s) PhaseBoundedL2)
    (ho : (circleModel a).OrbitData q d (boundedDet M))
    (hb : ∀ i j, ∀ᵐ x ∂circleHaar, ‖(M i j).1 x‖ ≤ 1)
    (ha : ∀ i j, ∃ P : ℂ[X], dist (M i j) (evalBounded P) ≤
      2 * b2Tolerance (determinantStage s q d a ρ hq hρ).tolerance) :
    (determinantStage s q d a ρ hq hρ).Entries (boundedDet M) := by
  apply determinantStage_entries hq hρ ho (fun r => rotateMatrix (r • a) M)
  · intro r hr
    exact boundedDet_rotate _ _
  · intro r hr i j
    filter_upwards [rotate_ae (r • a) (M i j),
      (haarRotate_preserves (r • a)).quasiMeasurePreserving.tendsto_ae (hb i j)] with x hx hbound
    change ‖(rotate (r • a) (M i j)).1 x‖ ≤ 1
    rw [hx]
    exact hbound
  · intro r hr i j
    obtain ⟨P,hP⟩ := ha i j
    refine ⟨P.comp (C (circleCoord (r • a))*X), ?_⟩
    change dist (rotate (r • a) (M i j)) (evalBounded _) ≤ _
    rw [← rotate_eval, (rotate_isometry (r • a)).dist_eq]
    exact hP

end Shifts.PhaseBoundedL2
