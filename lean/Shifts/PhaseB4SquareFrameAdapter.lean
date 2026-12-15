import Shifts.PhaseB4SquareFrameGoal

noncomputable section
namespace Shifts
open MeasureTheory Matrix Filter
open scoped Matrix ComplexConjugate

variable {n s : ℕ}

/-- After the constant-fibre theorem and pointwise orthonormality of its
transported square wandering basis, build the exact remaining record. -/
def phaseReadySquareFrame_of_columns
    (M : Submodule ℂ (Fin n → PhaseL2))
    (K : PhaseHilbertFamily (Fin s) →ₗᵢ[ℂ] PhaseHilbertFamily (Fin n))
    (C : Matrix (Fin n) (Fin s) ℂ)
    (hK : ∀ f i, K f i = ∑ j, C i j • f j)
    (L : Fin s → PhaseHilbertFamily (Fin s))
    (hw : ∀ j, K (L j) ∈ Wold.wander (ampShift phaseCircleS n) (hilbertCopy M) ∧ ‖K (L j)‖ = 1)
    (hGram : ∀ᵐ x ∂circleHaar, ∀ i j,
      (∑ l, conj (L i l x) * L j l x) = if i = j then 1 else 0) :
    PhaseReadySquareFrame M s := by
  let A (x : UnitAddCircle) : Matrix (Fin s) (Fin s) ℂ := Matrix.of fun i j => L j i x
  have ha (i j : Fin s) : AEStronglyMeasurable (fun x => A x i j) circleHaar := (Lp.memLp (L j i)).1
  have hA : ∀ᵐ x ∂circleHaar, (A x)ᴴ * A x = 1 := by
    filter_upwards [hGram] with x hx
    ext i j
    simpa only [A, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
      using hx i j
  let B := phaseUnitaryPatch A
  have hB := phaseUnitaryPatch_ae A hA
  have hm := phaseUnitaryPatch_entry_meas A hA ha
  have hL := phaseUnitaryPatch_left A
  have hR := phaseUnitaryPatch_right A
  have hb (i j : Fin s) : AEStronglyMeasurable (fun x => (B x)ᴴ i j) circleHaar :=
    Complex.continuous_conj.comp_aestronglyMeasurable (hm j i)
  let F := phaseMatrixUnitary B (fun x => (B x)ᴴ) hm hb hL
    (fun x => by simpa only [Matrix.conjTranspose_conjTranspose] using hR x) hR hL
  have hf (j : Fin s) : F (phaseModeInColumn j 0) = L j := by
    apply (WithLp.linearEquiv 2 ℂ (PhaseL2Family (Fin s))).injective
    funext i
    change F (phaseModeInColumn j 0) i = L j i
    apply Lp.ext
    filter_upwards [phaseB4_frame_column_ae B (fun x => (B x)ᴴ) hm hb hL
      (fun x => by simpa only [Matrix.conjTranspose_conjTranspose] using hR x) hR hL j i, hB]
      with x hu hx
    change F (phaseModeInColumn j 0) i x = L j i x
    rw [hu]
    change (phaseUnitaryPatch A x) i j = _
    rw [hx]
    rfl
  refine ⟨B, hm, hL, K, C, hK, ?_⟩
  dsimp only
  intro j
  have h := hw j
  rw [← hf j] at h
  exact h

end Shifts
