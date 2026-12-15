import Shifts.PhaseMatrixMultiplier
import Shifts.PhaseIntegratedApprox
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
namespace Shifts
open Matrix MeasureTheory Filter
open scoped Matrix ComplexConjugate

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem phasePointwise_matrix_inner (A : Matrix I I ℂ) (hA : Aᴴ*A = 1)
    (v w : I → ℂ) :
    ∑ i, conj ((A *ᵥ v) i) * (A *ᵥ w) i = ∑ i, conj (v i) * w i := by
  change star (A *ᵥ v) ⬝ᵥ (A *ᵥ w) = star v ⬝ᵥ w
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hA, Matrix.vecMul_one]


open scoped InnerProductSpace

private theorem phaseFamily_sum_inner_integral (f g : PhaseL2Family I) :
    (∑ i, ⟪f i, g i⟫_ℂ) =
      ∫ x, (∑ i, conj (f i x) * g i x) ∂circleHaar := by
  simp only [MeasureTheory.L2.inner_def]
  simp only [RCLike.inner_apply']
  exact (integral_finset_sum Finset.univ (fun i _ => by
    simpa only [RCLike.inner_apply'] using (L2.integrable_inner (𝕜 := ℂ) (f i) (g i)))).symm

theorem phaseMatrixMultiplier_sum_inner (A : UnitAddCircle → Matrix I I ℂ)
    (hme : ∀ i j, AEStronglyMeasurable (fun x => A x i j) circleHaar)
    (hu : ∀ x, (A x)ᴴ * A x = 1) (f g : PhaseL2Family I) :
    (∑ i, ⟪phaseMatrixMultiplier A hme hu f i, phaseMatrixMultiplier A hme hu g i⟫_ℂ) =
      ∑ i, ⟪f i, g i⟫_ℂ := by
  rw [phaseFamily_sum_inner_integral, phaseFamily_sum_inner_integral]
  apply integral_congr_ae
  filter_upwards [eventually_all.2 (phaseMatrixMultiplier_ae A hme hu f),
    eventually_all.2 (phaseMatrixMultiplier_ae A hme hu g)] with x hf hg
  simpa only [hf, hg] using phasePointwise_matrix_inner (A x) (hu x)
    (fun i => f i x) (fun i => g i x)


abbrev PhaseHilbertFamily (I : Type*) := PiLp 2 (fun _ : I => PhaseL2)

/-- The same multiplication operator, now on the finite Hilbert direct sum. -/
def phaseMatrixUnitary (A B : UnitAddCircle → Matrix I I ℂ)
    (ha : ∀ i j, AEStronglyMeasurable (fun x => A x i j) circleHaar)
    (hb : ∀ i j, AEStronglyMeasurable (fun x => B x i j) circleHaar)
    (hAu : ∀ x, (A x)ᴴ * A x = 1) (hBu : ∀ x, (B x)ᴴ * B x = 1)
    (hAB : ∀ x, A x * B x = 1) (hBA : ∀ x, B x * A x = 1) :
    PhaseHilbertFamily I ≃ₗᵢ[ℂ] PhaseHilbertFamily I := by
  let e := WithLp.linearEquiv 2 ℂ (PhaseL2Family I)
  let F := e.symm.toLinearMap ∘ₗ (phaseMatrixMultiplier A ha hAu).toLinearMap ∘ₗ e.toLinearMap
  let G := e.symm.toLinearMap ∘ₗ (phaseMatrixMultiplier B hb hBu).toLinearMap ∘ₗ e.toLinearMap
  let E : PhaseHilbertFamily I ≃ₗ[ℂ] PhaseHilbertFamily I :=
    { F with
      invFun := G
      left_inv := fun f => by
        change e.symm (phaseMatrixMultiplier B hb hBu
          (e (e.symm (phaseMatrixMultiplier A ha hAu (e f))))) = f
        rw [e.apply_symm_apply, phaseMatrixMultiplier_inverse B A hb ha hBu hAu hBA,
          e.symm_apply_apply]
      right_inv := fun f => by
        change e.symm (phaseMatrixMultiplier A ha hAu
          (e (e.symm (phaseMatrixMultiplier B hb hBu (e f))))) = f
        rw [e.apply_symm_apply, phaseMatrixMultiplier_inverse A B ha hb hAu hBu hAB,
          e.symm_apply_apply] }
  exact E.isometryOfInner (fun f g => by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    exact phaseMatrixMultiplier_sum_inner A ha hAu (e f) (e g))

theorem phaseMatrixUnitary_ae (A B : UnitAddCircle → Matrix I I ℂ)
    (ha : ∀ i j, AEStronglyMeasurable (fun x => A x i j) circleHaar)
    (hb : ∀ i j, AEStronglyMeasurable (fun x => B x i j) circleHaar)
    (hAu : ∀ x, (A x)ᴴ * A x = 1) (hBu : ∀ x, (B x)ᴴ * B x = 1)
    (hAB : ∀ x, A x * B x = 1) (hBA : ∀ x, B x * A x = 1)
    (f : PhaseHilbertFamily I) (i : I) :
    phaseMatrixUnitary A B ha hb hAu hBu hAB hBA f i =ᵐ[circleHaar]
      fun x => (A x).mulVec (fun j => f j x) i :=
  phaseMatrixMultiplier_ae A ha hAu f i

end Shifts
