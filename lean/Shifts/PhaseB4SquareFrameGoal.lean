import Shifts.PhaseB4FinishFromFrame

noncomputable section
namespace Shifts
open MeasureTheory Filter Set Matrix
open scoped Matrix Topology

/-- Exact remaining square-frame input, with the scalar constant-fibre
inclusion exposed. The a.e. unitary patch can be applied before filling A. -/
structure PhaseReadySquareFrame {n : ℕ} (M : Submodule ℂ (Fin n → PhaseL2)) (s : ℕ) where
  A : UnitAddCircle → Matrix (Fin s) (Fin s) ℂ
  measurable : ∀ i j, AEStronglyMeasurable (fun x => A x i j) circleHaar
  left_unitary : ∀ x, (A x)ᴴ * A x = 1
  K : PhaseHilbertFamily (Fin s) →ₗᵢ[ℂ] PhaseHilbertFamily (Fin n)
  C : Matrix (Fin n) (Fin s) ℂ
  inclusion : ∀ f i, K f i = ∑ j, C i j • f j
  columns :
    let hR := fun x => Matrix.mul_eq_one_comm.1 (left_unitary x)
    let hb := fun i j => Complex.continuous_conj.comp_aestronglyMeasurable (measurable j i)
    let F := phaseMatrixUnitary A (fun x => (A x)ᴴ) measurable hb left_unitary
      (fun x => by simpa only [Matrix.conjTranspose_conjTranspose] using hR x) hR left_unitary
    ∀ l, let w := K (F (phaseModeInColumn l 0))
      w ∈ Wold.wander (ampShift phaseCircleS n) (hilbertCopy M) ∧ ‖w‖ = 1

/-- Remaining geometric input for the concrete two-shift construction. -/
def PhaseB4SquareFrameExistence (n : ℕ) : Prop :=
  ∀ (M : Submodule ℂ (Fin n → PhaseL2)) (ε : ℕ → ℝ),
    IsClosed (M : Set (Fin n → PhaseL2)) → Preserves M (op phaseCircleS) →
    B4.Approx phaseCircleS phaseConcreteFourierZero (phaseActualRotations (ι := Fin n))
      (phaseConcreteB3Model n).modulus ε M →
    Tendsto ε atTop (𝓝 0) → 0 < wanderingRank phaseCircleS M →
      Nonempty (PhaseReadySquareFrame M (wanderingRank phaseCircleS M))

theorem phaseConcrete_of_squareFrameExistence {n : ℕ} (hn : 0 < n)
    (hFrame : PhaseB4SquareFrameExistence n) :
    ∃ T : PhaseL2 ≃ₗᵢ[ℂ] PhaseL2, ExactOrder phaseCircleS T n ∧ B3.CommonWitness phaseCircleS T n ∧
      InfiniteShift (ampShift T (n+1)) ∧
      ∀ B : Subalgebra ℂ (PhaseL2 →L[ℂ] PhaseL2), op phaseCircleS ∈ B → op T ∈ B →
        ContinuousLinearMap.adjoint (op phaseCircleS) ∈ B →
          sotClosure (B : Set (PhaseL2 →L[ℂ] PhaseL2)) = univ := by
  apply phaseConcrete_of_frameBridge hn
  intro ε hε hlim hcost M hc hs hap hr
  obtain ⟨F⟩ := hFrame M ε hc hs hap hlim hr
  have hRecover (k : ℕ) : ∃ V : PhaseL2 →L[ℂ] PhaseL2, Preserves M V ∧
      multiplierSeminorm phaseCircleS phaseConcreteFourierZero (V-phaseRecoveredOp n k) ≤ ε k :=
    hap k k le_rfl
  exact phaseB4_frameEstimates_of_square_frame hn M hs hε hRecover
    (hcost (wanderingRank phaseCircleS M) (Real.sqrt n))
    F.A F.measurable F.left_unitary F.K F.C F.inclusion F.columns

end Shifts
