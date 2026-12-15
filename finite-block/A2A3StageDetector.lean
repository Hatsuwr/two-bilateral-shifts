import A2A3OrderedDetectorChart
import Shifts.A2SuccessorMap
import Shifts.A2RestrictedShrink

noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000
namespace Shifts.A2A3StageDetector
open Shifts.A2InvariantFamily Shifts.A2ActualDiagonal Shifts.A2InstalledDiagonal
open Shifts.A2OrderedGraphChart Shifts.A2GraphChart Shifts.A2CrossGlue
open Shifts.A2ConcreteDetector Shifts.A2ConcreteChartDetector NousphereA1
open Shifts.A2DiagonalImages Shifts.A2SuccessorMap Shifts.A2RestrictedShrink
open scoped Matrix InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {r k d e n : ℕ}

theorem detector_is_actual_stage_member
    (S : NonUnitalSubalgebra ℂ (H →L[ℂ] H)) (D E : Submodule ℂ (Tuples r H))
    [CompleteSpace E] [CompleteSpace (Tuples r E)] [CompleteSpace (Side H E r)]
    [CompleteSpace (Tuples r (Side H E r))]
    (U Ui : D →L[ℂ] D) (V Vi : E →L[ℂ] E)
    (hUi : U*Ui = 1) (hIu : Ui*U = 1) (hVi : V*Vi = 1) (hIv : Vi*V = 1)
    (hD : ∀ A ∈ S, ∀ x ∈ D, tupleAction r A x ∈ D)
    (hE : ∀ A ∈ S, ∀ x ∈ E, tupleAction r A.adjoint x ∈ E)
    (b : OrthonormalBasis (Fin k) ℂ H)
    (dB : OrthonormalBasis (Fin d) ℂ D) (eB : OrthonormalBasis (Fin e) ℂ E)
    (δ : ℂ) (hδ : δ ≠ 0) (p : Fin (k+r*e) → Fin n) (q : Fin (k+r*d) → Fin n) :
    let Stage := installedSuccessorAlgebra S D E U Ui V Vi hUi hIu hVi hIv hD hE δ
    ∃ μ : ℝ, 0 < μ ∧ ∀ M : Matrix (Fin n) (Fin n) ℂ, M.rank < r →
      (1/4 : ℝ) ≤ ‖rectHS (M.submatrix p q)‖ → ‖rectHS M‖ ≤ 2 →
      ∃ C : Matrix (Fin (k+r*e)) (Fin (k+r*d)) ℂ,
        let T := pureCross (pullCross (chart (r := r) b dB) (chart (r := r) b eB) (rectOp C))
        T ∈ Stage ∧ ‖T‖ ≤ 1 ∧
        μ ≤ (Matrix.trace ((M.submatrix p q).conjTranspose * C)).re := by
  dsimp only
  let Ue := graphEquivOfInverses U Ui hUi hIu
  let Ve := graphEquivOfInverses V Vi hVi hIv
  obtain ⟨μ,hμ,ha⟩ := detector_pulls_back_to_graphFork D E b dB eB Ue Ve δ hδ p q
  refine ⟨μ,hμ,fun M hr hl hh => ?_⟩
  obtain ⟨C,hC,hN,hP⟩ := ha M hr hl hh
  refine ⟨C,?_,(pureCross_norm_le _).trans hN,hP⟩
  exact pureCross_mem_successor S D E U Ui V Vi hUi hIu hVi hIv hD hE δ hC

end Shifts.A2A3StageDetector

#print axioms Shifts.A2A3StageDetector.detector_is_actual_stage_member
