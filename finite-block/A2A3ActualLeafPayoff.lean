import A2A3StageDetector
import A3GoodLeafDetector
import Shifts.A2PackedStage

noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
namespace Shifts.A2A3ActualLeafPayoff
open Shifts.A2InvariantFamily Shifts.A2ActualDiagonal Shifts.A2InstalledDiagonal
open Shifts.A2OrderedGraphChart Shifts.A2GraphChart Shifts.A2CrossGlue
open Shifts.A2ConcreteDetector Shifts.A2ConcreteChartDetector NousphereA1
open Shifts.A2DiagonalImages Shifts.A2SuccessorMap Shifts.A2RestrictedShrink
open Shifts.A2A3StageDetector A3DetectorBridge A3MatrixEnergy
open scoped Matrix InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {r k d e : ℕ}

/-- A single detector constant for the actual successor. The hypotheses are
the full-frame upper bounds and the right/left row lower bounds; they are
independent of the candidate operator and can be supplied by frame motion. -/
theorem uniform_actual_leaf_payoff
    (S : NonUnitalSubalgebra ℂ (H →L[ℂ] H)) (D E : Submodule ℂ (Tuples r H))
    [CompleteSpace E] [CompleteSpace (Tuples r E)] [CompleteSpace (Side H E r)]
    [CompleteSpace (Tuples r (Side H E r))]
    (U Ui : D →L[ℂ] D) (V Vi : E →L[ℂ] E)
    (hUi : U*Ui = 1) (hIu : Ui*U = 1) (hVi : V*Vi = 1) (hIv : Vi*V = 1)
    (hD : ∀ A ∈ S, ∀ x ∈ D, tupleAction r A x ∈ D)
    (hE : ∀ A ∈ S, ∀ x ∈ E, tupleAction r A.adjoint x ∈ E)
    (b : OrthonormalBasis (Fin k) ℂ H)
    (dB : OrthonormalBasis (Fin d) ℂ D) (eB : OrthonormalBasis (Fin e) ℂ E)
    (δ : ℂ) (hδ : δ ≠ 0) :
    let Stage := installedSuccessorAlgebra S D E U Ui V Vi hUi hIu hVi hIv hD hE δ
    let F := ForkSpace H (Tuples r D) (Tuples r E)
    let Eminus := sideBasis (r := r) b dB
    let Eplus := sideBasis (r := r) b eB
    let p := Fin.natAdd (k+r*d) (m := k+r*e)
    let q := Fin.castAdd (k+r*e) (n := k+r*d)
    ∃ μ : ℝ, 0 < μ ∧ ∀ {a b' : ℕ} (X : Fin a → F) (Y : Fin b' → F) (w : Fin a × Fin b' → ℂ),
      let Xc := leafFrameMatrix (fun j => forkChart Eminus Eplus (X j))
      let Yc := leafFrameMatrix (fun j => forkChart Eminus Eplus (Y j))
      a < r → energy (leafWeightMatrix w) = 1 →
      Upper Xc (17/16) → Upper Yc (17/16) →
      Lower (Yc.submatrix p id) (5/8) → Lower (Xc.submatrix q id) (5/8) →
      ∃ B ∈ Stage, ‖B‖ ≤ 1 ∧ μ ≤ (Shifts.a3WeightedPair w B X Y).re := by
  dsimp only
  let p := Fin.natAdd (k+r*d) (m := k+r*e)
  let q := Fin.castAdd (k+r*e) (n := k+r*d)
  let bm := sideBasis (r := r) b dB
  let bp := sideBasis (r := r) b eB
  obtain ⟨μ,hμ,hdet⟩ := detector_is_actual_stage_member S D E U Ui V Vi hUi hIu hVi hIv
    hD hE b dB eB δ hδ p q
  refine ⟨μ,hμ,fun {a b'} X Y w hr hw hX hY hV hW => ?_⟩
  let Xc := leafFrameMatrix (fun j => forkChart bm bp (X j))
  let Yc := leafFrameMatrix (fun j => forkChart bm bp (Y j))
  let W := leafWeightMatrix w
  let M := (Yc * W) * Xc.conjTranspose
  obtain ⟨hrank,hcross,hfull⟩ := detector_inputs_from_selected_rows p q Xc Yc W hr hw hX hY hV hW
  obtain ⟨C,hC,hn,hpay⟩ := hdet M hrank hcross hfull
  refine ⟨_,hC,hn,?_⟩
  have hcx : leafFrameMatrix (fun j => chart (r := r) b dB (X j).fst) = Xc.submatrix q id := by
    ext i j
    exact (forkChart_left bm bp (X j) i).symm
  have hcy : leafFrameMatrix (fun j => chart (r := r) b eB (Y j).snd) = Yc.submatrix p id := by
    ext i j
    exact (forkChart_right bm bp (Y j) i).symm
  rw [pulledPureCross_weightedPair,rectWeightedPair_eq_star_trace,hcx,hcy,
      ← Shifts.a3_coordinate_cross_compression p q Xc Yc W]
  change μ ≤ (starRingEnd ℂ (Matrix.trace ((M.submatrix p q).conjTranspose * C))).re
  rw [Complex.conj_re]
  exact hpay

end Shifts.A2A3ActualLeafPayoff

#print axioms Shifts.A2A3ActualLeafPayoff.uniform_actual_leaf_payoff
