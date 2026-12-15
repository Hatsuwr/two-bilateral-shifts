import A2A3ActualLeafPayoff
import A2A3ForkFrameBounds

noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 180000
namespace Shifts.A2A3FramePayoff
open Shifts.A2InvariantFamily Shifts.A2ActualDiagonal Shifts.A2InstalledDiagonal
open Shifts.A2OrderedGraphChart Shifts.A2CrossGlue Shifts.A2DiagonalImages
open Shifts.A2A3ActualLeafPayoff Shifts.A2A3ForkFrameBounds
open A3DetectorBridge A3MatrixEnergy
open scoped Matrix InnerProductSpace

universe v
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {r k d e : ℕ}

theorem uniform_payoff_from_balanced_reference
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
    let J : H →ₗᵢ[ℂ] F := balancedPrimary Shifts.A2ActualTerminalLeaves.coeff Shifts.A2ActualTerminalLeaves.coeff_ok
    ∃ μ : ℝ, 0 < μ ∧ ∀ {A : Type v} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
      {a b' : ℕ} (u : H →ₗᵢ[ℂ] A) (X₀ : Fin a → A) (Y₀ : Fin b' → A),
      Orthonormal ℂ X₀ → Orthonormal ℂ Y₀ →
      ∀ (X : Fin a → F) (Y : Fin b' → F) (w : Fin a × Fin b' → ℂ),
      let x := fun j => u.toContinuousLinearMap.adjoint (X₀ j)
      let y := fun j => u.toContinuousLinearMap.adjoint (Y₀ j)
      a < r → energy (leafWeightMatrix w) = 1 →
      (∑ j, ‖X₀ j - u (x j)‖^2) ≤ (1/64 : ℝ)^2 →
      (∑ j, ‖Y₀ j - u (y j)‖^2) ≤ (1/64 : ℝ)^2 →
      (∑ j, ‖X j - J (x j)‖^2) ≤ 1/256 →
      (∑ j, ‖Y j - J (y j)‖^2) ≤ 1/256 →
      ∃ B ∈ Stage, ‖B‖ ≤ 1 ∧ μ ≤ (Shifts.a3WeightedPair w B X Y).re := by
  dsimp only
  let bm := sideBasis (r := r) b dB
  let bp := sideBasis (r := r) b eB
  let p := Fin.natAdd (k+r*d) (m := k+r*e)
  let q := Fin.castAdd (k+r*e) (n := k+r*d)
  obtain ⟨μ,hμ,h⟩ := uniform_actual_leaf_payoff S D E U Ui V Vi hUi hIu hVi hIv hD hE b dB eB δ hδ
  refine ⟨μ,hμ,?_⟩
  intro A _ _ _ a b' u X₀ Y₀ hX₀ hY₀ X Y w hr hw hx₀ hy₀ hx hy
  obtain ⟨hX,hW⟩ := bounds_of_actual_row bm bp q (Fin.castAddEmb _).injective
    (left_scale bm bp) u X₀ hX₀ _ X hx₀ (pullback_frame_upper u X₀ hX₀) hx
  obtain ⟨hY,hV⟩ := bounds_of_actual_row bm bp p (Fin.natAddEmb _).injective
    (right_scale bm bp) u Y₀ hY₀ _ Y hy₀ (pullback_frame_upper u Y₀ hY₀) hy
  exact h X Y w hr hw hX hY hV hW

end Shifts.A2A3FramePayoff

#print axioms Shifts.A2A3FramePayoff.uniform_payoff_from_balanced_reference
