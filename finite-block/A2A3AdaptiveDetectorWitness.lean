import A2A3FramePayoff
import Shifts.A2AdaptiveTowerRecursion

noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 180000
namespace Shifts.A2A3AdaptiveDetectorWitness
open Shifts.A2PackedStage Shifts.A2PackedTower Shifts.A2ConcreteStage
open Shifts.A2InvariantFamily Shifts.A2InstalledDiagonal
open Shifts.A2AdaptiveTowerRecursion Shifts.A2A3FramePayoff
open A3DetectorBridge A3MatrixEnergy
open scoped Matrix InnerProductSpace

universe u
variable {r : ℕ}

abbrev successor (s : Packed.{u} r) (p : StepParameters) := next s (chosen s p) p.scale

abbrev balanced (s : Packed.{u} r) (p : StepParameters) :=
  Shifts.A2PackedStage.inclusion s (chosen s p) p.scale
    Shifts.A2ActualTerminalLeaves.coeff Shifts.A2ActualTerminalLeaves.coeff_ok

/-- The margin is determined only by a finite successor, universally over
all ambient spaces of the same universe and all rectangular frame tests. -/
def Good (s : Packed.{u} r) (p : StepParameters) (μ : ℝ) : Prop :=
  ∀ {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
    {a b : ℕ} (u : s.H →ₗᵢ[ℂ] A) (X₀ : Fin a → A) (Y₀ : Fin b → A),
    Orthonormal ℂ X₀ → Orthonormal ℂ Y₀ →
    ∀ (X : Fin a → (successor s p).H) (Y : Fin b → (successor s p).H) (w : Fin a × Fin b → ℂ),
    let x := fun j => u.toContinuousLinearMap.adjoint (X₀ j)
    let y := fun j => u.toContinuousLinearMap.adjoint (Y₀ j)
    a < r → energy (leafWeightMatrix w) = 1 →
    (∑ j, ‖X₀ j - u (x j)‖^2) ≤ (1/64 : ℝ)^2 →
    (∑ j, ‖Y₀ j - u (y j)‖^2) ≤ (1/64 : ℝ)^2 →
    (∑ j, ‖X j - balanced s p (x j)‖^2) ≤ 1/256 →
    (∑ j, ‖Y j - balanced s p (y j)‖^2) ≤ 1/256 →
    ∃ B ∈ (successor s p).stage.A, ‖B‖ ≤ 1 ∧ μ ≤ (Shifts.a3WeightedPair w B X Y).re

local instance tupleComplete (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [FiniteDimensional ℂ X] (k : ℕ) : CompleteSpace (Shifts.A2InvariantFamily.Tuples k X) :=
  FiniteDimensional.complete ℂ _

theorem exists_good (s : Packed.{u} r) (p : StepParameters) : ∃ μ : ℝ, 0 < μ ∧ Good s p μ := by
  let D := s.stage.D
  let E := s.stage.Dᗮ
  let t := chosen s p
  letI : CompleteSpace D := FiniteDimensional.complete ℂ _
  letI : CompleteSpace E := FiniteDimensional.complete ℂ _
  letI : CompleteSpace (Tuples r E) := FiniteDimensional.complete ℂ _
  letI : CompleteSpace (Side s.H E r) := FiniteDimensional.complete ℂ _
  letI : CompleteSpace (Tuples r (Side s.H E r)) := FiniteDimensional.complete ℂ _
  exact uniform_payoff_from_balanced_reference.{u,u} (H := s.H) (r := r)
    s.stage.A D E t.U t.Ui t.V t.Vi
    t.hUi t.hIu t.hVi t.hIv s.stage.invariant (complement_invariant s.stage)
    (stdOrthonormalBasis ℂ s.H) (stdOrthonormalBasis ℂ D) (stdOrthonormalBasis ℂ E) p.scale p.scale_ne

def margin (s : Packed.{u} r) (p : StepParameters) : {μ : ℝ // 0 < μ} :=
  ⟨Classical.choose (exists_good s p), (Classical.choose_spec (exists_good s p)).1⟩

theorem margin_good (s : Packed.{u} r) (p : StepParameters) : Good s p (margin s p) :=
  (Classical.choose_spec (exists_good s p)).2

def schedule (weight : ℝ) (hw : 1 ≤ weight) (motion : ℕ → ℝ) (hm : ∀ j, 0 < motion j) :
    Schedule.{u} r :=
  ⟨margin,weight,hw,motion,hm⟩

theorem scheduled_margin_good (weight : ℝ) (hw : 1 ≤ weight) (motion : ℕ → ℝ) (hm : ∀ j, 0 < motion j)
    (s : Packed.{u} r) (j : ℕ) :
    let q := schedule weight hw motion hm
    let x := history q s j
    Good x.packed (parameters q j x x.packed) (fixedMargin q s j) := by
  exact margin_good _ _

end Shifts.A2A3AdaptiveDetectorWitness

#print axioms Shifts.A2A3AdaptiveDetectorWitness.exists_good
#print axioms Shifts.A2A3AdaptiveDetectorWitness.margin_good
#print axioms Shifts.A2A3AdaptiveDetectorWitness.scheduled_margin_good
