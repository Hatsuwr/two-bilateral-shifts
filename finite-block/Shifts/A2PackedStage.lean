import Shifts.A2ConcreteStage
import Shifts.A2PrimaryCopies

noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 180000
namespace Shifts.A2PackedStage
open Shifts.A2InvariantFamily Shifts.A2ActualDiagonal Shifts.A2ConcreteStage
open Shifts.A2PrimaryCopies A3DescendantEnergy

universe u

/-- Dependent finite carrier used by a later recursion; no transport through
an arbitrary orthonormal coordinate choice is needed for a single step. -/
structure Packed (r : ℕ) where
  H : Type u
  [ng : NormedAddCommGroup H]
  [ips : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  [finite : FiniteDimensional ℂ H]
  stage : Stage r H

attribute [instance] Packed.ng Packed.ips Packed.complete Packed.finite

variable {r : ℕ} (s : Packed.{u} r) {γ : ℝ} (t : Shrinks s.stage γ) (δ : ℂ)

def next : Packed.{u} r where
  H := ForkSpace s.H (Tuples r s.stage.D) (Tuples r (s.stage.Dᗮ))
  finite := finite_fork (s := s.stage)
  complete := by
    letI := finite_fork (s := s.stage)
    exact FiniteDimensional.complete ℂ _
  stage := successor t δ

def algebraMap : s.stage.A →ₙₐ[ℂ] (next s t δ).stage.A := embedAlgebra t δ

/-- The carrier inclusion is exactly the balanced primary map. -/
def inclusion (c : ℂ) (hc : ‖c‖ ^ 2 * (2 : ℝ) = 1) : s.H →ₗᵢ[ℂ] (next s t δ).H :=
  balancedPrimary c hc

def branches (i : Fin 2) : s.H →ₗᵢ[ℂ] (next s t δ).H :=
  copies s.H (Tuples r s.stage.D) (Tuples r (s.stage.Dᗮ)) i

theorem branches_orthogonal :
    OrthogonalFamily ℂ (fun _ : Fin 2 => s.H) (branches s t δ) :=
  orthogonal s.H _ _

theorem inclusion_uses_branches (c : ℂ) (hc : ‖c‖ ^ 2 * (2 : ℝ) = 1) (x : s.H) :
    inclusion s t δ c hc x = c • ∑ i : Fin 2, branches s t δ i x :=
  balancedPrimary_as_sum s.H _ _ c hc x

end Shifts.A2PackedStage

#print axioms Shifts.A2PackedStage.next
#print axioms Shifts.A2PackedStage.algebraMap
#print axioms Shifts.A2PackedStage.branches_orthogonal
#print axioms Shifts.A2PackedStage.inclusion_uses_branches
