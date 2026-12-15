import Shifts.A2SuccessorMap
import Shifts.A2RestrictedShrink

noncomputable section
set_option maxHeartbeats 3500000
namespace Shifts.A2ConcreteStage
open Shifts.A2InvariantFamily Shifts.A2AuxiliaryOrder Shifts.A2ActualDiagonal
open Shifts.A2InstalledDiagonal Shifts.A2CrossGlue Shifts.A2DiagonalImages
open Shifts.A2SuccessorMap Shifts.A2GraphOrthogonal Shifts.A2RestrictedShrink

variable (r : ℕ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A graph-invariant finite-stage datum. The positive word budget is carried
with the datum to avoid attempting to map the empty product. -/
structure Stage where
  A : NonUnitalSubalgebra ℂ (H →L[ℂ] H)
  D : Submodule ℂ (Tuples r H)
  invariant : ∀ a ∈ A, ∀ x ∈ D, tupleAction r a x ∈ D
  budget : ℕ
  positive : 0 < budget
  nilpotent : JointNilpotent (A : Set (H →L[ℂ] H)) budget

/-- Initial stage: any tuple subspace is invariant for the zero algebra. -/
def zeroStage (P : Submodule ℂ (Tuples r H)) : Stage r H where
  A := ⊥
  D := P
  invariant := by
    intro A ha x hx
    have hA : A = 0 := by simpa using (show A ∈ ((⊥ : NonUnitalSubalgebra ℂ (H →L[ℂ] H)) : Set (H →L[ℂ] H)) from ha)
    subst A
    change (tupleActionHom r) (0 : H →L[ℂ] H) x ∈ P
    rw [map_zero, ContinuousLinearMap.zero_apply]
    exact P.zero_mem
  budget := 1
  positive := Nat.one_pos
  nilpotent := by
    intro w hw hmem
    obtain ⟨A,rfl⟩ := List.length_eq_one_iff.mp hw
    have hA : A = 0 := by simpa using hmem A (by simp)
    simp [hA]

variable {r H} [CompleteSpace H] [FiniteDimensional ℂ H]

local instance tupleComplete (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (k : ℕ) : CompleteSpace (Tuples k V) :=
  FiniteDimensional.complete ℂ _

theorem complement_invariant (s : Stage r H) :
    ∀ a ∈ s.A, ∀ y ∈ s.Dᗮ, tupleAction r a.adjoint y ∈ s.Dᗮ := by
  intro a ha
  rw [← tupleAction_adjoint]
  exact adjoint_preserves_orthogonal_of_preserves s.D _ (s.invariant _ ha)

/-- The similarities can be chosen for the whole old algebra at once,
before the graph scale is selected. -/
structure Shrinks (s : Stage r H) (γ : ℝ) where
  U : s.D →L[ℂ] s.D
  Ui : s.D →L[ℂ] s.D
  V : s.Dᗮ →L[ℂ] s.Dᗮ
  Vi : s.Dᗮ →L[ℂ] s.Dᗮ
  hUi : U * Ui = 1
  hIu : Ui * U = 1
  hVi : V * Vi = 1
  hIv : Vi * V = 1
  bounds : ∀ a ha,
    ‖minusAux s.D U Ui a (s.invariant _ ha)‖ ≤ γ * ‖a‖ ∧
    ‖plusAux s.Dᗮ V Vi a (complement_invariant s _ ha)‖ ≤ γ * ‖a‖

theorem shrinks_nonempty (s : Stage r H) (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    Nonempty (Shrinks s γ) := by
  obtain ⟨U,Ui,V,Vi,hUi,hIu,hVi,hIv,hb⟩ :=
    exists_two_restricted_shrinks r s.D s.Dᗮ (s.A : Set (H →L[ℂ] H))
      s.invariant (complement_invariant s) s.budget γ hγ hγ1 s.nilpotent
  exact ⟨⟨U,Ui,V,Vi,hUi,hIu,hVi,hIv,hb⟩⟩

variable {s : Stage r H} {γ : ℝ} (t : Shrinks s γ) (δ : ℂ)

local notation "Fork" => ForkSpace H (Tuples r s.D) (Tuples r (s.Dᗮ))
local notation "LGraph" => LinearMap.range (graphSide s.D t.U.toLinearMap δ)
local notation "RGraph" => LinearMap.range (graphSide s.Dᗮ t.V.toLinearMap δ)

def successor : Stage r Fork where
  A := installedSuccessorAlgebra s.A s.D s.Dᗮ t.U t.Ui t.V t.Vi
    t.hUi t.hIu t.hVi t.hIv s.invariant (complement_invariant s) δ
  D := lowerGraphSpace LGraph RGraph
  invariant := fun _ ha => successor_preserves s.A s.D s.Dᗮ t.U t.Ui t.V t.Vi
    t.hUi t.hIu t.hVi t.hIv s.invariant (complement_invariant s) δ ha
  budget := s.budget + s.budget
  positive := Nat.add_pos_left s.positive _
  nilpotent := installedSuccessor_jointNilpotent s.A s.D s.Dᗮ t.U t.Ui t.V t.Vi
    t.hUi t.hIu t.hVi t.hIv s.invariant (complement_invariant s) δ s.positive s.nilpotent

def embedAlgebra : s.A →ₙₐ[ℂ] (successor t δ).A :=
  successorHom s.A s.D s.Dᗮ t.U t.Ui t.V t.Vi
    t.hUi t.hIu t.hVi t.hIv s.invariant (complement_invariant s) δ

theorem embedAlgebra_exact (a : s.A) (hγ1 : γ ≤ 1)
    (c : ℂ) (hc : ‖c‖ ^ 2 * (2 : ℝ) = 1) :
    let T := (embedAlgebra t δ a : Fork →L[ℂ] Fork)
    ‖T‖ = ‖(a : H →L[ℂ] H)‖ ∧ ∀ x : H,
      T (balancedPrimary c hc x) = balancedPrimary c hc ((a : H →L[ℂ] H) x) ∧
      T.adjoint (balancedPrimary c hc x) =
        balancedPrimary c hc ((a : H →L[ℂ] H).adjoint x) := by
  obtain ⟨hU,hV⟩ := t.bounds a a.property
  exact successorHom_exact_reducing s.A s.D s.Dᗮ t.U t.Ui t.V t.Vi
    t.hUi t.hIu t.hVi t.hIv s.invariant (complement_invariant s) δ a
    (hU.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hγ1 (norm_nonneg (a : H →L[ℂ] H))))
    (hV.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hγ1 (norm_nonneg (a : H →L[ℂ] H))))
    c hc

theorem finite_fork : FiniteDimensional ℂ Fork := inferInstance


end Shifts.A2ConcreteStage

#print axioms Shifts.A2ConcreteStage.complement_invariant
#print axioms Shifts.A2ConcreteStage.shrinks_nonempty
#print axioms Shifts.A2ConcreteStage.successor
#print axioms Shifts.A2ConcreteStage.embedAlgebra

#print axioms Shifts.A2ConcreteStage.embedAlgebra_exact
#print axioms Shifts.A2ConcreteStage.finite_fork

#print axioms Shifts.A2ConcreteStage.zeroStage
