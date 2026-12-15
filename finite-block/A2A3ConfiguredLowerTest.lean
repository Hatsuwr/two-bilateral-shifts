import A2A3ConfiguredTower
import Shifts.A2AdjointProjectionCoordinates
import Shifts.A2ActualWeightedTerminal

noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 200000
namespace Shifts.A2A3ConfiguredLowerTest
open Shifts Shifts.A2PackedStage Shifts.A2PackedTower Shifts.A2ConcreteStage
open Shifts.A2AdaptiveTowerRecursion Shifts.A2A3AdaptiveDetectorWitness Shifts.A2A3ConfiguredTower
open Shifts.A2ActualTerminalLeaves Shifts.A2ActualAmbientExhaustion
open Shifts.A2PullbackProximity Shifts.A2AdjointProjectionCoordinates Shifts.A2ActualWeightedTerminal
open Shifts.A2BranchRecursion A3DetectorBridge A3MatrixEnergy Filter
open scoped InnerProductSpace Matrix Topology

universe u
variable {r : ℕ} (s : Packed.{u} r)
variable (weight : ℝ) (hw : 1 ≤ weight) (ε : ℕ → ℝ) (hε : ∀ j, 0 < ε j)
local notation "Q" => schedule weight hw ε hε
local notation "P" => policy Q s
local notation "K" => (fun n => Packed.H (stage s P n))
local notation "S" => (fun n => Stage.A (Packed.stage (stage s P n)))
local notation "J" => (fun n => stepInclusion s P n Shifts.A2ActualTerminalLeaves.coeff coeff_ok)
local notation "G" => (fun n => StepParameters.gamma (P n (stage s P n)))

theorem leaf_weight_energy {m n : ℕ} (w : Fin m × Fin n → ℂ) :
    energy (leafWeightMatrix w) = ∑ p, ‖w p‖^2 := by
  rw [Fintype.sum_prod_type_right]
  rfl

theorem gamma_budget {m : ℕ} (hm : Real.sqrt m ≤ weight) (j d : ℕ) :
    (∑ l ∈ Finset.range d, G (j+1+l)) * Real.sqrt (m : ℝ) ≤ (fixedMargin Q s j : ℝ)/32 := by
  obtain ⟨hs,hb⟩ := fixed_margin_tail Q s j
  have hn (n : ℕ) : 0 ≤ G n := (P n (stage s P n)).gamma_pos.le
  have hf : (∑ l ∈ Finset.range d, G (j+1+l)) * weight ≤ (fixedMargin Q s j : ℝ)/32 := by
    rw [mul_comm, Finset.mul_sum]
    exact (hs.sum_le_tsum (Finset.range d) (fun i _ => mul_nonneg (zero_le_one.trans hw) (hn _))).trans hb
  exact (mul_le_mul_of_nonneg_left hm (Finset.sum_nonneg fun n _ => hn _)).trans hf

private theorem pull_bessel {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {m : ℕ} (V : E →ₗᵢ[ℂ] F) (Y : Fin m → F) (hY : A3Bessel Y) :
    A3Bessel (fun i => V.toContinuousLinearMap.adjoint (Y i)) := by
  intro x
  calc
    _ = ∑ i, ‖⟪Y i, V x⟫_ℂ‖^2 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [ContinuousLinearMap.adjoint_inner_left]
      rfl
    _ ≤ ‖V x‖^2 := hY _
    _ = _ := by rw [V.norm_map]

/-- The local-to-terminal part of the lower-order tests, using one fixed
base obtained from the actual common carrier. -/
theorem terminal_tests {m n : ℕ} (hm : m < r) (hmw : Real.sqrt m ≤ weight)
    (X : Fin m → Carrier s P) (Y : Fin n → Carrier s P)
    (hX : Orthonormal ℂ X) (hY : Orthonormal ℂ Y) (w : Fin m × Fin n → ℂ)
    (hwgt : (∑ p, ‖w p‖^2) = 1) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ᶠ N in atTop, ∃ B : S N,
      ‖(B : K N →L[ℂ] K N)‖ ≤ 1 ∧ μ ≤ (a3WeightedPair w (B : K N →L[ℂ] K N)
        (fun i => (place s P N).toContinuousLinearMap.adjoint (X i))
        (fun i => (place s P N).toContinuousLinearMap.adjoint (Y i))).re := by
  classical
  obtain ⟨j,_,hj⟩ := finite_base_as_pullbacks s P X Y 0
  let u := place s P j
  let a := fun i => u.toContinuousLinearMap.adjoint (X i)
  let b := fun i => u.toContinuousLinearMap.adjoint (Y i)
  have hj' : (∑ i, ‖X i - u (a i)‖^2) + (∑ i, ‖Y i - u (b i)‖^2) < 1/4096 := hj
  let μ := (fixedMargin Q s j : ℝ)
  have hμ : 0 < μ := (fixedMargin Q s j).property
  refine ⟨15*μ/32,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (j+1)] with N hN
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hN
  let v := place s P (j+1+d)
  let x := fun i => v.toContinuousLinearMap.adjoint (X i)
  let y := fun i => v.toContinuousLinearMap.adjoint (Y i)
  let ca := fun i => J j (a i)
  let cb := fun i => J j (b i)
  have hplace (z : K j) : place s P (j+1) (J j z) = u z :=
    place_carried s P j 1 z
  have hclose : (∑ i, ‖x i - carried s P (j+1) d (ca i)‖^2) +
      (∑ i, ‖y i - carried s P (j+1) d (cb i)‖^2) < 1/4096 := by
    apply terminal_proximity_of_ambient s P (j+1) d (place s P (j+1)) v
      (place_carried s P (j+1) d) X Y ca cb
    simpa only [ca,cb,hplace] using hj'
  let good := Finset.univ.filter fun p : Leaf d =>
    (∑ i, ‖(Shifts.A2ActualTerminalLeaves.coeff^d)⁻¹ •
      (terminal s P (j+1) d p).toContinuousLinearMap.adjoint (x i) - ca i‖^2) < 1/256 ∧
    (∑ i, ‖(Shifts.A2ActualTerminalLeaves.coeff^d)⁻¹ •
      (terminal s P (j+1) d p).toContinuousLinearMap.adjoint (y i) - cb i‖^2) < 1/256
  have hcard : (Fintype.card (Leaf d) : ℝ)/2 ≤ good.card :=
    simultaneous_actual_leaves s P (j+1) d x y ca cb hclose
  have hXbase : (∑ i, ‖X i - u (a i)‖^2) ≤ (1/64 : ℝ)^2 := by
    have hn : 0 ≤ ∑ i, ‖Y i - u (b i)‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  have hYbase : (∑ i, ‖Y i - u (b i)‖^2) ≤ (1/64 : ℝ)^2 := by
    have hn : 0 ≤ ∑ i, ‖X i - u (a i)‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  apply weighted_terminal s P (j+1) d w x y
  · intro i
    have h := adjoint_error_le v (X i) 0
    simpa only [map_zero, sub_zero, hX.norm_eq_one] using h
  · exact pull_bessel v Y (a3_bessel_orthonormal hY)
  · exact hwgt
  · exact hμ.le
  · exact hcard
  · intro p hp
    obtain ⟨hxp,hyp⟩ := (Finset.mem_filter.mp hp).2
    let Xp := fun i => (Shifts.A2ActualTerminalLeaves.coeff^d)⁻¹ •
      (terminal s P (j+1) d p).toContinuousLinearMap.adjoint (x i)
    let Yp := fun i => (Shifts.A2ActualTerminalLeaves.coeff^d)⁻¹ •
      (terminal s P (j+1) d p).toContinuousLinearMap.adjoint (y i)
    obtain ⟨B,hB,hBn,hBp⟩ := actual_margin s weight hw ε hε j
      u X Y hX hY Xp Yp w hm ((leaf_weight_energy w).trans hwgt) hXbase hYbase hxp.le hyp.le
    exact ⟨⟨B,hB⟩,hBn,hBp⟩
  · exact gamma_budget s weight hw ε hε hmw j d

end Shifts.A2A3ConfiguredLowerTest

#print axioms Shifts.A2A3ConfiguredLowerTest.leaf_weight_energy
#print axioms Shifts.A2A3ConfiguredLowerTest.gamma_budget
#print axioms Shifts.A2A3ConfiguredLowerTest.terminal_tests
