import Shifts.A2InitialFrames
import Shifts.A2PackedStage
import Shifts.A3FixedStageBudget

noncomputable section
namespace Shifts.A2ConcreteInitialWitness
open Shifts.A2PackedStage Shifts.A2ConcreteStage Shifts.A2InitialFrames
open Shifts.A2InvariantFamily
open scoped Topology InnerProductSpace

abbrev H (r : ℕ) := EuclideanSpace ℂ (Fin (r+r))

def basis (r : ℕ) : OrthonormalBasis (Fin (r+r)) ℂ (H r) := EuclideanSpace.basisFun _ _

def initial (r : ℕ) : Packed r where
  H := H r
  stage := zeroStage r (H r) (graph (basis r))

def left₀ (r : ℕ) : (initial r).stage.D := ⟨d (basis r),left_mem _⟩
def right₀ (r : ℕ) : (initial r).stage.Dᗮ := ⟨e (basis r),right_mem _ (basis r).orthonormal⟩

theorem ortho (r : ℕ) :
    Orthonormal ℂ (fun i : Fin r => (left₀ r).val i) ∧
    Orthonormal ℂ (fun i : Fin r => (right₀ r).val i) :=
  coordinate_frames _ (basis r).orthonormal

private theorem tuple_norm {r : ℕ} {z : Tuples r (H r)} (h : Orthonormal ℂ (fun i => z i)) :
    ‖z‖ = Real.sqrt r := by
  have hs : ‖z‖^2 = (r : ℝ) := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [h.norm_eq_one]
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (hs.trans (Real.sq_sqrt (by positivity)).symm)

theorem left_norm (r : ℕ) : ‖left₀ r‖ = Real.sqrt r := tuple_norm (ortho r).1
theorem right_norm (r : ℕ) : ‖right₀ r‖ = Real.sqrt r := tuple_norm (ortho r).2

def weight (r : ℕ) : ℝ := max 1 (Real.sqrt r)

theorem weight_ge (r : ℕ) : 1 ≤ weight r := le_max_left _ _

def motion (r j : ℕ) : ℝ := (1/2 : ℝ)^j / (64 * weight r)

theorem motion_pos (r j : ℕ) : 0 < motion r j := by
  have h := (zero_lt_one.trans_le (weight_ge r))
  unfold motion
  positivity

theorem motion_summable (r : ℕ) : Summable (motion r) := by
  have h : Summable (fun j : ℕ => (1/2 : ℝ)^j) :=
    summable_geometric_of_norm_lt_one (by norm_num)
  simpa only [motion, div_eq_mul_inv] using h.mul_right ((64 * weight r)⁻¹)

theorem motion_total (r : ℕ) : (∑' j, motion r j) = 1 / (32 * weight r) := by
  simp only [motion, div_eq_mul_inv]
  rw [tsum_mul_right, tsum_geometric_of_norm_lt_one (by norm_num)]
  have h : weight r ≠ 0 := (zero_lt_one.trans_le (weight_ge r)).ne'
  field_simp [h] <;> ring

theorem absolute_total (r : ℕ) :
    (∑' j, motion r j * Real.sqrt r) ≤ 1/32 := by
  rw [tsum_mul_right,motion_total]
  have hw : 0 < weight r := zero_lt_one.trans_le (weight_ge r)
  have hr : Real.sqrt r ≤ weight r := le_max_right _ _
  calc
    _ ≤ (1/(32*weight r)) * weight r :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    _ = _ := by field_simp [hw.ne'] <;> ring

end Shifts.A2ConcreteInitialWitness

#print axioms Shifts.A2ConcreteInitialWitness.ortho
#print axioms Shifts.A2ConcreteInitialWitness.left_norm
#print axioms Shifts.A2ConcreteInitialWitness.right_norm
#print axioms Shifts.A2ConcreteInitialWitness.motion_summable
#print axioms Shifts.A2ConcreteInitialWitness.absolute_total
