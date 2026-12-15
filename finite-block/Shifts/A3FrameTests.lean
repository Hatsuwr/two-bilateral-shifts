import Shifts.A3FrameExhaustion
import Shifts.A3FiniteFrames
import Shifts.A3TupleEndgame

noncomputable section
namespace Shifts
open Filter
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {k m n : ℕ}

/-- Positive tests at sufficiently late projected levels exclude global annihilation.
The stage operators can depend on the late level. -/
theorem a3_frame_test_from_projected (K : ℕ → Submodule ℂ E) [∀ j, CompleteSpace (K j)]
    (hmono : Monotone K) (hdense : ⊤ ≤ (⨆ j, K j).topologicalClosure)
    (A : Set (E →L[ℂ] E)) (X : Fin m → E) (Y : Fin n → E)
    (hX : Orthonormal ℂ X) (hY : Orthonormal ℂ Y)
    (w : Fin m × Fin n → ℂ) (hw : (∑ p, ‖w p‖ ^ 2) = 1) (μ : ℝ) (hμ : 0 < μ)
    (hdet : ∀ᶠ j in atTop, ∃ B ∈ A, ‖B‖ ≤ 1 ∧
      μ ≤ (a3WeightedPair w B (fun i => ↑((K j).orthogonalProjection (X i)))
        (fun i => ↑((K j).orthogonalProjection (Y i)))).re) :
    ∃ B ∈ A, a3WeightedPair w B X Y ≠ 0 := by
  have htail := a3_projection_pair_uniform_tail K hmono hdense w hw X Y hX hY μ hμ
  obtain ⟨j, hj1, hj2⟩ := (hdet.and htail).exists
  obtain ⟨B, hBA, hB, hproj⟩ := hj1
  refine ⟨B, hBA, ?_⟩
  intro hz
  have h := hj2 B hB
  rw [hz, zero_sub, norm_neg] at h
  exact (not_lt_of_ge (hproj.trans (Complex.re_le_norm _))) h

/-- Transfer detection on orthonormal frames with a unit Frobenius weight
to exactly the tuple tests needed for finite transitivity. -/
theorem a3_tuple_test_from_frame_test (A : Set (E →L[ℂ] E))
    (hframe : ∀ (m n : ℕ), m = k → ∀ (X : Fin m → E) (Y : Fin n → E),
      Orthonormal ℂ X → Orthonormal ℂ Y → ∀ w : Fin m × Fin n → ℂ,
      (∑ p, ‖w p‖ ^ 2) = 1 → ∃ B ∈ A, a3WeightedPair w B X Y ≠ 0)
    (x : Fin k → E) (hx : LinearIndependent ℂ x) (y : Fin k → E) (hy : y ≠ 0) :
    ∃ B ∈ A, (∑ i, ⟪B (x i), y i⟫_ℂ) ≠ 0 := by
  obtain ⟨m,n,hm,X,Y,α,β,hX,hY,ha,hb,hC⟩ := a3_orthonormal_coordinate_frames hx hy
  let C := β * α.conjTranspose
  obtain ⟨t, ht, htn⟩ := a3_matrix_energy_normalized C hC
  let w : Fin m × Fin n → ℂ := fun p => (t : ℂ) * C p.2 p.1
  have hw : (∑ p, ‖w p‖ ^ 2) = 1 := by
    rw [Fintype.sum_prod_type_right]
    exact htn
  obtain ⟨B,hBA,hB⟩ := hframe m n hm X Y hX hY w hw
  refine ⟨B,hBA,?_⟩
  have he : (∑ i, ⟪B (x i), y i⟫_ℂ) =
      ∑ j, ∑ l, C l j * ⟪B (X j), Y l⟫_ℂ := by
    calc
      _ = ∑ i, ⟪B (∑ j, α j i • X j), ∑ l, β l i • Y l⟫_ℂ := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [ha,hb]
      _ = _ := a3_rectangular_coefficient_pairing B X Y α β
  have hr : a3WeightedPair w B X Y = (t : ℂ) * (∑ i, ⟪B (x i), y i⟫_ℂ) := by
    rw [he, a3WeightedPair, Fintype.sum_prod_type]
    simp only [w, mul_assoc, Finset.mul_sum]
  intro hz
  apply hB
  rw [hr,hz,mul_zero]

end Shifts

#print axioms Shifts.a3_frame_test_from_projected
#print axioms Shifts.a3_tuple_test_from_frame_test
