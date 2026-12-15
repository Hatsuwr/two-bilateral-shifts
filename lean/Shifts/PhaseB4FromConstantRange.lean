import Shifts.PhaseB4FiniteFourierGram
import Shifts.PhaseB6OnlyB4

noncomputable section
namespace Shifts
open Set
open scoped InnerProductSpace

/-- The sole geometric input is a constant-matrix isometry onto the
closed bilateral span of the wandering space. All column choices
and their Fourier Gram are supplied here. -/
theorem phaseB4_ready_of_constant_range {n s : ℕ}
    (M : Submodule ℂ (Fin n → PhaseL2)) (hs : Preserves M (op phaseCircleS))
    (K : PhaseHilbertFamily (Fin s) →ₗᵢ[ℂ] PhaseHilbertFamily (Fin n))
    (C : Matrix (Fin n) (Fin s) ℂ)
    (hK : ∀ f i, K f i = ∑ j, C i j • f j)
    (hR : LinearMap.range K.toLinearMap =
      (Wold.bilateral (ampShift phaseCircleS n) (hilbertCopy M)).topologicalClosure) :
    Nonempty (PhaseReadySquareFrame M (wanderingRank phaseCircleS M)) := by
  classical
  let Y := ampShift phaseCircleS n
  let D := hilbertCopy M
  let W := Wold.wander Y D
  let t := wanderingRank phaseCircleS M
  have hi : ∀ x ∈ D, Y x ∈ D := fun x hx => hs (fun i => x i) hx
  haveI : FiniteDimensional ℂ W :=
    (wander_finrank_le circleFourierUnitary_generator circleFourierUnitary_generator_norm D hi).1
  let b : OrthonormalBasis (Fin t) ℂ W := stdOrthonormalBasis ℂ W
  let w (j : Fin t) : PhaseHilbertFamily (Fin n) := b j
  have wmem (j : Fin t) : w j ∈ W := (b j).property
  have hw : Orthonormal ℂ (fun p : ℤ × Fin t => (Y ^ p.1) (w p.2)) :=
    orthonormal_wandering_translates Y D hi b.orthonormal
  let V := Submodule.span ℂ (range (fun p : ℤ × Fin t => (Y ^ p.1) (w p.2)))
  have hWV : Wold.bilateral Y D ≤ V := by
    apply iSup_le
    intro k
    rintro _ ⟨z, hz, rfl⟩
    have hb := b.toBasis.sum_repr ⟨z,hz⟩
    have hz' : (∑ j : Fin t, b.toBasis.repr ⟨z,hz⟩ j • w j) = z :=
      by
        have h := congrArg (W.subtype : W →ₗ[ℂ] PhaseHilbertFamily (Fin n)) hb
        simpa only [map_sum, map_smul, Submodule.subtype_apply, w] using h
    rw [← hz', map_sum]
    exact V.sum_mem fun j _ => by
      rw [map_smul]
      exact V.smul_mem _ (Submodule.subset_span (mem_range_self (k,j)))
  have hrw (j : Fin t) : w j ∈ LinearMap.range K.toLinearMap := by
    rw [hR]
    apply Submodule.le_topologicalClosure
    have hz : (Y ^ (0 : ℤ)) (w j) ∈ Wold.bilateral Y D :=
      Submodule.mem_iSup_of_mem (0 : ℤ) ⟨w j,wmem j,rfl⟩
    simpa using hz
  choose u hu using hrw
  exact phaseB4_ready_of_lifted_wandering_orbit M K C hK w u hu wmem hw
    (hR.symm ▸ (Submodule.topologicalClosure_mono hWV))

/-- This is the exact remaining construction interface for the concrete
two-shift theorem after unconditional B5 descent. -/
def PhaseB4ConstantRangeExistence (n : ℕ) : Prop :=
  ∀ (M : Submodule ℂ (Fin n → PhaseL2)) (ε : ℕ → ℝ),
    IsClosed (M : Set (Fin n → PhaseL2)) → Preserves M (op phaseCircleS) →
    B4.Approx phaseCircleS phaseConcreteFourierZero (phaseActualRotations (ι := Fin n))
      (phaseConcreteB3Model n).modulus ε M →
    Filter.Tendsto ε Filter.atTop (nhds 0) → 0 < wanderingRank phaseCircleS M →
    ∃ (s : ℕ) (K : PhaseHilbertFamily (Fin s) →ₗᵢ[ℂ] PhaseHilbertFamily (Fin n))
      (C : Matrix (Fin n) (Fin s) ℂ),
      (∀ f i, K f i = ∑ j, C i j • f j) ∧
      LinearMap.range K.toLinearMap =
        (Wold.bilateral (ampShift phaseCircleS n) (hilbertCopy M)).topologicalClosure

theorem phaseB4_squareFrame_of_constantRange {n : ℕ} (h : PhaseB4ConstantRangeExistence n) :
    PhaseB4SquareFrameExistence n := by
  intro M ε hc hs hap hε hr
  obtain ⟨s,K,C,hK,hR⟩ := h M ε hc hs hap hε hr
  exact phaseB4_ready_of_constant_range M hs K C hK hR

end Shifts
