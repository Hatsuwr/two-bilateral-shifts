import Shifts.PhaseB4SquareFrameAdapter
import Shifts.B4Square

noncomputable section
namespace Shifts
open Set
open scoped InnerProductSpace

variable {n s : ℕ}

/-- Any constant-matrix isometric inclusion intertwines the actual
amplified circle shifts. This does not construct the inclusion or assert
its surjectivity onto the signed translate span. -/
theorem phaseConstantFibre_zpow_intertwines
    (K : PhaseHilbertFamily (Fin s) →ₗᵢ[ℂ] PhaseHilbertFamily (Fin n))
    (C : Matrix (Fin n) (Fin s) ℂ)
    (hK : ∀ f i, K f i = ∑ j, C i j • f j)
    (k : ℤ) (f : PhaseHilbertFamily (Fin s)) :
    K ((ampShift phaseCircleS s ^ k) f) = (ampShift phaseCircleS n ^ k) (K f) := by
  apply (WithLp.equiv 2 (Fin n → PhaseL2)).injective
  funext i
  change K ((ampShift phaseCircleS s ^ k) f) i = ((ampShift phaseCircleS n ^ k) (K f)) i
  rw [ampShift_zpow_apply, hK, hK]
  simp_rw [ampShift_zpow_apply]
  have h := map_sum (phaseCircleS ^ k).toLinearEquiv.toLinearMap
    (fun j : Fin s => C i j • f j) Finset.univ
  change (phaseCircleS ^ k) (∑ j : Fin s, C i j • f j) =
    ∑ j : Fin s, (phaseCircleS ^ k) (C i j • f j) at h
  rw [h]
  simp only [map_smul]

/-- Once columns lift through the constant inclusion, their bilateral
orthogonality transfers back along that same isometry. -/
theorem phaseConstantFibre_orbit_orthonormal
    (K : PhaseHilbertFamily (Fin s) →ₗᵢ[ℂ] PhaseHilbertFamily (Fin n))
    (C : Matrix (Fin n) (Fin s) ℂ)
    (hK : ∀ f i, K f i = ∑ j, C i j • f j)
    {t : ℕ} (w : Fin t → PhaseHilbertFamily (Fin n))
    (u : Fin t → PhaseHilbertFamily (Fin s)) (hu : ∀ j, K (u j) = w j)
    (hw : Orthonormal ℂ (fun p : ℤ × Fin t => (ampShift phaseCircleS n ^ p.1) (w p.2))) :
    Orthonormal ℂ (fun p : ℤ × Fin t => (ampShift phaseCircleS s ^ p.1) (u p.2)) := by
  rw [← K.orthonormal_comp_iff]
  convert hw using 1
  funext p
  exact (phaseConstantFibre_zpow_intertwines K C hK p.1 (u p.2)).trans
    (congrArg (ampShift phaseCircleS n ^ p.1) (hu p.2))

/-- The dense span of lifted orbits is recovered from the exact range of
the inclusion, so the square-count step has no hidden surjectivity input. -/
theorem phaseConstantFibre_orbit_dense
    (K : PhaseHilbertFamily (Fin s) →ₗᵢ[ℂ] PhaseHilbertFamily (Fin n))
    (C : Matrix (Fin n) (Fin s) ℂ)
    (hK : ∀ f i, K f i = ∑ j, C i j • f j)
    {t : ℕ} (w : Fin t → PhaseHilbertFamily (Fin n))
    (u : Fin t → PhaseHilbertFamily (Fin s)) (hu : ∀ j, K (u j) = w j)
    (hd : LinearMap.range K.toLinearMap ≤ (Submodule.span ℂ
      (range (fun p : ℤ × Fin t => (ampShift phaseCircleS n ^ p.1) (w p.2)))).topologicalClosure) :
    ⊤ ≤ (Submodule.span ℂ
      (range (fun p : ℤ × Fin t => (ampShift phaseCircleS s ^ p.1) (u p.2)))).topologicalClosure := by
  let a p := (ampShift phaseCircleS s ^ (p : ℤ × Fin t).1) (u p.2)
  let b p := (ampShift phaseCircleS n ^ (p : ℤ × Fin t).1) (w p.2)
  have heq (p : ℤ × Fin t) : K (a p) = b p :=
    (phaseConstantFibre_zpow_intertwines K C hK p.1 (u p.2)).trans
      (congrArg (ampShift phaseCircleS n ^ p.1) (hu p.2))
  let S := Submodule.span ℂ (range a)
  have himg : K '' (S : Set _) = (Submodule.span ℂ (range b) : Set _) := by
    change (↑(S.map K.toLinearMap) : Set (PhaseHilbertFamily (Fin n))) = _
    rw [Submodule.map_span, ← range_comp]
    rw [show K.toLinearMap ∘ a = b from funext heq]
  intro x _
  change x ∈ (S.topologicalClosure : Set _)
  rw [Submodule.topologicalClosure_coe, K.isometry.isEmbedding.closure_eq_preimage_closure_image, himg]
  exact hd (LinearMap.mem_range_self K.toLinearMap x)

theorem phaseConstantFibre_square_count
    (K : PhaseHilbertFamily (Fin s) →ₗᵢ[ℂ] PhaseHilbertFamily (Fin n))
    (C : Matrix (Fin n) (Fin s) ℂ)
    (hK : ∀ f i, K f i = ∑ j, C i j • f j)
    {t : ℕ} (w : Fin t → PhaseHilbertFamily (Fin n))
    (u : Fin t → PhaseHilbertFamily (Fin s)) (hu : ∀ j, K (u j) = w j)
    (hw : Orthonormal ℂ (fun p : ℤ × Fin t => (ampShift phaseCircleS n ^ p.1) (w p.2)))
    (hd : LinearMap.range K.toLinearMap ≤ (Submodule.span ℂ
      (range (fun p : ℤ × Fin t => (ampShift phaseCircleS n ^ p.1) (w p.2)))).topologicalClosure) :
    t = s :=
  B4.full_multiplicity circleFourierUnitary_generator circleFourierUnitary_generator_norm u
    (phaseConstantFibre_orbit_orthonormal K C hK w u hu hw)
    (phaseConstantFibre_orbit_dense K C hK w u hu hd)

end Shifts
