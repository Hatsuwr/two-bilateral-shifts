import Shifts.B6VectorFourierBasis

noncomputable section
namespace Shifts
open Set MeasureTheory
open scoped InnerProductSpace

abbrev B6CountableFibre := lp (fun _ : ℕ => ℂ) 2
abbrev B6CircleL2 := Lp B6CountableFibre 2 circleHaar

/-- Explicit Fourier model of an already established countable bilateral
orbit. This is only the model step of B5, not multiplicity descent. -/
theorem b6_circle_model_of_orbit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : E ≃ₗᵢ[ℂ] E} (B : HilbertBasis (ℤ × ℕ) ℂ E)
    (hB : ∀ i j, T (B (i,j)) = B (i+1,j)) :
    ∃ U : E ≃ₗᵢ[ℂ] B6CircleL2, ∀ x : E,
      U (T x) =ᵐ[circleHaar] fun y => circleCoord y • U x y := by
  let a : HilbertBasis ℤ ℂ PhaseL2 := @fourierBasis (1 : ℝ) unitPeriod_pos
  let b : HilbertBasis ℕ ℂ B6CountableFibre := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)
  let C := b6_vectorL2_basis a b
  let U := B.repr.trans C.repr.symm
  have hU (x : E) : C.repr (U x) = B.repr x := C.repr.apply_symm_apply _
  have hA (i : ℤ) : phaseCircleS (a i) = a (i+1) := by
    have ha (j : ℤ) : a j = (fourierLp 2 j : PhaseL2) := congrFun coe_fourierBasis j
    rw [ha, ha, circleFourierUnitary_shift]
  have hscalar (f : PhaseL2) (i : ℤ) : a.repr (phaseCircleS f) i = a.repr f (i-1) := by
    have hp : phaseCircleS (a (i-1)) = a i := by simpa using hA (i-1)
    rw [a.repr_apply_apply, a.repr_apply_apply, ← hp, phaseCircleS.inner_map_map]
  have hcoord (g : B6CircleL2) (i : ℤ) (j : ℕ) :
      C.repr g (i,j) = a.repr ((innerSL ℂ (b j)).compLp g) i := by
    rw [C.repr_apply_apply, a.repr_apply_apply, b6_vectorL2_basis_apply, b6_inner_tensorVector]
  have heq (x : E) (j : ℕ) :
      (innerSL ℂ (b j)).compLp (U (T x)) = phaseCircleS ((innerSL ℂ (b j)).compLp (U x)) := by
    apply a.repr.injective
    ext i
    rw [← hcoord, hscalar, ← hcoord, hU, hU, b6_orbit_repr_shift B hB]
  refine ⟨U, fun x => ?_⟩
  have hx (j : ℕ) : ∀ᵐ y ∂circleHaar,
      ⟪b j, U (T x) y⟫_ℂ = circleCoord y * ⟪b j, U x y⟫_ℂ := by
    filter_upwards [(innerSL ℂ (b j)).coeFn_compLp (U (T x)),
      (innerSL ℂ (b j)).coeFn_compLp (U x),
      circleFourierUnitary_ae ((innerSL ℂ (b j)).compLp (U x))] with y h1 h2 h3
    change (phaseCircleS ((innerSL ℂ (b j)).compLp (U x))) y =
      circleCoord y * ((innerSL ℂ (b j)).compLp (U x)) y at h3
    rw [heq x j, h3, h2] at h1
    exact h1.symm
  filter_upwards [ae_all_iff.mpr hx] with y hy
  change U (T x) y = circleCoord y • U x y
  apply b.repr.injective
  ext j
  rw [b.repr_apply_apply, b.repr_apply_apply, inner_smul_right, hy]

theorem phaseB5_amp_circle_model {T : PhaseL2 ≃ₗᵢ[ℂ] PhaseL2} {r : ℕ}
    (h : InfiniteShift (ampShift T r)) :
    ∃ U : PhaseHilbertFamily (Fin r) ≃ₗᵢ[ℂ] B6CircleL2, ∀ x,
      U (ampShift T r x) =ᵐ[circleHaar] fun y => circleCoord y • U x y := by
  letI : TopologicalSpace.SeparableSpace PhaseL2 := phaseB6_ambient.1
  haveI : TopologicalSpace.SeparableSpace (PhaseHilbertFamily (Fin r)) := by
    change TopologicalSpace.SeparableSpace (Fin r → PhaseL2)
    infer_instance
  haveI : CompleteSpace (PhaseHilbertFamily (Fin r)) := by
    change CompleteSpace (Fin r → PhaseL2)
    infer_instance
  obtain ⟨K, hK, ⟨b⟩⟩ := h.exists_nat_hilbertBasis
  obtain ⟨B,hB⟩ := b6_bilateral_orbit_basis hK b
  exact b6_circle_model_of_orbit B hB

end Shifts
