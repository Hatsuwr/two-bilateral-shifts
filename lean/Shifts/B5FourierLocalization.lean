import Shifts.B6CircleTransportedSplit
import Shifts.B4FourierL1Bridge

noncomputable section
namespace Shifts
open Set Filter MeasureTheory
open scoped InnerProductSpace

/-- A global inner product after a power of circle multiplication is
the corresponding L¹ Fourier moment. -/
theorem b5_inner_fourier_moment
    (Z : B6CircleL2 ≃ₗᵢ[ℂ] B6CircleL2)
    (hZ : ∀ n : ℤ, ∀ g : B6CircleL2, ((Z ^ n) g : UnitAddCircle → B6CountableFibre) =ᵐ[circleHaar]
      fun y => fourier (T := (1 : ℝ)) n y • g y)
    (f g : B6CircleL2) (n : ℤ) :
    (∫ y, fourier (T := (1 : ℝ)) n y * ⟪f y, g y⟫_ℂ ∂circleHaar) = ⟪f, (Z ^ n) g⟫_ℂ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hZ n g] with y hy
  rw [hy, inner_smul_right]

/-- Obtain pointwise adjoint pairings directly from Fourier uniqueness,
without a Fejér cutoff or an operator-field assumption. -/
theorem b5_ae_adjoint_pairing_of_moments
    (Z : B6CircleL2 ≃ₗᵢ[ℂ] B6CircleL2)
    (hZ : ∀ n : ℤ, ∀ g : B6CircleL2, ((Z ^ n) g : UnitAddCircle → B6CountableFibre) =ᵐ[circleHaar]
      fun y => fourier (T := (1 : ℝ)) n y • g y)
    (C : B6CircleL2 →L[ℂ] B6CircleL2)
    (hC : ∀ n : ℤ, ∀ g, C ((Z ^ n) g) = (Z ^ n) (C g))
    (f g : B6CircleL2) :
    ∀ᵐ y ∂circleHaar, ⟪f y, C g y⟫_ℂ = ⟪(ContinuousLinearMap.adjoint C f) y, g y⟫_ℂ := by
  let D := ContinuousLinearMap.adjoint C
  let h (y : UnitAddCircle) : ℂ := ⟪f y, C g y⟫_ℂ - ⟪D f y, g y⟫_ℂ
  have hi : Integrable h circleHaar := (L2.integrable_inner f (C g)).sub (L2.integrable_inner (D f) g)
  have hm (n : ℤ) : (∫ y, fourier (T := (1 : ℝ)) n y * h y ∂circleHaar) = 0 := by
    let χ := fourier (T := (1 : ℝ)) n
    have hχ (u : UnitAddCircle) : ‖χ u‖ ≤ 1 := by
      simpa only [χ, fourier_norm] using χ.norm_coe_le_norm u
    have hiχ {q : UnitAddCircle → ℂ} (hq : Integrable q circleHaar) :
        Integrable (fun y => χ y * q y) circleHaar :=
      hq.bdd_mul' χ.continuous.aestronglyMeasurable (.of_forall hχ)
    change (∫ y, χ y * (⟪f y,C g y⟫_ℂ - ⟪D f y,g y⟫_ℂ) ∂circleHaar) = 0
    simp only [mul_sub]
    rw [integral_sub (hiχ (L2.integrable_inner f (C g))) (hiχ (L2.integrable_inner (D f) g))]
    change ((∫ y, fourier (T := (1 : ℝ)) n y * ⟪f y,C g y⟫_ℂ ∂circleHaar) -
      (∫ y, fourier (T := (1 : ℝ)) n y * ⟪D f y,g y⟫_ℂ ∂circleHaar)) = 0
    rw [b5_inner_fourier_moment Z hZ, b5_inner_fourier_moment Z hZ, ← hC]
    exact sub_eq_zero.mpr ((ContinuousLinearMap.adjoint_inner_left C _ _).symm)
  filter_upwards [B4.ae_zero_of_fourier_tests circleHaar h hi hm] with y hy
  exact sub_eq_zero.mp hy

/-- Restrict an L² vector to a measurable subset of the circle. -/
def b5_restrictL2 {s : Set UnitAddCircle} (hs : MeasurableSet s)
    (g : B6CircleL2) : B6CircleL2 :=
  ((Lp.memLp g).indicator hs).toLp (s.indicator g)

theorem b5_restrictL2_ae {s : Set UnitAddCircle} (hs : MeasurableSet s) (g : B6CircleL2) :
    b5_restrictL2 hs g =ᵐ[circleHaar] s.indicator g :=
  MemLp.coeFn_toLp _

set_option maxHeartbeats 800000 in
/-- Any bounded operator with the pointwise adjoint relation commutes
with every measurable indicator. Only a countable set of tests is
needed to synchronize the a.e. equalities. -/
theorem b5_commutes_indicator_of_pairing (C : B6CircleL2 →L[ℂ] B6CircleL2)
    (hp : ∀ f g : B6CircleL2, ∀ᵐ y ∂circleHaar,
      ⟪f y, C g y⟫_ℂ = ⟪(ContinuousLinearMap.adjoint C f) y, g y⟫_ℂ)
    {s : Set UnitAddCircle} (hs : MeasurableSet s) (g : B6CircleL2) :
    C (b5_restrictL2 hs g) = b5_restrictL2 hs (C g) := by
  let b : HilbertBasis ℕ ℂ B6CountableFibre := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)
  let f (j : ℕ) : B6CircleL2 := Lp.const 2 circleHaar (b j)
  have h (j : ℕ) : ∀ᵐ y ∂circleHaar,
      ⟪b j, C (b5_restrictL2 hs g) y⟫_ℂ = ⟪b j, b5_restrictL2 hs (C g) y⟫_ℂ := by
    filter_upwards [hp (f j) (b5_restrictL2 hs g), hp (f j) g,
      Lp.coeFn_const (p := 2) (μ := circleHaar) (b j),
      b5_restrictL2_ae hs g, b5_restrictL2_ae hs (C g)] with y h1 h2 hc hg hcg
    change f j y = b j at hc
    let D := ContinuousLinearMap.adjoint C
    let u : B6CountableFibre := f j y
    let v : B6CountableFibre := b j
    let q : B6CountableFibre := D (f j) y
    let e : B6CountableFibre := C (b5_restrictL2 hs g) y
    let e' : B6CountableFibre := b5_restrictL2 hs (C g) y
    have hh1 : ⟪u,e⟫_ℂ = ⟪q,b5_restrictL2 hs g y⟫_ℂ := h1
    have hh2 : ⟪u,C g y⟫_ℂ = ⟪q,g y⟫_ℂ := h2
    change u = v at hc
    change ⟪v,e⟫_ℂ = ⟪v,e'⟫_ℂ
    calc
      _ = ⟪u,e⟫_ℂ := congrArg (fun z : B6CountableFibre => ⟪z,e⟫_ℂ) hc.symm
      _ = ⟪q,b5_restrictL2 hs g y⟫_ℂ := hh1
      _ = ⟪q,s.indicator g y⟫_ℂ := congrArg (fun z : B6CountableFibre => ⟪q,z⟫_ℂ) hg
      _ = ⟪u,s.indicator (C g) y⟫_ℂ := by
        by_cases hy : y ∈ s
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
          exact hh2.symm
        · rw [Set.indicator_of_not_mem hy, Set.indicator_of_not_mem hy, inner_zero_right, inner_zero_right]
      _ = ⟪u,e'⟫_ℂ := congrArg (fun z : B6CountableFibre => ⟪u,z⟫_ℂ) hcg.symm
      _ = _ := congrArg (fun z : B6CountableFibre => ⟪z,e'⟫_ℂ) hc
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr h] with y hy
  apply b.repr.injective
  ext j
  rw [b.repr_apply_apply, b.repr_apply_apply, hy]

end Shifts
