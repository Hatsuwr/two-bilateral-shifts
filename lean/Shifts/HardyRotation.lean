import Shifts.ConcreteHardy

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace Shifts

local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

def pureHaarRotation (a : UnitAddCircle) : CircleL2 ≃ₗᵢ[ℂ] CircleL2 :=
  haarWeightedRotationUnitary (w := fun _ => 1) a measurable_const (by simp)

theorem pureHaarRotation_ae (a : UnitAddCircle) (f : CircleL2) :
    pureHaarRotation a f =ᵐ[circleHaar] fun x => f (haarRotate a x) := by
  simpa only [one_mul] using
    (haarWeightedRotationUnitary_ae (w := fun _ => 1) a measurable_const (by simp) f)

theorem circleFourier_add_argument (n : ℤ) (a x : UnitAddCircle) :
    fourier n (haarRotate a x) = (fourier n a) * (fourier n x) := by
  simp only [haarRotate, fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]

theorem pureHaarRotation_fourier (a : UnitAddCircle) (n : ℤ) :
    pureHaarRotation a (circleFourierBasis n) = fourier n a • circleFourierBasis n := by
  apply Lp.ext
  have hb : (circleFourierBasis n : CircleL2) =ᵐ[circleHaar] fourier n := by
    simpa only [coe_fourierBasis] using (coeFn_fourierLp (T := (1 : ℝ)) 2 n)
  filter_upwards [pureHaarRotation_ae a (circleFourierBasis n),
    (haarRotate_preserves a).quasiMeasurePreserving.tendsto_ae hb,
    Lp.coeFn_smul (fourier n a) (circleFourierBasis n), hb] with x hu h₁ hs h₂
  rw [hu, hs]
  change circleFourierBasis n (haarRotate a x) = fourier n a * circleFourierBasis n x
  change circleFourierBasis n (haarRotate a x) = fourier n (haarRotate a x) at h₁
  rw [h₁, h₂, circleFourier_add_argument]

theorem pureHaarRotation_preserves_hardy (a : UnitAddCircle) (l : ℤ) (f : CircleL2)
    (hf : f ∈ haarHardyLevel l) : pureHaarRotation a f ∈ haarHardyLevel l := by
  intro k hk
  have h := (pureHaarRotation a).inner_map_map (circleFourierBasis k) f
  rw [pureHaarRotation_fourier, inner_smul_left, hf k hk] at h
  have hn : fourier k a ≠ 0 := by
    have hnorm : ‖(fourier k a : ℂ)‖ = 1 := Circle.norm_coe _
    intro hz
    simp [hz] at hnorm
  exact (mul_eq_zero.mp h).resolve_left ((map_ne_zero _).2 hn)


theorem circleFourier_natPow_preserves_hardy (d : ℕ) (l : ℤ) (f : CircleL2)
    (hf : f ∈ haarHardyLevel l) :
    ((circleFourierUnitary (p := 2)) ^ d) f ∈ haarHardyLevel l := by
  induction d with
  | zero => simpa using hf
  | succ d ih =>
    rw [pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply]
    exact haarHardyLevel_anti (by omega : l ≤ l + 1) (haarHardyLevel_shift l _ ih)

/-- An analytic polynomial matrix after rotation acts on component vectors
by finite sums of nonnegative Fourier shifts. -/
def hardyPolynomialRotation {ι κ : Type*} [Fintype κ] (N : ℕ) (a : UnitAddCircle)
    (c : ι → κ → ℕ → ℂ) (f : κ → CircleL2) (i : ι) : CircleL2 :=
  ∑ j, ∑ d ∈ Finset.range N, c i j d •
    ((circleFourierUnitary (p := 2)) ^ d) (pureHaarRotation a (f j))

theorem hardyPolynomialRotation_preserves {ι κ : Type*} [Fintype κ] (N : ℕ)
    (a : UnitAddCircle) (c : ι → κ → ℕ → ℂ) (l : ℤ) (f : κ → CircleL2)
    (hf : ∀ j, f j ∈ haarHardyLevel l) (i : ι) :
    hardyPolynomialRotation N a c f i ∈ haarHardyLevel l := by
  refine (haarHardyLevel l).sum_mem fun j _ => (haarHardyLevel l).sum_mem fun d _ => ?_
  exact (haarHardyLevel l).smul_mem _ (circleFourier_natPow_preserves_hardy d l _
    (pureHaarRotation_preserves_hardy a l _ (hf j)))

theorem hardyPolynomialRotation_advances {ι κ : Type*} [Fintype κ] (N : ℕ)
    (a : UnitAddCircle) (c : ι → κ → ℕ → ℂ) (hc : ∀ i j, c i j 0 = 0)
    (l : ℤ) (f : κ → CircleL2) (hf : ∀ j, f j ∈ haarHardyLevel l) (i : ι) :
    hardyPolynomialRotation N a c f i ∈ haarHardyLevel (l+1) := by
  refine (haarHardyLevel (l+1)).sum_mem fun j _ => (haarHardyLevel (l+1)).sum_mem fun d _ => ?_
  rcases d with _ | d
  · simp [hc]
  · rw [pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply]
    exact (haarHardyLevel (l+1)).smul_mem _ (haarHardyLevel_shift l _
      (circleFourier_natPow_preserves_hardy d l _ (pureHaarRotation_preserves_hardy a l _ (hf j))))


theorem circleFourierUnitary_natPow_ae (d : ℕ) (f : CircleL2) :
    ((circleFourierUnitary (p := 2)) ^ d) f =ᵐ[circleHaar]
      fun x => circleCoord x ^ d * f x := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply]
    filter_upwards [circleFourierUnitary_ae (((circleFourierUnitary (p := 2)) ^ d) f), ih]
      with x h hx
    rw [h, hx, pow_succ', mul_assoc]

private theorem circleLp_sum_ae {ι : Type*} (s : Finset ι) (f : ι → CircleL2)
    (g : ι → UnitAddCircle → ℂ) (hg : ∀ i ∈ s, f i =ᵐ[circleHaar] g i) :
    ((∑ i ∈ s, f i : CircleL2) : UnitAddCircle → ℂ) =ᵐ[circleHaar] fun x => ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℂ 2 circleHaar
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (f i) (∑ j ∈ s, f j),
      hg i (Finset.mem_insert_self _ _), ih (fun j hj => hg j (Finset.mem_insert_of_mem hj))]
      with x h h₁ h₂
    rw [h, Pi.add_apply, h₁, h₂]

theorem hardyPolynomialRotation_ae {ι κ : Type*} [Fintype κ] (N : ℕ)
    (a : UnitAddCircle) (c : ι → κ → ℕ → ℂ) (f : κ → CircleL2) (i : ι) :
    hardyPolynomialRotation N a c f i =ᵐ[circleHaar] fun x =>
      ∑ j, ∑ d ∈ Finset.range N, c i j d * circleCoord x ^ d * f j (haarRotate a x) := by
  unfold hardyPolynomialRotation
  refine circleLp_sum_ae Finset.univ _ _ fun j _ =>
    circleLp_sum_ae (Finset.range N) _ _ fun d _ => ?_
  filter_upwards [Lp.coeFn_smul (c i j d)
    (((circleFourierUnitary (p := 2)) ^ d) (pureHaarRotation a (f j))),
    circleFourierUnitary_natPow_ae d (pureHaarRotation a (f j)),
    pureHaarRotation_ae a (f j)] with x hs hm hr
  simp only [hs, Pi.smul_apply, smul_eq_mul, hm, hr, mul_assoc]


theorem pureHaarRotation_constant_coeff (a : UnitAddCircle) (f : CircleL2) :
    ⟪circleFourierBasis 0, pureHaarRotation a f⟫_ℂ = ⟪circleFourierBasis 0, f⟫_ℂ := by
  have h := (pureHaarRotation a).inner_map_map (circleFourierBasis 0) f
  simpa only [pureHaarRotation_fourier, fourier_zero, one_smul] using h

theorem hardyPolynomialRotation_constant_coeff {ι κ : Type*} [Fintype κ] {N : ℕ}
    (hN : 0 < N) (a : UnitAddCircle) (c : ι → κ → ℕ → ℂ) (f : κ → CircleL2)
    (hf : ∀ j, f j ∈ haarHardyLevel 0) (i : ι) :
    ⟪circleFourierBasis 0, hardyPolynomialRotation N a c f i⟫_ℂ =
      ∑ j, c i j 0 * ⟪circleFourierBasis 0, f j⟫_ℂ := by
  classical
  unfold hardyPolynomialRotation
  simp only [inner_sum, inner_smul_right]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_eq_single 0]
  · change c i j 0 * ⟪circleFourierBasis 0, pureHaarRotation a (f j)⟫_ℂ = _
    rw [pureHaarRotation_constant_coeff]
  · intro d hd hne
    obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
    rw [pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply]
    have hh := haarHardyLevel_shift 0 _
      (circleFourier_natPow_preserves_hardy e 0 _ (pureHaarRotation_preserves_hardy a 0 _ (hf j)))
    rw [hh 0 (by decide), mul_zero]
  · exact fun h => (h (Finset.mem_range.mpr hN)).elim

end Shifts
