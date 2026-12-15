import Mathlib.Analysis.Fourier.AddCircle
import Shifts.WeightedRotationLp
import Shifts.Cyclic

/-! Concrete probability Haar circle and its Fourier shift. -/
noncomputable section

open MeasureTheory Function
open scoped ENNReal ComplexConjugate

namespace Shifts

abbrev UnitAddCircle := AddCircle (1 : ℝ)

local instance unitPeriod_pos : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

abbrev circleHaar : Measure UnitAddCircle := AddCircle.haarAddCircle

def haarRotate (a : UnitAddCircle) (x : UnitAddCircle) : UnitAddCircle := a + x

theorem haarRotate_preserves (a : UnitAddCircle) :
    MeasurePreserving (haarRotate a) circleHaar circleHaar :=
  measurePreserving_add_left circleHaar a

theorem haarRotate_iterate (a : UnitAddCircle) (n : ℕ) (x : UnitAddCircle) :
    (haarRotate a)^[n] x = n • a + x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply, ih, haarRotate, succ_nsmul, add_assoc]

def rationalAngle (q : ℕ) : UnitAddCircle := ((1 / (q : ℝ) : ℝ) : UnitAddCircle)

theorem rationalAngle_order {q : ℕ} (hq : q ≠ 0) :
    addOrderOf (rationalAngle q) = q :=
  AddCircle.addOrderOf_period_div (p := (1 : ℝ)) (Nat.pos_of_ne_zero hq)

theorem rationalAngle_period {q : ℕ} (hq : q ≠ 0) (x : UnitAddCircle) :
    (haarRotate (rationalAngle q))^[q] x = x := by
  rw [haarRotate_iterate, rationalAngle, ← AddCircle.coe_nsmul]
  have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  rw [nsmul_eq_mul, mul_one_div, div_self hqr, AddCircle.coe_period, zero_add]

abbrev circleCoord : C(UnitAddCircle, ℂ) := fourier 1

theorem circleCoord_norm (x : UnitAddCircle) : ‖circleCoord x‖ = 1 := by
  change ‖fourier 1 x‖ = 1
  rw [fourier_one]
  exact Circle.norm_coe _

theorem circleCoord_add (a x : UnitAddCircle) :
    circleCoord (haarRotate a x) = circleCoord a * circleCoord x := by
  simp only [haarRotate, fourier_one, AddCircle.toCircle_add, Circle.coe_mul]

theorem circleCoord_zero : circleCoord 0 = 1 :=
  fourier_eval_zero 1

theorem circleCoord_rational_pow {q : ℕ} (hq : q ≠ 0) :
    circleCoord (rationalAngle q) ^ q = 1 := by
  have h (i : ℕ) (x : UnitAddCircle) :
      circleCoord ((haarRotate (rationalAngle q))^[i] x) =
        circleCoord (rationalAngle q) ^ i * circleCoord x := by
    induction i generalizing x with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply, ih, circleCoord_add, pow_succ, mul_assoc]
  simpa only [rationalAngle_period hq, circleCoord_zero, mul_one] using (h q 0).symm

theorem circleCoord_rational_exp (q : ℕ) :
    circleCoord (rationalAngle q) = Complex.exp (2 * Real.pi * Complex.I / (q : ℂ)) := by
  unfold rationalAngle
  rw [fourier_coe_apply]
  push_cast
  simp
  ring_nf

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Multiplication by the first Fourier character. -/
def circleFourierGenerator : Lp ℂ p circleHaar →ₗᵢ[ℂ] Lp ℂ p circleHaar :=
  weightedCompositionLp circleCoord.continuous.measurable.aestronglyMeasurable
    (.of_forall circleCoord_norm) id (MeasurePreserving.id circleHaar)

theorem circleFourierGenerator_ae (f : Lp ℂ p circleHaar) :
    circleFourierGenerator f =ᵐ[circleHaar] fun x => circleCoord x * f x := by
  exact (weightedCompositionLp_ae circleCoord.continuous.measurable.aestronglyMeasurable
    (.of_forall circleCoord_norm) id (MeasurePreserving.id circleHaar) f)

theorem circleFourierGenerator_shift (n : ℤ) :
    circleFourierGenerator (fourierLp p n : Lp ℂ p circleHaar) = fourierLp p (n + 1) := by
  apply Lp.ext
  filter_upwards [circleFourierGenerator_ae (fourierLp p n : Lp ℂ p circleHaar),
    (coeFn_fourierLp p n : (fourierLp p n : Lp ℂ p circleHaar) =ᵐ[circleHaar] fourier n),
    (coeFn_fourierLp p (n+1) : (fourierLp p (n+1) : Lp ℂ p circleHaar) =ᵐ[circleHaar]
      fourier (n+1))] with x h h₁ h₂
  rw [h, h₁, h₂, fourier_add]
  exact mul_comm _ _

theorem circleFourier_dense (hp : p ≠ ∞) :
    (Submodule.span ℂ (Set.range (fun n : ℤ => (fourierLp p n : Lp ℂ p circleHaar)))).topologicalClosure = ⊤ :=
  span_fourierLp_closure_eq_top hp

/-- Weighted composition on Haar-circle Lp is onto: the inverse rotates
back and multiplies by the conjugate of the forward weight there. -/
theorem haarWeightedRotation_surjective (a : UnitAddCircle) {w : UnitAddCircle → ℂ}
    (hw : Measurable w) (hn : ∀ x, ‖w x‖ = 1) :
    Surjective (weightedCompositionLp (p := p) hw.aestronglyMeasurable
      (.of_forall hn) (haarRotate a) (haarRotate_preserves a)) := by
  intro f
  let v : UnitAddCircle → ℂ := fun x => conj (w (haarRotate (-a) x))
  have hv : Measurable v :=
    continuous_star.measurable.comp (hw.comp (haarRotate_preserves (-a)).measurable)
  have hvn (x : UnitAddCircle) : ‖v x‖ = 1 := by simp [v, hn]
  let b := weightedCompositionLp hv.aestronglyMeasurable (.of_forall hvn)
    (haarRotate (-a)) (haarRotate_preserves (-a)) f
  refine ⟨b, Lp.ext ?_⟩
  have hb := weightedCompositionLp_ae hv.aestronglyMeasurable (.of_forall hvn)
    (haarRotate (-a)) (haarRotate_preserves (-a)) f
  filter_upwards [weightedCompositionLp_ae hw.aestronglyMeasurable (.of_forall hn)
    (haarRotate a) (haarRotate_preserves a) b,
    (haarRotate_preserves a).quasiMeasurePreserving.tendsto_ae hb] with x hx hx'
  have hrot : haarRotate (-a) (haarRotate a x) = x := by simp [haarRotate]
  change b (haarRotate a x) = v (haarRotate a x) *
    f (haarRotate (-a) (haarRotate a x)) at hx'
  rw [hx, hx', hrot]
  simp [v, hrot, ← mul_assoc, Complex.mul_conj', hn]

def haarWeightedRotationUnitary (a : UnitAddCircle) {w : UnitAddCircle → ℂ}
    (hw : Measurable w) (hn : ∀ x, ‖w x‖ = 1) : Lp ℂ p circleHaar ≃ₗᵢ[ℂ] Lp ℂ p circleHaar :=
  LinearIsometryEquiv.ofSurjective _ (haarWeightedRotation_surjective a hw hn)

/-- The unitary multiplier used as the simple bilateral shift on Haar Lp. -/
def circleFourierUnitary : Lp ℂ p circleHaar ≃ₗᵢ[ℂ] Lp ℂ p circleHaar := by
  have hr : haarRotate 0 = id := by funext x; simp [haarRotate]
  exact LinearIsometryEquiv.ofSurjective circleFourierGenerator
    (by simpa only [circleFourierGenerator, hr] using
      (haarWeightedRotation_surjective (p := p) 0 circleCoord.continuous.measurable
        circleCoord_norm))

theorem circleFourierUnitary_ae (f : Lp ℂ p circleHaar) :
    circleFourierUnitary f =ᵐ[circleHaar] fun x => circleCoord x * f x :=
  circleFourierGenerator_ae f

theorem circleFourierGenerator_natPow (n : ℕ) (f : Lp ℂ p circleHaar) :
    (((circleFourierGenerator (p := p)).toLinearMap ^ n) f) =ᵐ[circleHaar]
      fun x => circleCoord x ^ n * f x := by
  simpa only [circleFourierGenerator, Function.iterate_id, id_eq, Finset.prod_const,
    Finset.card_range] using weightedCompositionLp_pow_ae
    circleCoord.continuous.measurable.aestronglyMeasurable (.of_forall circleCoord_norm)
    id (MeasurePreserving.id circleHaar) f n

theorem haarWeightedRotationUnitary_ae (a : UnitAddCircle) {w : UnitAddCircle → ℂ}
    (hw : Measurable w) (hn : ∀ x, ‖w x‖ = 1) (f : Lp ℂ p circleHaar) :
    haarWeightedRotationUnitary a hw hn f =ᵐ[circleHaar] fun x => w x * f (haarRotate a x) :=
  weightedCompositionLp_ae hw.aestronglyMeasurable (.of_forall hn)
    (haarRotate a) (haarRotate_preserves a) f

/-- The Haar weighted rotation implements the circle-character covariance. -/
theorem haarWeightedRotationUnitary_covariance (a : UnitAddCircle) {w : UnitAddCircle → ℂ}
    (hw : Measurable w) (hn : ∀ x, ‖w x‖ = 1) (f : Lp ℂ p circleHaar) :
    haarWeightedRotationUnitary a hw hn (circleFourierUnitary f) =
      circleCoord a • circleFourierUnitary (haarWeightedRotationUnitary a hw hn f) := by
  let U := haarWeightedRotationUnitary (p := p) a hw hn
  let S := circleFourierUnitary (p := p)
  apply Lp.ext
  filter_upwards [haarWeightedRotationUnitary_ae a hw hn (S f),
    (haarRotate_preserves a).quasiMeasurePreserving.tendsto_ae (circleFourierUnitary_ae f),
    Lp.coeFn_smul (circleCoord a) (S (U f)), circleFourierUnitary_ae (U f),
    haarWeightedRotationUnitary_ae a hw hn f] with x hUS hSR hsm hSU hU
  change U (S f) x = (circleCoord a • S (U f)) x
  rw [hUS, hsm]
  change w x * S f (haarRotate a x) = circleCoord a * S (U f) x
  change S f (haarRotate a x) = circleCoord (haarRotate a x) * f (haarRotate a x) at hSR
  rw [hSR, hSU, hU, circleCoord_add]
  ring

theorem circleFourierUnitary_shift (n : ℤ) :
    circleFourierUnitary (fourierLp p n : Lp ℂ p circleHaar) = fourierLp p (n + 1) :=
  circleFourierGenerator_shift n

theorem circleFourierUnitary_zpow (n : ℤ) :
    ((circleFourierUnitary (p := p)) ^ n) (fourierLp p 0) = fourierLp p n := by
  induction n using Int.induction_on with
  | hz => simp
  | hp n ih =>
    rw [add_comm, zpow_add, zpow_one, LinearIsometryEquiv.coe_mul, Function.comp_apply, ih,
      circleFourierUnitary_shift, add_comm]
  | hn n ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add, LinearIsometryEquiv.coe_mul, Function.comp_apply,
      ih, zpow_neg, zpow_one, LinearIsometryEquiv.coe_inv]
    apply (circleFourierUnitary (p := p)).injective
    rw [LinearIsometryEquiv.apply_symm_apply, circleFourierUnitary_shift]
    congr 1
    omega

open scoped InnerProductSpace in
theorem circleFourierUnitary_generator :
    FourierGenerator (circleFourierUnitary (p := 2)) (fourierLp 2 0) := by
  intro f
  simp only [circleFourierUnitary_zpow]
  let b := @fourierBasis (1 : ℝ) unitPeriod_pos
  refine (b.hasSum_repr f).congr_fun ?_
  intro i
  rw [b.repr_apply_apply]
  have hb : b i = (fourierLp 2 i : Lp ℂ 2 circleHaar) := congrFun coe_fourierBasis i
  rw [hb]

theorem circleFourierUnitary_generator_norm :
    ‖(fourierLp 2 0 : Lp ℂ 2 circleHaar)‖ = 1 :=
  (orthonormal_fourier (T := (1 : ℝ))).1 0

/-- The weight from the B1 coboundary on the concrete Haar circle. -/
def rationalWeight (q m : ℕ) (Ψ : ℂ → ℂ) (x : UnitAddCircle) : ℂ :=
  circleCoboundaryWeight (circleCoord (rationalAngle q)) m Ψ (circleCoord x)

theorem rationalWeight_measurable (q m : ℕ) {Ψ : ℂ → ℂ} (hΨ : Measurable Ψ) :
    Measurable (rationalWeight q m Ψ) := by
  have hz := circleCoord.continuous.measurable
  exact ((hz.pow_const m).mul ((continuous_star.measurable).comp (hΨ.comp hz))).mul
    (hΨ.comp (measurable_const.mul hz))

theorem rationalWeight_norm (q m : ℕ) {Ψ : ℂ → ℂ} (hΨ : ∀ z, ‖Ψ z‖ = 1)
    (x : UnitAddCircle) : ‖rationalWeight q m Ψ x‖ = 1 := by
  simp [rationalWeight, circleCoboundaryWeight, norm_mul, norm_pow, hΨ, circleCoord_norm]

def rationalWeightedHaarRotation (q m : ℕ) {Ψ : ℂ → ℂ} (hΨ : Measurable Ψ)
    (hunit : ∀ z, ‖Ψ z‖ = 1) : Lp ℂ p circleHaar →ₗᵢ[ℂ] Lp ℂ p circleHaar :=
  weightedCompositionLp (rationalWeight_measurable q m hΨ).aestronglyMeasurable
    (.of_forall (rationalWeight_norm q m hunit)) (haarRotate (rationalAngle q))
    (haarRotate_preserves _)

def rationalWeightedHaarUnitary (q m : ℕ) {Ψ : ℂ → ℂ} (hΨ : Measurable Ψ)
    (hunit : ∀ z, ‖Ψ z‖ = 1) : Lp ℂ p circleHaar ≃ₗᵢ[ℂ] Lp ℂ p circleHaar :=
  haarWeightedRotationUnitary (rationalAngle q) (rationalWeight_measurable q m hΨ)
    (rationalWeight_norm q m hunit)

theorem rationalWeightedHaarUnitary_apply (q m : ℕ) {Ψ : ℂ → ℂ} (hΨ : Measurable Ψ)
    (hunit : ∀ z, ‖Ψ z‖ = 1) (f : Lp ℂ p circleHaar) :
    rationalWeightedHaarUnitary q m hΨ hunit f = rationalWeightedHaarRotation q m hΨ hunit f :=
  rfl

theorem rationalWeightedHaarRotation_period {q m : ℕ} (hq : q ≠ 0) {Ψ : ℂ → ℂ}
    (hΨ : Measurable Ψ) (hunit : ∀ z, ‖Ψ z‖ = 1) (f : Lp ℂ p circleHaar) :
    (((rationalWeightedHaarRotation q m hΨ hunit).toLinearMap ^ q) f) =ᵐ[circleHaar]
      fun x => (circleCoord (rationalAngle q) ^ (m * (q * (q - 1) / 2)) *
        circleCoord x ^ (m * q)) * f x := by
  exact weightedCircleCompositionLp_period_ae (circleCoord_rational_pow hq) Ψ hunit
    circleCoord (haarRotate (rationalAngle q)) (haarRotate_preserves _)
    (circleCoord_add _) (rationalAngle_period hq)
    (rationalWeight_measurable q m hΨ).aestronglyMeasurable
    (.of_forall (rationalWeight_norm q m hunit)) f

/-- Closed-orbit identity as an equality of operators on the concrete Lp
space, rather than only an equality of their pointwise representatives. -/
theorem rationalWeightedHaarRotation_period_linear {q m : ℕ} (hq : q ≠ 0) {Ψ : ℂ → ℂ}
    (hΨ : Measurable Ψ) (hunit : ∀ z, ‖Ψ z‖ = 1) :
    ((rationalWeightedHaarRotation q m hΨ hunit :
      Lp ℂ p circleHaar →ₗᵢ[ℂ] Lp ℂ p circleHaar).toLinearMap ^ q) =
      circleCoord (rationalAngle q) ^ (m * (q * (q - 1) / 2)) •
        ((circleFourierGenerator (p := p)).toLinearMap ^ (m * q)) := by
  ext f
  let phase := circleCoord (rationalAngle q) ^ (m * (q * (q - 1) / 2))
  let g := ((circleFourierGenerator (p := p)).toLinearMap ^ (m * q)) f
  filter_upwards [rationalWeightedHaarRotation_period hq hΨ hunit f,
    Lp.coeFn_smul phase g, circleFourierGenerator_natPow (m * q) f] with x hU hphase hS
  change (((rationalWeightedHaarRotation q m hΨ hunit).toLinearMap ^ q) f) x =
    (phase • g) x
  rw [hU, hphase]
  change (phase * circleCoord x ^ (m * q)) * f x = phase * g x
  rw [hS, mul_assoc]

end Shifts
