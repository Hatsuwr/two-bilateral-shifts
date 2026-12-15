import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Shifts.WeightedRotation

/-! The measure-theoretic operator, with the measure-preserving rotation and
unit weight supplied. A concrete circle rotation is a later specialization. -/

noncomputable section

open MeasureTheory Function Finset
open scoped ENNReal

namespace Shifts

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}

private theorem weight_memLp {w : Ω → ℂ} (hw : AEStronglyMeasurable w μ)
    (hn : ∀ᵐ x ∂μ, ‖w x‖ = 1) (f : Lp ℂ p μ) :
    MemLp (fun x => w x * f x) p μ := by
  refine (Lp.memLp f).of_le_mul (c := 1) (hw.mul (Lp.memLp f).1) ?_
  filter_upwards [hn] with x hx
  simp [norm_mul, hx]

private def weightApply {w : Ω → ℂ} (hw : AEStronglyMeasurable w μ)
    (hn : ∀ᵐ x ∂μ, ‖w x‖ = 1) (f : Lp ℂ p μ) : Lp ℂ p μ :=
  (weight_memLp hw hn f).toLp _

private theorem weightApply_ae {w : Ω → ℂ} (hw : AEStronglyMeasurable w μ)
    (hn : ∀ᵐ x ∂μ, ‖w x‖ = 1) (f : Lp ℂ p μ) :
    weightApply hw hn f =ᵐ[μ] fun x => w x * f x :=
  (weight_memLp hw hn f).coeFn_toLp

/-- Multiplication by an almost-everywhere unimodular measurable weight. -/
def unimodularWeightLp [Fact (1 ≤ p)] {w : Ω → ℂ} (hw : AEStronglyMeasurable w μ)
    (hn : ∀ᵐ x ∂μ, ‖w x‖ = 1) : Lp ℂ p μ →ₗᵢ[ℂ] Lp ℂ p μ where
  toLinearMap :=
    { toFun := weightApply hw hn
      map_add' f g := by
        apply Lp.ext
        filter_upwards [weightApply_ae hw hn (f + g), Lp.coeFn_add f g,
          Lp.coeFn_add (weightApply hw hn f) (weightApply hw hn g),
          weightApply_ae hw hn f, weightApply_ae hw hn g] with x hfg hsum hadd hf hg
        rw [hfg, hsum, hadd]
        simp [Pi.add_apply, hf, hg, mul_add]
      map_smul' a f := by
        change weightApply hw hn (a • f) = a • weightApply hw hn f
        apply Lp.ext
        filter_upwards [weightApply_ae hw hn (a • f), Lp.coeFn_smul a f,
          Lp.coeFn_smul a (weightApply hw hn f), weightApply_ae hw hn f]
          with x haf hsmul hright hf
        rw [haf, hsmul, hright]
        simp [Pi.smul_apply, smul_eq_mul, hf, mul_left_comm] }
  norm_map' f := by
    change ‖weightApply hw hn f‖ = ‖f‖
    rw [Lp.norm_def, Lp.norm_def]
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_norm_ae
    filter_upwards [weightApply_ae hw hn f, hn] with x hx hnx
    simp [hx, norm_mul, hnx]

/-- A measurable unit weight composed with a measure-preserving map. -/
def weightedCompositionLp [Fact (1 ≤ p)] {w : Ω → ℂ}
    (hw : AEStronglyMeasurable w μ) (hn : ∀ᵐ x ∂μ, ‖w x‖ = 1)
    (g : Ω → Ω) (hg : MeasurePreserving g μ μ) : Lp ℂ p μ →ₗᵢ[ℂ] Lp ℂ p μ :=
  (unimodularWeightLp hw hn).comp (Lp.compMeasurePreservingₗᵢ ℂ g hg)

theorem weightedCompositionLp_ae [Fact (1 ≤ p)] {w : Ω → ℂ}
    (hw : AEStronglyMeasurable w μ) (hn : ∀ᵐ x ∂μ, ‖w x‖ = 1)
    (g : Ω → Ω) (hg : MeasurePreserving g μ μ) (f : Lp ℂ p μ) :
    weightedCompositionLp hw hn g hg f =ᵐ[μ] fun x => w x * f (g x) := by
  change weightApply hw hn (Lp.compMeasurePreserving g hg f) =ᵐ[μ] _
  filter_upwards [weightApply_ae hw hn (Lp.compMeasurePreserving g hg f),
    Lp.coeFn_compMeasurePreserving f hg] with x hx hx'
  rw [hx, hx']
  rfl


/-- The a.e. iterate law explicitly pulls back the inductive equality along
the measure-preserving map. It does not use pointwise quotient equality. -/
theorem weightedCompositionLp_pow_ae [Fact (1 ≤ p)] {w : Ω → ℂ}
    (hw : AEStronglyMeasurable w μ) (hn : ∀ᵐ x ∂μ, ‖w x‖ = 1)
    (g : Ω → Ω) (hg : MeasurePreserving g μ μ) (f : Lp ℂ p μ) (n : ℕ) :
    (((weightedCompositionLp hw hn g hg).toLinearMap ^ n) f) =ᵐ[μ]
      fun x => (∏ i ∈ range n, w (g^[i] x)) * f (g^[n] x) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ']
      change weightedCompositionLp hw hn g hg
        (((weightedCompositionLp hw hn g hg).toLinearMap ^ n) f) =ᵐ[μ] _
      have hi := hg.quasiMeasurePreserving.tendsto_ae ih
      filter_upwards [weightedCompositionLp_ae hw hn g hg
        (((weightedCompositionLp hw hn g hg).toLinearMap ^ n) f), hi] with x hx hix
      rw [hx, hix]
      simp only [← Function.iterate_succ_apply]
      rw [Finset.prod_range_succ' (fun i => w (g^[i] x))]
      simp only [Function.iterate_zero, id_eq, mul_assoc, mul_comm, mul_left_comm]


/-- Closed-orbit identity on Lp. The circle coordinate and measure-preservation
proof are explicit inputs; the theorem does not instantiate a circle model. -/
theorem weightedCircleCompositionLp_period_ae [Fact (1 ≤ p)]
    {q m : ℕ} {ω : ℂ} (hω : ω ^ q = 1) (Ψ : ℂ → ℂ)
    (hΨ : ∀ z, ‖Ψ z‖ = 1) (coord : Ω → ℂ) (g : Ω → Ω)
    (hg : MeasurePreserving g μ μ) (hcoord : ∀ x, coord (g x) = ω * coord x)
    (hperiod : ∀ x, g^[q] x = x)
    (hw : AEStronglyMeasurable (circleCoboundaryWeight ω m Ψ ∘ coord) μ)
    (hn : ∀ᵐ x ∂μ, ‖(circleCoboundaryWeight ω m Ψ ∘ coord) x‖ = 1)
    (f : Lp ℂ p μ) :
    (((weightedCompositionLp hw hn g hg).toLinearMap ^ q) f) =ᵐ[μ]
      fun x => (ω ^ (m * (q * (q - 1) / 2)) * coord x ^ (m * q)) * f x := by
  have hcoordIt (i : ℕ) (x : Ω) : coord (g^[i] x) = ω ^ i * coord x := by
    induction i generalizing x with
    | zero => simp
    | succ i ih => rw [Function.iterate_succ_apply, ih, hcoord, pow_succ, mul_assoc]
  filter_upwards [weightedCompositionLp_pow_ae hw hn g hg f q] with x hx
  rw [hx, hperiod x, ← orbitPhase_eq_triangular q m ω]
  congr 1
  simp only [Function.comp_apply, hcoordIt]
  apply determinant_orbit_product m 0 (ζ := (1 : ℂ)) hω
    (fun _ => 1) Ψ (circleCoboundaryWeight ω m Ψ) (coord x)
  · exact fun i _ => hΨ _
  · simp
  · intro i hi
    simp [circleCoboundaryWeight, mul_assoc]

end Shifts
