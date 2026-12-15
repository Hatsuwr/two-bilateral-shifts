import Shifts.PhaseLimitFrame

noncomputable section
namespace Shifts
open MeasureTheory Matrix Filter
open scoped Matrix Topology ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in theorem phaseMatrix_cocycle_limit (a b : ℕ → PhaseFrameMatrix ι) (A B R : PhaseFrameMatrix ι)
    (s : ℂ) (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B))
    (hEq : ∀ᶠ n in atTop, s • ((a n)ᴴ * b n) = R) : s • (Aᴴ * B) = R := by
  have hstar : Tendsto (fun n => (a n)ᴴ) atTop (𝓝 Aᴴ) :=
    (continuous_id.matrix_conjTranspose : Continuous (fun M : PhaseFrameMatrix ι => Mᴴ)).continuousAt.tendsto.comp ha
  have hlim : Tendsto (fun n => s • ((a n)ᴴ * b n)) atTop (𝓝 (s • (Aᴴ * B))) :=
    (hstar.mul hb).const_smul s
  have hR : Tendsto (fun n => s • ((a n)ᴴ * b n)) atTop (𝓝 R) :=
    tendsto_const_nhds.congr' (hEq.mono fun _ h => h.symm)
  exact tendsto_nhds_unique hlim hR


omit [DecidableEq ι] in theorem phaseAE_cocycle_limit {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (g : X → X) (T : ℕ → X → PhaseFrameMatrix ι)
    (L R : X → PhaseFrameMatrix ι) (s : X → ℂ)
    (hg : MeasurePreserving g μ μ)
    (hA : ∀ᵐ x ∂μ, Tendsto (fun n => T n x) atTop (𝓝 (L x)))
    {k : ℕ} (hE : ∀ n ≥ k, ∀ x, s x • ((T n x)ᴴ * T n (g x)) = R x) :
    ∀ᵐ x ∂μ, s x • ((L x)ᴴ * L (g x)) = R x := by
  have hB : ∀ᵐ x ∂μ, Tendsto (fun n => T n (g x)) atTop (𝓝 (L (g x))) :=
    hg.quasiMeasurePreserving.tendsto_ae hA
  filter_upwards [hA, hB] with x hx hy
  have he : ∀ᶠ n in atTop, s x • ((T n x)ᴴ * T n (g x)) = R x :=
    (eventually_ge_atTop k).mono fun n hn => hE n hn x
  exact phaseMatrix_cocycle_limit (fun n => T n x) (fun n => T n (g x))
    (L x) (L (g x)) (R x) (s x) hx hy he

namespace PhaseFrameFactors
variable {δ : ℕ → ℝ} (F : PhaseFrameFactors ι δ)


def stageRotation (k : ℕ) : UnitAddCircle → UnitAddCircle :=
  haarRotate (phaseStageAngle (phaseFrameRank ι) k)

def stageRatio (k : ℕ) (x : UnitAddCircle) : ℂ :=
  concretePhaseRatio (phaseFrameRank ι) (concretePhaseRoot (phaseFrameRank ι))
    (concretePhaseRoot_pow (Nat.succ_ne_zero _)) k x

def stageTarget (k : ℕ) (x : UnitAddCircle) : PhaseFrameMatrix ι :=
  (F.P (k+1) x)ᴴ * F.P (k+1) (stageRotation (ι := ι) k x)

theorem Θ_finite_cocycle_named {k n : ℕ} (hkn : k+1 ≤ n) (x : UnitAddCircle) :
    stageRatio (ι := ι) k x • ((F.Θ n x)ᴴ * F.Θ n (stageRotation (ι := ι) k x)) =
      F.stageTarget k x :=
  F.Θ_finite_cocycle hkn x

attribute [local irreducible] stageRatio stageRotation stageTarget PhaseFrameFactors.Θ

theorem limit_cocycle_named_ae (t : ℕ → ℝ) (ht : ∀ n, 0 < t n) (hst : Summable t)
    (hδ : ∀ n, δ n ≤ t n^2) (k : ℕ) :
    ∀ᵐ x ∂circleHaar,
      stageRatio (ι := ι) k x • ((F.limit x)ᴴ * F.limit (stageRotation (ι := ι) k x)) =
        F.stageTarget k x := by

  have hg : MeasurePreserving (stageRotation (ι := ι) k) circleHaar circleHaar := by
    unfold stageRotation
    exact haarRotate_preserves (phaseStageAngle (phaseFrameRank ι) k)
  exact phaseAE_cocycle_limit circleHaar (stageRotation (ι := ι) k) F.Θ F.limit
    (F.stageTarget k) (stageRatio (ι := ι) k) hg (F.Θ_tendsto_ae t ht hst hδ)
    (k := k+1) (fun n hn x => F.Θ_finite_cocycle_named hn x)
  
end PhaseFrameFactors
end Shifts
