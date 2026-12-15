import Shifts.PhaseLimitCocycle

noncomputable section

namespace Shifts
open MeasureTheory Matrix Filter
open scoped Matrix Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def phaseFrameBudget (n : ℕ) : ℝ := ((1/2 : ℝ)^n)^2

def concreteFrameFactors : PhaseFrameFactors ι phaseFrameBudget :=
  Classical.choice (PhaseFrameFactors.nonempty (fun _ => by unfold phaseFrameBudget; positivity))

theorem concreteFrame_tendsto :
    ∀ᵐ x ∂circleHaar, Tendsto (fun n => (concreteFrameFactors (ι := ι)).Θ n x) atTop
      (𝓝 ((concreteFrameFactors (ι := ι)).limit x)) :=
  (concreteFrameFactors (ι := ι)).Θ_tendsto_ae (fun n => (1/2 : ℝ)^n)
    (fun _ => by positivity) (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    (fun _ => le_rfl)


theorem concreteFrame_cocycle (k : ℕ) :
    ∀ᵐ x ∂circleHaar,
      PhaseFrameFactors.stageRatio (ι := ι) k x •
        (((concreteFrameFactors (ι := ι)).limit x)ᴴ *
          (concreteFrameFactors (ι := ι)).limit (PhaseFrameFactors.stageRotation (ι := ι) k x)) =
      (concreteFrameFactors (ι := ι)).stageTarget k x :=
  (concreteFrameFactors (ι := ι)).limit_cocycle_named_ae (fun n => (1/2 : ℝ)^n)
    (fun _ => by positivity) (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    (fun _ => le_rfl) k

end Shifts
