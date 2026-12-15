import Shifts.A2AmbientCoordinates
import Shifts.A2A3CarrierAdapter
import Shifts.A2TransportStep

noncomputable section
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 120000
namespace Shifts.A2CoordinatedStageLifts
open Shifts Shifts.A2AmbientCoordinates Shifts.A2HilbertTowerCarrier
open Shifts.A2A3CarrierAdapter Shifts.A2TransportStep

variable {K : ℕ → Type*} [∀ n, NormedAddCommGroup (K n)] [∀ n, InnerProductSpace ℂ (K n)]
  [∀ n, FiniteDimensional ℂ (K n)] [∀ n, CompleteSpace (K n)]
variable (J : ∀ n, K n →ₗᵢ[ℂ] K (n+1))

local notation "P" => (ambientStage (V J))
local notation "H" => (TowerH (V J))

/-- Express the coherent stage coordinates as onto isometries to the
canonical subspaces of the already constructed ambient carrier. -/
def into (n : ℕ) : K n ≃ₗᵢ[ℂ] P n :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (ambient J n).toLinearMap.codRestrict _ (fun x =>
        (le_of_eq (ambient_ranges J n)) ⟨x,rfl⟩)
      norm_map' := (ambient J n).norm_map }
    (by
      intro z
      obtain ⟨x,hx⟩ := (le_of_eq (ambient_ranges J n).symm) z.property
      exact ⟨x,Subtype.ext hx⟩)

def inc (n : ℕ) : P n →ₗᵢ[ℂ] P (n+1) where
  toLinearMap := (P n).inclusion (ambientStage_mono (V J) (Nat.le_succ n))
  norm_map' _ := rfl

theorem into_step (n : ℕ) (x : K n) : inc J n (into J n x) = into J (n+1) (J n x) :=
  Subtype.ext (ambient_step J n x).symm

variable (S : ∀ n, NonUnitalSubalgebra ℂ (K n →L[ℂ] K n))
variable (f : ∀ n, S n → S (n+1))

def localAlg (n : ℕ) : NonUnitalSubalgebra ℂ (P n →L[ℂ] P n) := Image (S n) (into J n)

def extend (n : ℕ) : localAlg J S n → localAlg J S (n+1) :=
  step (S n) (S (n+1)) (into J n) (into J (n+1)) (f n)

theorem extend_norm (hf : ∀ n (a : S n),
    ‖(f n a : K (n+1) →L[ℂ] K (n+1))‖ ≤ ‖(a : K n →L[ℂ] K n)‖)
    (n : ℕ) (a : localAlg J S n) :
    ‖(extend J S f n a : P (n+1) →L[ℂ] P (n+1))‖ ≤ ‖(a : P n →L[ℂ] P n)‖ :=
  step_norm _ _ _ _ _ (hf n) a

theorem extend_restrict (hf : ∀ n (a : S n) x,
    (f n a : K (n+1) →L[ℂ] K (n+1)) (J n x) = J n ((a : K n →L[ℂ] K n) x))
    (n : ℕ) (a : localAlg J S n) (z : P n) :
    ((extend J S f n a : P (n+1) →L[ℂ] P (n+1)) (inc J n z) : H) =
      ((a : P n →L[ℂ] P n) z : H) :=
  congrArg Subtype.val (step_apply _ _ _ _ _ _ _ (into_step J n) (hf n) a z)

theorem ambient_lift
    (hfNorm : ∀ n (a : S n),
      ‖(f n a : K (n+1) →L[ℂ] K (n+1))‖ ≤ ‖(a : K n →L[ℂ] K n)‖)
    (hf : ∀ n (a : S n) x, (f n a : K (n+1) →L[ℂ] K (n+1)) (J n x) = J n ((a : K n →L[ℂ] K n) x))
    (n : ℕ) (a : P n →L[ℂ] P n) (ha : a ∈ localAlg J S n) (hn : ‖a‖ ≤ 1) :
    ∃ T ∈ a2NonUnitalEventuallyRestricted P (localAlg J S), ‖T‖ ≤ 1 ∧ ∀ z : P n, T z = (a z : H) :=
  a2_nonUnitalEventuallyRestricted_lift_of_successors P (localAlg J S)
    (ambientStage_mono _) (dense_stageUnion _) (extend J S f)
    (extend_restrict J S f hf) (extend_norm J S f hfNorm) n a ha hn

end Shifts.A2CoordinatedStageLifts

#print axioms Shifts.A2CoordinatedStageLifts.extend_norm
#print axioms Shifts.A2CoordinatedStageLifts.extend_restrict
#print axioms Shifts.A2CoordinatedStageLifts.ambient_lift
