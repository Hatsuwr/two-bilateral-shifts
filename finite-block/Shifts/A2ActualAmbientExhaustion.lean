import Shifts.A2AmbientCoordinates
import Shifts.A2PullbackProximity
import Shifts.A2A3CarrierAdapter
import Shifts.A3FrameExhaustion

noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 180000
namespace Shifts.A2ActualAmbientExhaustion
open Shifts Shifts.A2PackedStage Shifts.A2PackedTower Shifts.A2ActualTerminalLeaves
open Shifts.A2AmbientCoordinates Shifts.A2HilbertTowerCarrier Shifts.A2A3CarrierAdapter
open Shifts.A2PullbackProximity

universe u
variable {r : ℕ} (s : Packed.{u} r) (policy : ℕ → Packed.{u} r → StepParameters)
local notation "K" => (fun n => Packed.H (stage s policy n))
local notation "J" => (fun j => stepInclusion s policy j Shifts.A2ActualTerminalLeaves.coeff coeff_ok)

abbrev Carrier := TowerH (V J)

def place (n : ℕ) : K n →ₗᵢ[ℂ] Carrier s policy := ambient J n

theorem place_carried (n d : ℕ) (z : K n) :
    place s policy (n+d) (carried s policy n d z) = place s policy n z := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have he : carried s policy n (d+1) z =
        J (n+d) (carried s policy n d z) := rfl
    rw [he]
    exact (ambient_step J (n+d) _).trans ih

theorem choose_fixed_base {m n : ℕ} (x : Fin m → Carrier s policy) (y : Fin n → Carrier s policy)
    (start : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ j ≥ start, ∃ (a : Fin m → K j) (b : Fin n → K j),
      (∑ i, ‖x i - place s policy j (a i)‖^2) +
        (∑ i, ‖y i - place s policy j (b i)‖^2) < ε := by
  obtain ⟨j,hj,hE⟩ := a3_two_frames_choose_stage (ambientStage (V J))
    (ambientStage_mono _) (ambientStage_dense _) x y start ε hε
  have hr : LinearMap.range (place s policy j).toLinearMap = ambientStage (V J) j := ambient_ranges J j
  have ha i : ∃ a : K j, place s policy j a =
      ((ambientStage (V J) j).orthogonalProjection (x i) : Carrier s policy) := by
    have hmem := ((ambientStage (V J) j).orthogonalProjection (x i)).property
    exact (le_of_eq hr.symm) hmem
  have hb i : ∃ b : K j, place s policy j b =
      ((ambientStage (V J) j).orthogonalProjection (y i) : Carrier s policy) := by
    have hmem := ((ambientStage (V J) j).orthogonalProjection (y i)).property
    exact (le_of_eq hr.symm) hmem
  choose a ha using ha
  choose b hb using hb
  exact ⟨j,hj,a,b,by simpa only [ha,hb,a3FrameEnergy] using hE⟩

/-- Choose the base once, and use its actual carried frames for all terminal
depths. No terminal normalization and no second choice of detector scale. -/
theorem fixed_base_all_terminal_proximity {m n : ℕ} (x : Fin m → Carrier s policy)
    (y : Fin n → Carrier s policy) (start : ℕ) :
    ∃ j ≥ start, ∃ (a : Fin m → K j) (b : Fin n → K j), ∀ d : ℕ,
      (∑ i, ‖(place s policy (j+d)).toContinuousLinearMap.adjoint (x i) -
        carried s policy j d (a i)‖^2) +
      (∑ i, ‖(place s policy (j+d)).toContinuousLinearMap.adjoint (y i) -
        carried s policy j d (b i)‖^2) < 1/4096 := by
  obtain ⟨j,hj,a,b,h⟩ := choose_fixed_base s policy x y start (1/4096) (by norm_num)
  exact ⟨j,hj,a,b,fun d => terminal_proximity_of_ambient s policy j d
    (place s policy j) (place s policy (j+d)) (place_carried s policy j d)
    x y a b h⟩

end Shifts.A2ActualAmbientExhaustion

#print axioms Shifts.A2ActualAmbientExhaustion.place_carried
#print axioms Shifts.A2ActualAmbientExhaustion.choose_fixed_base
#print axioms Shifts.A2ActualAmbientExhaustion.fixed_base_all_terminal_proximity
