import Shifts.PhaseB4CocycleEntries
import Shifts.PhaseZpowCovariance

noncomputable section
namespace Shifts
open MeasureTheory Matrix Filter
open scoped Matrix InnerProductSpace

variable {I : Type*} [Fintype I] [DecidableEq I]

def phaseHilbertAmpHom (I : Type*) [Fintype I] :
    (PhaseL2 ≃ₗᵢ[ℂ] PhaseL2) →* (PhaseHilbertFamily I ≃ₗᵢ[ℂ] PhaseHilbertFamily I) where
  toFun := phaseHilbertAmp
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro f
    apply (WithLp.linearEquiv 2 ℂ (PhaseL2Family I)).injective
    funext i
    rfl
  map_mul' A B := by
    apply LinearIsometryEquiv.ext
    intro f
    apply (WithLp.linearEquiv 2 ℂ (PhaseL2Family I)).injective
    funext i
    rfl

theorem phaseHilbertShift_zpow_apply (k : ℤ) (f : PhaseHilbertFamily I) (i : I) :
    (phaseHilbertShift ^ k) f i = (circleFourierUnitary (p := 2)^k) (f i) := by
  change ((phaseHilbertAmpHom I (circleFourierUnitary (p := 2)))^k) f i = _
  rw [← map_zpow]
  rfl

theorem phaseHilbertShift_modes (i : I) (k : ℤ) :
    (phaseHilbertShift ^ k) (phaseModeInColumn i 0) = phaseModeInColumn i k := by
  apply (WithLp.linearEquiv 2 ℂ (PhaseL2Family I)).injective
  funext j
  change (phaseHilbertShift ^ k) (phaseModeInColumn i 0) j = phaseModeInColumn i k j
  rw [phaseHilbertShift_zpow_apply]
  change (circleFourierUnitary (p := 2)^k)
      (Pi.single (f := fun _ : I => PhaseL2) i (circleFourierBasis 0) j) =
    Pi.single (f := fun _ : I => PhaseL2) i (circleFourierBasis k) j
  by_cases h : j = i
  · subst j
    rw [Pi.single_eq_same, Pi.single_eq_same]
    simp only [coe_fourierBasis, circleFourierUnitary_zpow]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]

theorem phaseMatrixUnitary_commutes_zpow
    (A B : UnitAddCircle → Matrix I I ℂ)
    (ha : ∀ i j, AEStronglyMeasurable (fun x => A x i j) circleHaar)
    (hb : ∀ i j, AEStronglyMeasurable (fun x => B x i j) circleHaar)
    (hAu : ∀ x, (A x)ᴴ * A x = 1) (hBu : ∀ x, (B x)ᴴ * B x = 1)
    (hAB : ∀ x, A x * B x = 1) (hBA : ∀ x, B x * A x = 1)
    (k : ℤ) (f : PhaseHilbertFamily I) :
    let U := phaseMatrixUnitary A B ha hb hAu hBu hAB hBA
    U ((phaseHilbertShift^k) f) = (phaseHilbertShift^k) (U f) := by
  let U := phaseMatrixUnitary A B ha hb hAu hBu hAB hBA
  have h (g : PhaseHilbertFamily I) : U (phaseHilbertShift g) = (1 : ℂ) • phaseHilbertShift (U g) := by
    rw [one_smul]
    exact (phaseHilbertShift_commutes A U (phaseMatrixUnitary_ae A B ha hb hAu hBu hAB hBA) g).symm
  simpa only [one_zpow, one_smul] using phase_zpow_covariance phaseHilbertShift U one_ne_zero h k f

theorem phaseB4_frame_mode_of_column
    (A B : UnitAddCircle → Matrix I I ℂ)
    (ha : ∀ i j, AEStronglyMeasurable (fun x => A x i j) circleHaar)
    (hb : ∀ i j, AEStronglyMeasurable (fun x => B x i j) circleHaar)
    (hAu : ∀ x, (A x)ᴴ * A x = 1) (hBu : ∀ x, (B x)ᴴ * B x = 1)
    (hAB : ∀ x, A x * B x = 1) (hBA : ∀ x, B x * A x = 1)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (Y : E ≃ₗᵢ[ℂ] E) (K : PhaseHilbertFamily I →ₗᵢ[ℂ] E)
    (hK : ∀ k : ℤ, ∀ g, K ((phaseHilbertShift ^ k) g) = (Y ^ k) (K g))
    (i : I) (k : ℤ) :
    let U := phaseMatrixUnitary A B ha hb hAu hBu hAB hBA
    K (U (phaseModeInColumn i k)) = (Y^k) (K (U (phaseModeInColumn i 0))) := by
  dsimp only
  rw [← phaseHilbertShift_modes i k, phaseMatrixUnitary_commutes_zpow, hK]

theorem phaseB4_frame_column_ae
    (A B : UnitAddCircle → Matrix I I ℂ)
    (ha : ∀ i j, AEStronglyMeasurable (fun x => A x i j) circleHaar)
    (hb : ∀ i j, AEStronglyMeasurable (fun x => B x i j) circleHaar)
    (hAu : ∀ x, (A x)ᴴ * A x = 1) (hBu : ∀ x, (B x)ᴴ * B x = 1)
    (hAB : ∀ x, A x * B x = 1) (hBA : ∀ x, B x * A x = 1)
    (j l : I) :
    phaseMatrixUnitary A B ha hb hAu hBu hAB hBA (phaseModeInColumn j 0) l =ᵐ[circleHaar]
      fun x => A x l j := by
  have h0 : (circleFourierBasis 0 : PhaseL2) =ᵐ[circleHaar] fun _ => 1 := by
    have hh : (circleFourierBasis 0 : PhaseL2) =ᵐ[circleHaar] fourier 0 := by
      simpa only [coe_fourierBasis] using (coeFn_fourierLp (T := (1 : ℝ)) 2 0)
    exact hh.mono fun x hx => by rw [hx]; exact fourier_zero
  have hf (i : I) : phaseModeInColumn j 0 i =ᵐ[circleHaar] fun _ => Pi.single (f := fun _ : I => ℂ) j 1 i := by
    change Pi.single (f := fun _ : I => PhaseL2) j (circleFourierBasis 0) i =ᵐ[circleHaar] _
    by_cases h : i = j
    · subst i
      simpa only [Pi.single_eq_same] using h0
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h]
      exact Lp.coeFn_zero ℂ 2 circleHaar
  filter_upwards [phaseMatrixUnitary_ae A B ha hb hAu hBu hAB hBA (phaseModeInColumn j 0) l,
    eventually_all.2 hf] with x hx h
  rw [hx, show (fun i => phaseModeInColumn j 0 i x) = Pi.single j (1 : ℂ) from funext h]
  exact congrFun (Matrix.mulVec_single_one (A x) j) l

end Shifts
