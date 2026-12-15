import Shifts.PhaseHilbertHardy

noncomputable section
namespace Shifts
open MeasureTheory Matrix Filter
open scoped Matrix

variable {I : Type*} [Fintype I]

def phaseHilbertShift : PhaseHilbertFamily I ≃ₗᵢ[ℂ] PhaseHilbertFamily I :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun _ => circleFourierUnitary (p := 2))

theorem phaseHilbertShift_apply (f : PhaseHilbertFamily I) (i : I) :
    phaseHilbertShift f i = circleFourierUnitary (p := 2) (f i) := rfl

theorem phaseHilbertShift_advances (l : ℤ) (f : PhaseHilbertFamily I)
    (hf : f ∈ phaseHilbertHardy l) : phaseHilbertShift f ∈ phaseHilbertHardy (l+1) :=
  (mem_phaseHilbertHardy _ _).2 fun i =>
    haarHardyLevel_shift l (f i) ((mem_phaseHilbertHardy _ _).1 hf i)

theorem phaseHilbertShift_commutes
    (A : UnitAddCircle → Matrix I I ℂ)
    (F : PhaseHilbertFamily I → PhaseHilbertFamily I)
    (hF : ∀ f i, F f i =ᵐ[circleHaar] fun x => (A x).mulVec (fun j => f j x) i)
    (f : PhaseHilbertFamily I) :
    phaseHilbertShift (F f) = F (phaseHilbertShift f) := by
  apply (WithLp.linearEquiv 2 ℂ (PhaseL2Family I)).injective
  funext i
  change phaseHilbertShift (F f) i = F (phaseHilbertShift f) i
  apply Lp.ext
  have hS (j : I) : phaseHilbertShift f j =ᵐ[circleHaar] fun x => circleCoord x * f j x :=
    circleFourierUnitary_ae (f j)
  filter_upwards [circleFourierUnitary_ae (F f i), hF f i,
    hF (phaseHilbertShift f) i, eventually_all.2 hS] with x hsf hf hfs hs
  change circleFourierUnitary (p := 2) (F f i) x = F (phaseHilbertShift f) i x
  rw [hsf, hf, hfs]
  rw [show (fun j => phaseHilbertShift f j x) = circleCoord x • (fun j => f j x)
    from funext hs, Matrix.mulVec_smul]
  rfl

end Shifts
