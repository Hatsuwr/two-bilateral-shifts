import Shifts.PhaseActualAdvance
import Shifts.PhaseActualRawOrder
import Shifts.B3Levels

noncomputable section
namespace Shifts
open scoped Matrix InnerProductSpace

abbrev phaseCircleS : PhaseL2 ≃ₗᵢ[ℂ] PhaseL2 := circleFourierUnitary (p := 2)

def phaseB3Index (n : ℕ) : PhaseHilbertFamily (Fin (n+1)) ≃ₗᵢ[ℂ] PhaseActualHilbert (Fin n) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ PhaseL2 (finSuccEquiv n)

theorem phaseB3Index_amp (n : ℕ) (U : PhaseL2 ≃ₗᵢ[ℂ] PhaseL2)
    (f : PhaseHilbertFamily (Fin (n+1))) :
    phaseB3Index n (ampShift U (n+1) f) = phaseHilbertAmp U (phaseB3Index n f) := by
  apply (WithLp.linearEquiv 2 ℂ (PhaseL2Family (Option (Fin n)))).injective
  funext i
  rfl

def phaseB3Level (n : ℕ) (l : ℤ) : Submodule ℂ (PhaseHilbertFamily (Fin (n+1))) :=
  (phaseActualLevel (ι := Fin n) l).comap (phaseB3Index n).toLinearEquiv.toLinearMap

attribute [local irreducible] phaseActualFrameHilbert phaseActualRaw

/-- B3's exact level package for the raw rotations, on its Fin-indexed Hilbert sum.
The passed rotation family has the indicated single leading shift. -/
def phaseB3Model (n : ℕ) (R : Rotations phaseCircleS)
    (hR : ∀ j, R.U j = phaseCircleS * phaseActualRaw (ι := Fin n) j) :
    B3.Model phaseCircleS R (n+1) where
  raw := phaseActualRaw (ι := Fin n)
  target := hR
  q := phasePeriod (phaseFrameRank (Fin n))
  large j := by
    have h := phaseScale_pos (phaseFrameRank (Fin n)) j
    have hr : 0 < phaseFrameRank (Fin n) := Nat.succ_pos _
    unfold phasePeriod
    nlinarith
  coprime := phasePeriod_pairwise _
  rotation j := by
    refine ⟨phaseStageScalar (phaseFrameRank (Fin n)) j, phaseStageScalar_order _ _, ?_⟩
    apply ContinuousLinearMap.ext
    intro f
    exact phaseActualRaw_covariance (ι := Fin n) j f
  period j := by
    obtain ⟨d, c, hp, _, h⟩ := phaseActualRaw_positive_period (ι := Fin n) j
    exact ⟨d, c, hp, h⟩
  D := phaseB3Level n
  closed l :=
    (phaseTransportLevel_closed (phaseActualFrameHilbert (ι := Fin n)) l).preimage
      (phaseB3Index n).continuous
  nested l := fun _ hf => phaseTransportLevel_nested (phaseActualFrameHilbert (ι := Fin n)) l hf
  separated f hf := by
    apply (phaseB3Index n).injective
    rw [map_zero]
    exact phaseTransportLevel_separated (phaseActualFrameHilbert (ι := Fin n)) _ hf
  dense := (phaseTransportLevel_dense (phaseActualFrameHilbert (ι := Fin n))).preimage
    (phaseB3Index n).toHomeomorph.isOpenMap
  witness := by
    let J := phaseB3Index n
    obtain ⟨v, hv, ho, hn⟩ := phaseTransportLevel_witness (phaseActualFrameHilbert (ι := Fin n)) none 0
    refine ⟨J.symm v, ?_, (Submodule.mem_orthogonal' _ _).2 ?_, ?_⟩
    · change J (J.symm v) ∈ phaseActualLevel 0
      rwa [J.apply_symm_apply]
    · intro g hg
      rw [← J.inner_map_map, J.apply_symm_apply]
      exact (Submodule.mem_orthogonal' _ _).1 ho (J g) hg
    · intro hz
      exact hn (J.symm.injective (hz.trans J.symm.map_zero.symm))
  shift l f hf := by
    change phaseB3Index n (ampShift phaseCircleS _ f) ∈ phaseActualLevel (l+1)
    rw [phaseB3Index_amp]
    exact phaseActualLevel_shift l (phaseB3Index n f) hf
  raise j l f hf := by
    change phaseB3Index n (ampShift (phaseActualRaw (ι := Fin n) j) _ f) ∈ phaseActualLevel (l+1)
    rw [phaseB3Index_amp]
    exact phaseActualLevel_raise j l (phaseB3Index n f) hf

end Shifts
