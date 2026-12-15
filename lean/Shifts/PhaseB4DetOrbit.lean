import Shifts.PhaseB4EntriesAtZero
import Shifts.Telescope

noncomputable section
namespace Shifts
open Matrix Finset
open scoped Matrix ComplexConjugate

variable {s : ℕ}

theorem phaseDet_norm_of_unitary (A : Matrix (Fin s) (Fin s) ℂ) (hA : Aᴴ * A = 1) :
    ‖A.det‖ = 1 := by
  have h := congrArg Matrix.det hA
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at h
  have hn := congrArg norm h
  rw [norm_mul, norm_star, norm_one] at hn
  nlinarith [norm_nonneg A.det]

theorem phaseB4_recovered_det_orbit
    (n k : ℕ) (A : UnitAddCircle → Matrix (Fin s) (Fin s) ℂ)
    (hA : ∀ x, (A x)ᴴ * A x = 1) :
    let q := phasePeriod (n+1) k
    let a := phaseActualAngle (Fin n) k
    let d := phaseFrameExponent n s k
    let G := fun x => (phaseFrameCocycle A a (phaseRecoveredWeight n k) x).det
    ∃ β : ℂ, ‖β‖ = 1 ∧ ∀ x,
      (∏ l ∈ Finset.range q, G (haarRotate (l • a) x)) = β * circleCoord x ^ (d*q) := by
  dsimp only
  let r := phaseFrameRank (Fin n)
  let q := phasePeriod r k
  let a := phaseActualAngle (Fin n) k
  let ω := circleCoord a
  let d := phaseFrameExponent n s k
  let G := fun x => (phaseFrameCocycle A a (phaseRecoveredWeight n k) x).det
  have hq : 0 < q := phasePeriod_pos _ _
  have hω : ω^q = 1 := circleCoord_rational_pow hq.ne'
  let Ψ := phaseProductExtension r (concretePhaseRoot r) (concretePhaseRoot_pow (Nat.succ_ne_zero _)) k
  have hΨ (z : ℂ) : ‖Ψ z‖ = 1 := phaseProductExtension_norm _ _ _ _ _
  let C := fun z : ℂ => conj (Ψ z) * Ψ (ω * z)
  have hC (x : UnitAddCircle) : C (circleCoord x) = PhaseFrameFactors.stageRatio (ι := Fin n) k x := by
    have h := rationalWeight_concretePhase r (concretePhaseRoot r)
      (concretePhaseRoot_pow (Nat.succ_ne_zero _)) k 0 x
    simpa only [rationalWeight, circleCoboundaryWeight, pow_zero, one_mul] using h
  let u := Function.extend circleCoord (fun x => (A x).det) (fun _ : ℂ => 1)
  let g := Function.extend circleCoord G (fun _ : ℂ => 1)
  have hu (x : UnitAddCircle) : u (circleCoord x) = (A x).det :=
    circleCoord_injective.extend_apply _ _ x
  have hg (x : UnitAddCircle) : g (circleCoord x) = G x :=
    circleCoord_injective.extend_apply _ _ x
  refine ⟨orbitPhase q d 1 ω, norm_orbitPhase hq d (by simp) hω, ?_⟩
  intro x
  have hcoord (l : ℕ) : circleCoord (haarRotate (l • a) x) = ω^l * circleCoord x := by
    rw [circleCoord_add, PhaseBoundedL2.circleCoord_nsmul]
  have hnext (l : ℕ) :
      circleCoord (haarRotate a (haarRotate (l • a) x)) = ω * (ω^l * circleCoord x) := by
    rw [circleCoord_add, hcoord]
  have hG (l : ℕ) (hl : l < q) :
      let z := ω^l * circleCoord x
      g z = (1 : ℂ) * z^d * C z^s * conj (u z) * u (ω*z) := by
    dsimp only
    rw [← hnext, ← hcoord, hg, hC, hu, hu, one_mul]
    unfold G
    rw [phaseFrameCocycle_det, Fintype.card_fin, phaseRecoveredWeight, mul_pow, ← pow_mul]
    rfl
  have hh := determinant_orbit_product d s hω C u g (circleCoord x)
    (fun l _ => by rw [← hcoord, hu]; exact phaseDet_norm_of_unitary _ (hA _))
    (coboundary_product hω Ψ (circleCoord x) (fun l _ => hΨ _)) hG
  have hqeq : q = phasePeriod (n+1) k := by simp [q, r, phaseFrameRank]
  rw [← hqeq]
  change (∏ l ∈ Finset.range q, G (haarRotate (l • a) x)) =
    orbitPhase q d 1 ω * circleCoord x ^ (d*q)
  calc
    (∏ l ∈ Finset.range q, G (haarRotate (l • a) x)) =
      ∏ l ∈ Finset.range q, g (ω^l * circleCoord x) := by
        apply Finset.prod_congr rfl
        intro l _
        rw [← hcoord, hg]
    _ = _ := hh

end Shifts
