import Shifts.Models
import Shifts.Phase

/-! Wandering dimensions of diagonal amplifications and the determinant test.
The hypotheses on the determinant functions below are explicit. No existence
of the analytic data for a given pair of operators is presumed. -/

noncomputable section
namespace Shifts
open MeasureTheory Filter Set
open scoped ENNReal Topology ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {n : ℕ} {S T : E ≃ₗᵢ[ℂ] E} {e : E}

abbrev hilbertCopy (M : Submodule ℂ (Fin n → E)) :=
  M.comap (PiLp.continuousLinearEquiv (p := 2) (𝕜 := ℂ)
    (β := fun _ : Fin n => E)).toLinearEquiv.toLinearMap

def wanderingRank (S : E ≃ₗᵢ[ℂ] E) (M : Submodule ℂ (Fin n → E)) : ℕ :=
  Module.finrank ℂ (Wold.wander (ampShift S n) (hilbertCopy M))

variable [CompleteSpace E]

/-- Every forward-invariant subspace failing inverse invariance has a
strictly positive wandering dimension bounded by the amplification size. -/
theorem wanderingRank_bounds (he : FourierGenerator S e) (hu : ‖e‖ = 1)
    (M : Submodule ℂ (Fin n → E)) (hc : IsClosed (M : Set (Fin n → E)))
    (hs : Preserves M (op S)) (hn : ¬ Preserves M (op S.symm)) :
    0 < wanderingRank S M ∧ wanderingRank S M ≤ n := by
  let F := PiLp.continuousLinearEquiv (p := 2) (𝕜 := ℂ) (β := fun _ : Fin n => E)
  let K := Wold.wander (ampShift S n) (hilbertCopy M)
  letI : CompleteSpace (PiLp 2 (fun _ : Fin n => E)) :=
    inferInstanceAs (CompleteSpace (Fin n → E))
  have hmc : IsClosed (hilbertCopy M : Set (PiLp 2 (fun _ : Fin n => E))) :=
    hc.preimage F.continuous
  have hmi : ∀ v ∈ hilbertCopy M, ampShift S n v ∈ hilbertCopy M :=
    fun v hv => hs (F v) hv
  have hmn : ¬ ∀ v ∈ hilbertCopy M, (ampShift S n).symm v ∈ hilbertCopy M :=
    fun h => hn (fun v hv => h (F.symm v) hv)
  obtain ⟨w, hw, hnorm, _⟩ := Wold.exists_wandering (ampShift S n) (hilbertCopy M) hmc hmi hmn
  obtain ⟨hfin, hle⟩ := wander_finrank_le he hu (hilbertCopy M) hmi
  letI : FiniteDimensional ℂ K := hfin
  have hne : (⟨w, hw⟩ : K) ≠ 0 := by
    intro h
    have hz : w = 0 := congrArg Subtype.val h
    simp [hz] at hnorm
  letI : Nontrivial K := ⟨⟨_, _, hne⟩⟩
  exact ⟨Module.finrank_pos (R := ℂ) (M := K), hle⟩

theorem noDefect_of_divisibility (he : FourierGenerator S e) (hu : ‖e‖ = 1)
    (hdiv : ∀ M : Submodule ℂ (Fin n → E), IsClosed (M : Set (Fin n → E)) →
      Preserves M (op S) → Preserves M (op T) → (n+1) ∣ wanderingRank S M) :
    ¬ HasDefect S T n := by
  rintro ⟨M, hc, hs, ht, hn⟩
  obtain ⟨hp, hl⟩ := wanderingRank_bounds he hu M hc hs hn
  exact Nat.not_succ_le_self n ((Nat.le_of_dvd hp (hdiv M hc hs ht)).trans hl)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The common two-mass phase source, independent of the candidate subspace. -/
structure PhaseSource (μ : Measure Ω) (r : ℕ) where
  C : ℕ → Ω → ℂ
  ξ : ℂ
  δ : ℝ≥0∞
  horder : orderOf ξ = r
  hδ : 0 < δ
  hc : ∀ k, AEStronglyMeasurable (C k) μ
  hn : ∀ k, ∀ᵐ x ∂μ, ‖C k x‖ = 1
  hm : ∀ᶠ k in atTop, Phase.Mass μ δ (C k) 1 ∧ Phase.Mass μ δ (C k) ξ

/-- Analytic data at dimension s. The unimodular multiplier m can include
a scalar phase. D represents a determinant in a wandering frame. -/
def DeterminantTest {r : ℕ} (P : PhaseSource μ r) (s : ℕ) : Prop :=
  ∃ (m D : ℕ → Ω → ℂ) (u : Ω → ℂ) (v : ℕ → Ω → ℂ) (ε : ℕ → ℝ≥0∞),
    AEStronglyMeasurable u μ ∧ (∀ k, AEStronglyMeasurable (v k) μ) ∧
    (∀ᵐ x ∂μ, ‖u x‖ = 1) ∧ (∀ k, ∀ᵐ x ∂μ, ‖m k x‖ = 1) ∧
    (∀ k, ∀ᵐ x ∂μ, D k x = m k x * P.C k x ^ s * conj (u x) * v k x) ∧
    Tendsto ε atTop (𝓝 0) ∧
    (∀ᶠ k in atTop, ∃ z : ℂ, eLpNorm (fun x => D k x - m k x * z) 2 μ ≤ ε k) ∧
    Tendsto (fun k => eLpNorm (fun x => v k x - u x) 2 μ) atTop (𝓝 0)

theorem DeterminantTest.dvd {r s : ℕ} {P : PhaseSource μ r}
    (h : DeterminantTest P s) : r ∣ s := by
  obtain ⟨m, D, u, v, ε, hu, hv, hnu, hnm, hid, hε, hdet, hrot⟩ := h
  exact Phase.dvd_of_determinant P.horder P.hδ P.C m D u v P.hc hu hv P.hn hnu hnm
    P.hm hid ε hε hdet hrot

/-- Sufficiency theorem. The determinant approximation, recovery and the
first invariant defect must still be constructed for the same S and T. -/
theorem exact_of_analytic_tests (he : FourierGenerator S e) (hu : ‖e‖ = 1)
    (R : Rotations S) (hr : RecoveryAt S T R n) (P : PhaseSource μ (n+1))
    (htest : ∀ M : Submodule ℂ (Fin n → E), IsClosed (M : Set (Fin n → E)) →
      Preserves M (op S) → Preserves M (op T) → DeterminantTest P (wanderingRank S M))
    (hd : HasDefect S T (n+1)) :
    ExactOrder S T n :=
  threshold S T he R hr (noDefect_of_divisibility he hu
    (fun M hc hs ht => (htest M hc hs ht).dvd)) hd

end Shifts
