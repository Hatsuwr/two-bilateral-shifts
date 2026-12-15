import Shifts.Analytic
import Shifts.StrongLimit

/-!
# From the Hardy filtration to the first obstruction and the shift model

The finite products W already include the initial shift S. The data refer
only to these products. Strong convergence then transports the common
filtration to the limiting generator T. The shift conclusion here is for
the amplified T.
-/

noncomputable section

namespace Shifts
open Filter
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {r : ℕ} {S T : E ≃ₗᵢ[ℂ] E} {W : ℕ → E ≃ₗᵢ[ℂ] E}

/-- A decreasing family of Hardy levels with a nonzero vector in the first
orthogonal difference, advanced by S and each prefix. The product step
uses the numerator of the disk automorphism on a preimage in the base
level. No assertion about a limiting generator is part of these data. -/
structure ShiftFiltration (S : E ≃ₗᵢ[ℂ] E) (W : ℕ → E ≃ₗᵢ[ℂ] E) (r : ℕ) where
  D : ℤ → Submodule ℂ (PiLp 2 (fun _ : Fin r => E))
  closed : ∀ i, IsClosed (D i : Set (PiLp 2 (fun _ : Fin r => E)))
  nested : ∀ i, D (i+1) ≤ D i
  separated : ∀ x : PiLp 2 (fun _ : Fin r => E), (∀ n : ℕ, x ∈ D n) → x = 0
  dense : Dense {x : PiLp 2 (fun _ : Fin r => E) | ∃ n : ℕ, x ∈ D (-(n : ℤ))}
  witness : ∃ w ∈ D 0, w ∈ (D 1)ᗮ ∧ w ≠ 0
  shift : ∀ i, ∀ x ∈ D i, ampShift S r x ∈ D (i+1)
  prefixStep : ∀ n i, ∀ x ∈ D i, ampShift (W n) r x ∈ D (i+1)
  U : ℕ → E ≃ₗᵢ[ℂ] E
  t : ℕ → ℂ
  factorStep : ∀ n, ∀ x ∈ D 0, ampShift (U n) r x ∈ D 1
  disk : ∀ n, ‖t n‖ < 1
  product : ∀ n, ∀ v ∈ D 0, ∃ u ∈ D 0,
    ampShift (W (n+1)) r v = ampShift (W n) r (t n • u - ampShift (U n) r u)

/-- Pass from componentwise strong convergence to the topology of the
finite Hilbert direct sum. -/
theorem StrongLimit.StrongStar.tendsto_amp (h : StrongLimit.StrongStar W T)
    (v : PiLp 2 (fun _ : Fin r => E)) :
    Tendsto (fun n => ampShift (W n) r v) atTop (𝓝 (ampShift T r v)) := by
  let J := PiLp.continuousLinearEquiv (p := 2) (𝕜 := ℂ) (β := fun _ : Fin r => E)
  have hp : Tendsto (fun n i => W n (v i)) atTop (𝓝 (fun i => T (v i))) :=
    tendsto_pi_nhds.mpr fun i => h.1 (v i)
  exact (J.symm.continuous.tendsto _).comp hp

namespace ShiftFiltration

/-- Closedness at each destination level makes the level advance stable
under strong limits. -/
theorem limitStep (F : ShiftFiltration S W r) (h : StrongLimit.StrongStar W T)
    (i : ℤ) (x) (hx : x ∈ F.D i) : ampShift T r x ∈ F.D (i+1) :=
  (F.closed _).mem_of_tendsto (h.tendsto_amp x)
    (Eventually.of_forall fun n => F.prefixStep n i x hx)

/-- D₀ is a joint invariant subspace that is not invariant under the inverse
of S. The coordinate identification here only changes the norm on a finite
product. -/
theorem defect (F : ShiftFiltration S W r) (h : StrongLimit.StrongStar W T) :
    HasDefect S T r := by
  let J := PiLp.continuousLinearEquiv (p := 2) (𝕜 := ℂ) (β := fun _ : Fin r => E)
  let M := (F.D 0).comap J.symm.toLinearEquiv.toLinearMap
  refine ⟨M, (F.closed 0).preimage J.symm.continuous, ?_, ?_, ?_⟩
  · intro x hx
    exact F.nested 0 (F.shift 0 (J.symm x) hx)
  · intro x hx
    exact F.nested 0 (F.limitStep h 0 (J.symm x) hx)
  · intro hinv
    obtain ⟨w, hw, horth, hne⟩ := F.witness
    have hback : (ampShift S r).symm w ∈ F.D 0 := hinv (J w) hw
    have hnext : w ∈ F.D 1 := by
      have hw' := F.shift 0 _ hback
      rwa [LinearIsometryEquiv.apply_symm_apply] at hw'
    exact hne (inner_self_eq_zero.mp (horth _ hnext))

/-- Apply the bilateral criterion and the strict nesting argument with the
same base space and the same limiting operator. -/
theorem infinite_amplification [CompleteSpace E] (F : ShiftFiltration S W r)
    (h : StrongLimit.StrongStar W T) : InfiniteShift (ampShift T r) := by
  letI : CompleteSpace (PiLp 2 (fun _ : Fin r => E)) :=
    inferInstanceAs (CompleteSpace (Fin r → E))
  refine ⟨Wold.wander (ampShift T r) (F.D 0),
    Wold.from_filtration (ampShift T r) F.D (F.closed 0) F.nested (F.limitStep h)
      F.separated F.dense, ?_⟩
  refine Wold.infinite_wander_of_product (ampShift T r) (F.D 0) (F.closed 0)
    (fun n => ampShift (W n) r) (fun n => ampShift (F.U n) r) F.t
    (fun x hx => F.nested 0 (F.prefixStep 0 0 x hx))
    (fun n x hx => F.nested 0 (F.factorStep n x hx)) F.disk ?_ F.product
    (fun x _ => h.tendsto_amp x)
  intro n
  obtain ⟨w, hw, horth, hne⟩ := F.witness
  exact ⟨w, (Wold.mem_wander _ _).mpr ⟨hw, fun x hx => horth _ (F.factorStep n x hx)⟩, hne⟩

/-- The single filtration provides both conclusions for the very same T. -/
theorem conclusions [CompleteSpace E] (F : ShiftFiltration S W r)
    (h : StrongLimit.StrongStar W T) :
    HasDefect S T r ∧ InfiniteShift (ampShift T r) :=
  ⟨F.defect h, F.infinite_amplification h⟩

end ShiftFiltration
end Shifts

