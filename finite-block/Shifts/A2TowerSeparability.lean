import Mathlib.Topology.Bases
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
namespace Shifts.A2TowerSeparability
open Filter Topology TopologicalSpace
open scoped BigOperators

section GeneralSeparable

variable (V : ℕ → Type*)
variable [∀ m, NormedAddCommGroup (V m)] [∀ m, InnerProductSpace ℂ (V m)]
variable [∀ m, CompleteSpace (V m)]

private theorem continuous_lp_single (i : ℕ) :
    Continuous (fun a : V i => lp.single (E := V) 2 i a) := (lp.isometry_single (E := V) (p := 2) i).continuous

/-- A countable `ℓ²` direct sum of separable Hilbert spaces is separable. -/
theorem separableSpace_lp_two_of_separable [∀ m, SeparableSpace (V m)] :
    SeparableSpace (lp V 2) := by
  let f (m : ℕ) : (∀ i : Fin m, V i.1) → lp V 2 :=
    fun v => ∑ i : Fin m, lp.single (E := V) 2 i.1 (v i)
  have hf_cont (m : ℕ) : Continuous (f m) :=
    continuous_finset_sum Finset.univ fun i _ =>
      (continuous_lp_single V i.1).comp (continuous_apply i)
  have hex (m : ℕ) : ∃ s : Set (∀ i : Fin m, V i.1), s.Countable ∧ Dense s :=
    TopologicalSpace.exists_countable_dense (∀ i : Fin m, V i.1)
  choose S hS_count hS_dense using hex
  let T : Set (lp V 2) := ⋃ m : ℕ, f m '' S m
  refine ⟨⟨T, Set.countable_iUnion fun m => (hS_count m).image (f m), ?_⟩⟩
  intro x
  have hhas : HasSum (fun i : ℕ => lp.single (E := V) 2 i (x i)) x :=
    lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) x
  have htend : Tendsto (fun m : ℕ => f m (fun i : Fin m => x i.1)) atTop (𝓝 x) := by
    have hnat := hhas.tendsto_sum_nat
    refine hnat.congr fun m => ?_
    simpa [f] using (Fin.sum_univ_eq_sum_range (fun i : ℕ => lp.single (E := V) 2 i (x i)) m).symm
  refine isClosed_closure.mem_of_tendsto htend (Eventually.of_forall fun m => ?_)
  have hmem : f m (fun i : Fin m => x i.1) ∈ closure (f m '' S m) :=
    image_closure_subset_closure_image (hf_cont m)
      ⟨fun i : Fin m => x i.1, hS_dense m _, rfl⟩
  exact closure_mono (Set.subset_iUnion (fun k => f k '' S k) m) hmem

end GeneralSeparable

section FiniteDimensional

private theorem separableSpace_of_finiteDimensional (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] :
    SeparableSpace E := by
  let d := Module.finrank ℂ E
  let e : (Fin d → ℂ) ≃ₜ E :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin d => ℂ)).symm.toHomeomorph.trans
      (stdOrthonormalBasis ℂ E).repr.symm.toHomeomorph
  exact e.surjective.denseRange.separableSpace e.continuous

/-- A countable `ℓ²` direct sum of finite-dimensional complex Hilbert increments is separable. -/
theorem separableSpace_lp_two_of_finiteDimensional (V : ℕ → Type*)
    [∀ m, NormedAddCommGroup (V m)] [∀ m, InnerProductSpace ℂ (V m)]
    [∀ m, FiniteDimensional ℂ (V m)] :
    SeparableSpace (lp V 2) := by
  letI (m : ℕ) : CompleteSpace (V m) := FiniteDimensional.complete ℂ (V m)
  letI (m : ℕ) : SeparableSpace (V m) := separableSpace_of_finiteDimensional (V m)
  exact separableSpace_lp_two_of_separable V

end FiniteDimensional

end Shifts.A2TowerSeparability

#print axioms Shifts.A2TowerSeparability.separableSpace_lp_two_of_separable
#print axioms Shifts.A2TowerSeparability.separableSpace_lp_two_of_finiteDimensional
