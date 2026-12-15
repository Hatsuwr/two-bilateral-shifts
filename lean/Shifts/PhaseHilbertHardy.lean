import Shifts.PhaseHardyGeneric

noncomputable section
namespace Shifts
open MeasureTheory Matrix Filter
open scoped InnerProductSpace Topology

variable {I : Type*} [Fintype I]

def phaseHilbertHardy (l : ℤ) : Submodule ℂ (PhaseHilbertFamily I) :=
  (Submodule.pi Set.univ fun _ : I => haarHardyLevel l).comap
    (WithLp.linearEquiv 2 ℂ (PhaseL2Family I)).toLinearMap

@[simp] theorem mem_phaseHilbertHardy (l : ℤ) (f : PhaseHilbertFamily I) :
    f ∈ phaseHilbertHardy l ↔ ∀ i, f i ∈ haarHardyLevel l := by
  simp [phaseHilbertHardy, Submodule.mem_pi]

theorem phaseHilbertHardy_closed (l : ℤ) :
    IsClosed (phaseHilbertHardy (I := I) l : Set (PhaseHilbertFamily I)) := by
  have h (i : I) : IsClosed ((fun f : PhaseHilbertFamily I => f i) ⁻¹'
      (haarHardyLevel l : Set CircleL2)) :=
    (haarHardyLevel_closed l).preimage ((continuous_apply i).comp (PiLp.continuousLinearEquiv 2 ℂ (fun _ : I => PhaseL2)).continuous)
  convert isClosed_iInter h using 1
  ext f
  simp [Set.mem_iInter]

theorem phaseHilbertHardy_anti : Antitone (phaseHilbertHardy (I := I)) := by
  intro a b hab f hf
  exact (mem_phaseHilbertHardy _ _).2 fun i =>
    haarHardyLevel_anti hab ((mem_phaseHilbertHardy _ _).1 hf i)

theorem phaseHilbertHardy_separated (f : PhaseHilbertFamily I)
    (hf : ∀ n : ℕ, f ∈ phaseHilbertHardy n) : f = 0 := by
  apply (WithLp.linearEquiv 2 ℂ (PhaseL2Family I)).injective
  funext i
  exact haarHardyLevel_separated (f i) fun n => (mem_phaseHilbertHardy _ _).1 (hf n) i

theorem phaseHilbertHardy_witness (i : I) (l : ℤ) :
    ∃ f ∈ phaseHilbertHardy (I := I) l, f ∈ (phaseHilbertHardy (l + 1))ᗮ ∧ f ≠ 0 := by
  classical
  obtain ⟨v, hv, hvo, hvn⟩ := haarHardyLevel_witness l
  let f : PhaseHilbertFamily I := (WithLp.linearEquiv 2 ℂ (PhaseL2Family I)).symm (Pi.single i v)
  have hfi : f i = v := by
    change (Pi.single (f := fun _ : I => PhaseL2) i v) i = v
    simp
  have hfj (j : I) (hj : j ≠ i) : f j = 0 := by
    change (Pi.single (f := fun _ : I => PhaseL2) i v) j = 0
    simp [Pi.single_eq_of_ne hj]
  refine ⟨f, (mem_phaseHilbertHardy _ _).2 ?_, (Submodule.mem_orthogonal' _ _).2 ?_, ?_⟩
  · intro j
    by_cases h : j = i
    · subst j
      rwa [hfi]
    · simp [hfj _ h]
  · intro g hg
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · rw [hfi]
      exact (Submodule.mem_orthogonal' _ _).1 hvo (g i) ((mem_phaseHilbertHardy _ _).1 hg i)
    · intro j _ hj
      rw [hfj _ hj, inner_zero_left]
    · simp
  · intro hf
    exact hvn (hfi.symm.trans (congrArg (fun y : PhaseHilbertFamily I => y i) hf))


theorem phaseHilbertHardy_dense :
    Dense {f : PhaseHilbertFamily I | ∃ n : ℕ, f ∈ phaseHilbertHardy (-(n : ℤ))} := by
  classical
  let J := PiLp.continuousLinearEquiv 2 ℂ (fun _ : I => PhaseL2)
  have hd := dense_pi (ι := I) (α := fun _ => PhaseL2) Set.univ
    (s := fun _ => {f : PhaseL2 | ∃ n : ℕ, f ∈ haarHardyLevel (-(n : ℤ))})
    (fun _ _ => haarHardyLevel_dense)
  apply (hd.preimage J.toHomeomorph.isOpenMap).mono
  intro f hf
  have hf' (i : I) : ∃ n : ℕ, f i ∈ haarHardyLevel (-(n : ℤ)) :=
    hf i (Set.mem_univ i)
  choose n hn using hf'
  let N := ∑ i, n i
  refine ⟨N, (mem_phaseHilbertHardy _ _).2 fun i => ?_⟩
  have hle : n i ≤ N := Finset.single_le_sum (fun j _ => Nat.zero_le (n j)) (Finset.mem_univ i)
  exact haarHardyLevel_anti (by omega) (hn i)

end Shifts
