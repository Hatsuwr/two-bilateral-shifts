import Shifts.B5StreamingOrthogonalization

noncomputable section
namespace Shifts
open Filter MeasureTheory

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [MeasurableSpace E] [BorelSpace E]

def b5_scanAfter (f : ℕ → X → E) (s : X → ℕ) (x : X) : ℕ :=
  s x + b5_firstNonzeroIndex (fun n y => f (s y+n) y) x

def b5_scanPick (f : ℕ → X → E) : ℕ → X → ℕ
  | 0 => b5_firstNonzeroIndex f
  | n+1 => b5_scanAfter f (fun x => b5_scanPick f n x + 1)

theorem b5_scanAfter_measurable (f : ℕ → X → E) (hf : ∀ j, AEStronglyMeasurable (f j) μ)
    (s : X → ℕ) (hs : AEMeasurable s μ) : AEMeasurable (b5_scanAfter f s) μ := by
  apply hs.add
  apply b5_firstNonzeroIndex_aeMeasurable
  intro n
  exact b5_ae_countable_select f hf _ ((measurable_of_countable (fun k : ℕ => k+n)).comp_aemeasurable hs)

theorem b5_scanPick_measurable (f : ℕ → X → E) (hf : ∀ j, AEStronglyMeasurable (f j) μ)
    (n : ℕ) : AEMeasurable (b5_scanPick f n) μ := by
  induction n with
  | zero => exact b5_firstNonzeroIndex_aeMeasurable f hf
  | succ n ih =>
    exact b5_scanAfter_measurable f hf _ (ih.add aemeasurable_const)

theorem b5_scanPick_aestronglyMeasurable (f : ℕ → X → E) (hf : ∀ j, AEStronglyMeasurable (f j) μ)
    (n : ℕ) : AEStronglyMeasurable (fun x => f (b5_scanPick f n x) x) μ :=
  b5_ae_countable_select f hf _ (b5_scanPick_measurable f hf n)

theorem b5_scanAfter_spec (f : ℕ → X → E) (s : X → ℕ) (x : X)
    (ht : ∀ k, ∃ j ≥ k, f j x ≠ 0) :
    f (b5_scanAfter f s x) x ≠ 0 ∧ s x ≤ b5_scanAfter f s x ∧
      ∀ j, s x ≤ j → j < b5_scanAfter f s x → f j x = 0 := by
  let g := fun n y => f (s y+n) y
  have hp : ∃ n, g n x ≠ 0 := by
    obtain ⟨j,hj,hj'⟩ := ht (s x)
    exact ⟨j-s x,by simpa only [g, Nat.add_sub_of_le hj] using hj'⟩
  obtain ⟨hn,hmin⟩ := b5_firstNonzeroIndex_of_exists g x hp
  refine ⟨hn,?_,?_⟩
  · change s x ≤ s x + b5_firstNonzeroIndex g x
    omega
  · intro j h1 h2
    change j < s x + b5_firstNonzeroIndex g x at h2
    have hj : j-s x < b5_firstNonzeroIndex g x := by omega
    simpa only [g,Nat.add_sub_of_le h1] using hmin _ hj

theorem b5_scanPick_nonzero (f : ℕ → X → E) (x : X) (ht : ∀ k, ∃ j ≥ k, f j x ≠ 0) :
    ∀ n, f (b5_scanPick f n x) x ≠ 0 := by
  intro n
  cases n with
  | zero =>
    obtain ⟨j,_,hj⟩ := ht 0
    exact (b5_firstNonzeroIndex_of_exists f x ⟨j,hj⟩).1
  | succ n => exact (b5_scanAfter_spec f (fun y => b5_scanPick f n y + 1) x ht).1

theorem b5_scanPick_strictMono (f : ℕ → X → E) (x : X) :
    StrictMono (fun n => b5_scanPick f n x) := by
  apply strictMono_nat_of_lt_succ
  intro n
  change b5_scanPick f n x < b5_scanPick f n x + 1 + _
  omega

/-- Compression enumerates every nonzero row; no density is lost. -/
theorem b5_scanPick_complete (f : ℕ → X → E) (x : X) (ht : ∀ k, ∃ j ≥ k, f j x ≠ 0)
    (j : ℕ) (hj : f j x ≠ 0) : ∃ n, b5_scanPick f n x = j := by
  have hcover (n : ℕ) : ∀ k ≤ b5_scanPick f n x, f k x ≠ 0 → ∃ m, b5_scanPick f m x = k := by
    induction n with
    | zero =>
      intro k hk hk0
      obtain ⟨i,_,hi⟩ := ht 0
      have hm := (b5_firstNonzeroIndex_of_exists f x ⟨i,hi⟩).2
      refine ⟨0, le_antisymm ?_ hk⟩
      by_contra! hh
      exact hk0 (hm _ hh)
    | succ n ih =>
      intro k hk hk0
      by_cases hprev : k ≤ b5_scanPick f n x
      · exact ih k hprev hk0
      · have hm := (b5_scanAfter_spec f (fun y => b5_scanPick f n y + 1) x ht).2.2
        refine ⟨n+1,le_antisymm ?_ hk⟩
        by_contra! hh
        exact hk0 (hm k (by omega) hh)
  exact hcover j j ((b5_scanPick_strictMono f x).id_le j) hj

end Shifts
