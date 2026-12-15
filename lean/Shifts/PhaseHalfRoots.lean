import Shifts.PhaseClearedDefect
import Mathlib.Data.Multiset.Bind

noncomputable section

namespace Shifts
open Polynomial Multiset

def phaseReciprocal (a : ℂ) : ℂ := star (a⁻¹)

@[simp] theorem phaseReciprocal_invol (a : ℂ) :
    phaseReciprocal (phaseReciprocal a) = a := by
  simp [phaseReciprocal, ← star_inv]

theorem phaseReciprocal_injective : Function.Injective phaseReciprocal :=
  Function.Involutive.injective phaseReciprocal_invol

@[simp] theorem phaseReciprocal_norm (a : ℂ) : ‖phaseReciprocal a‖ = ‖a‖⁻¹ := by
  simp [phaseReciprocal]

@[simp] theorem phaseReciprocal_zero : phaseReciprocal 0 = 0 := by simp [phaseReciprocal]

open scoped Classical in
def phaseHalfCount (M : Multiset ℂ) (a : ℂ) : ℕ :=
  if a = 0 then 0 else if ‖a‖ < 1 then M.count a else if ‖a‖ = 1 then M.count a / 2 else 0

def phaseHalfRoots (M : Multiset ℂ) : Multiset ℂ := by
  classical
  exact ∑ a ∈ M.toFinset, replicate (phaseHalfCount M a) a

theorem phaseHalfRoots_count (M : Multiset ℂ) (a : ℂ) :
    (phaseHalfRoots M).count a = phaseHalfCount M a := by
  classical
  change (((M.toFinset.val.map (fun b => replicate (phaseHalfCount M b) b)).sum)).count a = _
  rw [Multiset.count_sum]
  change (∑ b ∈ M.toFinset, (replicate (phaseHalfCount M b) b).count a) = _
  rw [Finset.sum_eq_single a]
  · exact Multiset.count_replicate_self _ _
  · intro b _ hb
    simp [Multiset.count_replicate, hb]
  · intro h
    have hn : a ∉ M := by simpa using h
    simp [phaseHalfCount, Multiset.count_eq_zero_of_not_mem hn]

/-- All nonzero roots are accounted for by one selected half and its
conjugate-reciprocal image; count at zero is handled separately. -/
theorem phaseHalfRoots_split (M : Multiset ℂ)
    (hp : ∀ a ≠ 0, M.count (phaseReciprocal a) = M.count a)
    (he : ∀ a : ℂ, ‖a‖ = 1 → Even (M.count a)) :
    M.filter (fun a => a ≠ 0) = phaseHalfRoots M + (phaseHalfRoots M).map phaseReciprocal := by
  classical
  apply Multiset.ext'
  intro a
  have hm : ((phaseHalfRoots M).map phaseReciprocal).count a =
      (phaseHalfRoots M).count (phaseReciprocal a) := by
    simpa only [phaseReciprocal_invol] using
      (Multiset.count_map_eq_count' phaseReciprocal (phaseHalfRoots M) phaseReciprocal_injective (phaseReciprocal a))
  rw [Multiset.count_add, hm, phaseHalfRoots_count, phaseHalfRoots_count]
  by_cases ha : a = 0
  · subst a
    simp [phaseHalfCount, Multiset.count_filter]
  · have hne : phaseReciprocal a ≠ 0 := fun h =>
      ha (phaseReciprocal_injective (h.trans phaseReciprocal_zero.symm))
    have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    rw [Multiset.count_filter (p := fun b : ℂ => b ≠ 0), if_pos ha]
    rcases lt_trichotomy ‖a‖ 1 with h | h | h
    · have hbig : 1 < ‖phaseReciprocal a‖ := by
        rw [phaseReciprocal_norm]; exact (one_lt_inv₀ hpos).2 h
      rw [phaseReciprocal_norm] at hbig
      simp [phaseHalfCount, ha, hne, h, ne_of_lt h, not_lt_of_gt hbig]
    · have hunit : ‖phaseReciprocal a‖ = 1 := by simp [h]
      have hev := he a h
      simp [phaseHalfCount, ha, hne, h, hunit, hp a ha]
      obtain ⟨d, hd⟩ := hev
      omega
    · have hsmall : ‖phaseReciprocal a‖ < 1 := by
        rw [phaseReciprocal_norm]; exact (inv_lt_one₀ hpos).2 h
      rw [phaseReciprocal_norm] at hsmall
      simp [phaseHalfCount, ha, hne, not_lt_of_gt h, ne_of_gt h, hsmall, hp a ha]

theorem phaseClearedDefect_split_roots (A : ℂ[X]) {N : ℕ} (hN : A.natDegree ≤ N)
    (hA : ∀ z : ℂ, ‖z‖ = 1 → ‖A.eval z‖ ≤ 1) (hP : phaseClearedDefect A N ≠ 0) :
    let M := (phaseClearedDefect A N).roots
    M.filter (fun a => a ≠ 0) = phaseHalfRoots M + (phaseHalfRoots M).map phaseReciprocal := by
  dsimp only
  apply phaseHalfRoots_split
  · intro a ha
    simp only [count_roots, phaseReciprocal]
    exact phaseClearedDefect_nonzero_roots_pair A hN hP ha
  · intro a ha
    rw [count_roots]
    exact phaseClearedDefect_circle_multiplicity_even A hN hA hP ha

end Shifts
