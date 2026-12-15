import Shifts.PhaseFactorization

noncomputable section
namespace Shifts
open Polynomial Multiset

/-- For a strictly positive cleared symbol the half of the nonzero roots may
be chosen entirely outside the unit circle. -/
theorem phase_exterior_half {P : ℂ[X]} (hP : P ≠ 0) {N : ℕ}
    (hN : P.natDegree ≤ N+N) (hself : phaseReflectAdj (N+N) P = P)
    (hpos : ∀ z : ℂ, ‖z‖ = 1 → 0 < (P.eval z / z^N).re) :
    ∃ S : Multiset ℂ,
      (∀ a ∈ S, 1 < ‖a‖) ∧
      P.roots.filter (fun a => a ≠ 0) = S + S.map phaseReciprocal := by
  classical
  let M := P.roots
  let I := phaseHalfRoots M
  let S := I.map phaseReciprocal
  have hcircle (a : ℂ) (ha : ‖a‖ = 1) : a ∉ M := by
    intro hm
    have hr : P.eval a = 0 := (mem_roots hP).mp hm
    have h := hpos a ha
    simp [hr] at h
  have hpair (a : ℂ) (ha : a ≠ 0) : M.count (phaseReciprocal a) = M.count a := by
    simp only [M, count_roots, phaseReciprocal]
    simpa only [hself] using phaseReflectAdj_rootMultiplicity P hP hN ha
  have heven (a : ℂ) (ha : ‖a‖ = 1) : Even (M.count a) := by
    rw [Multiset.count_eq_zero_of_not_mem (hcircle a ha)]
    exact Even.zero
  have hsplit := phaseHalfRoots_split M hpair heven
  refine ⟨S, ?_, ?_⟩
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
    have hcount : 0 < phaseHalfCount M b := by
      rw [← phaseHalfRoots_count]
      exact Multiset.count_pos.mpr hb
    have hb0 : b ≠ 0 := by
      intro h
      subst b
      simp [phaseHalfCount] at hcount
    have hbsmall : ‖b‖ < 1 := by
      by_cases hnot : ‖b‖ < 1
      · exact hnot
      · exfalso
        by_cases hu : ‖b‖ = 1
        · simpa [phaseHalfCount, hb0, hnot, hu, Multiset.count_eq_zero_of_not_mem (hcircle b hu)] using hcount
        · simpa [phaseHalfCount, hb0, hnot, hu] using hcount
    rw [phaseReciprocal_norm]
    exact (one_lt_inv₀ (norm_pos_iff.mpr hb0)).2 hbsmall
  · change M.filter (fun a => a ≠ 0) = S + S.map phaseReciprocal
    rw [hsplit]
    simp [S, I, Multiset.map_map, Function.comp_def, add_comm]

end Shifts
