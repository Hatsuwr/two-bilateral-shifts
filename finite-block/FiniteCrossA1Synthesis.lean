import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import FiniteCrossA1

/-! Candidate finite graph-synthesis bridge. Replays need FiniteCrossA1.olean. -/
namespace NousphereA1

theorem rank_on_graph_span {m n d e k l r : ℕ}
    (G : Fin k × Fin l → Matrix (Fin m) (Fin n) ℂ)
    (V : Matrix (Fin d) (Fin k) ℂ) (Vi : Matrix (Fin k) (Fin d) ℂ)
    (Ustar : Matrix (Fin l) (Fin e) ℂ) (Ustari : Matrix (Fin e) (Fin l) ℂ)
    (hV : Vi * V = 1) (hU : Ustar * Ustari = 1)
    (row : Fin r × Fin d → Fin m) (col : Fin r × Fin e → Fin n)
    (hAux : ∀ (C : Matrix (Fin k) (Fin l) ℂ) a i b j,
      (Fintype.linearCombination ℂ G (fun z => C z.1 z.2)) (row (a,i)) (col (b,j)) =
        if a = b then ((V * C) * Ustar) i j else 0)
    {M : Matrix (Fin m) (Fin n) ℂ}
    (hM : M ∈ Submodule.span ℂ (Set.range G)) (hn : M ≠ 0) :
    r ≤ M.rank := by
  classical
  rw [← Fintype.range_linearCombination] at hM
  obtain ⟨c, rfl⟩ := hM
  let C : Matrix (Fin k) (Fin l) ℂ := fun i j => c (i,j)
  have hc : (fun z : Fin k × Fin l => C z.1 z.2) = c := by
    funext z
    rcases z with ⟨i,j⟩
    rfl
  have hC : C ≠ 0 := by
    intro hz
    have hcz : c = 0 := by
      rw [← hc, hz]
      rfl
    apply hn
    simp [hcz]
  exact rank_ge_repeated_entry _ ((V * C) * Ustar) row col
    (by simpa only [hc] using hAux C)
    (coefficient_factor_ne_zero V Vi C Ustar Ustari hV hU hC)

/-- Rectangular monotonicity through one-hot selection, at the older pin. -/
theorem rank_submatrix_le_rect {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) ℂ) (row : Fin p → Fin m) (col : Fin q → Fin n) :
    (M.submatrix row col).rank ≤ M.rank := by
  classical
  let L : Matrix (Fin p) (Fin m) ℂ := fun a k => if k = row a then 1 else 0
  let R : Matrix (Fin n) (Fin q) ℂ := fun k b => if k = col b then 1 else 0
  have hLM (a : Fin p) (k : Fin n) : (L * M) a k = M (row a) k := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (row a)]
    · simp [L]
    · intro z _ hn
      simp [L, hn]
    · simp
  have hs : (L * M) * R = M.submatrix row col := by
    ext a b
    rw [Matrix.mul_apply, Finset.sum_eq_single (col b)]
    · simp [R, hLM]
    · intro z _ hn
      simp [R, hn]
    · simp
  rw [← hs]
  exact (Matrix.rank_mul_le_left (L * M) R).trans (Matrix.rank_mul_le_right L M)


end NousphereA1
