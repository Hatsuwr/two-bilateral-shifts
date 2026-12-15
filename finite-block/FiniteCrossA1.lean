import Mathlib.Data.Matrix.Rank
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic.Linarith

/-! Candidate source for Nousphere A1. Not compiled on the pinned toolchain. -/
namespace NousphereA1

open Matrix

theorem rank_ge_repeated_entry {m n d e r : ℕ}
    (M : Matrix (Fin m) (Fin n) ℂ) (B : Matrix (Fin d) (Fin e) ℂ)
    (row : Fin r × Fin d → Fin m) (col : Fin r × Fin e → Fin n)
    (h : ∀ a i b j, M (row (a,i)) (col (b,j)) =
        if a = b then B i j else 0)
    (hB : B ≠ 0) : r ≤ M.rank := by
  classical
  obtain ⟨i,j,hij⟩ : ∃ i j, B i j ≠ 0 := by
    by_contra! hz
    apply hB
    ext i j
    simpa using hz i j
  let w : Fin r → ℂ := fun _ => B i j
  let L : Matrix (Fin r) (Fin m) ℂ :=
    fun a k => if k = row (a,i) then 1 else 0
  let R : Matrix (Fin n) (Fin r) ℂ :=
    fun k b => if k = col (b,j) then 1 else 0
  have hLM (a : Fin r) (k : Fin n) : (L * M) a k = M (row (a,i)) k := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (row (a,i))]
    · simp [L]
    · intro z _ hn
      simp [L, hn]
    · simp
  have hLMR (a b : Fin r) : ((L * M) * R) a b =
      M (row (a,i)) (col (b,j)) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (col (b,j))]
    · simp [R, hLM]
    · intro z _ hn
      simp [R, hn]
    · simp
  have hs : (L * M) * R = Matrix.diagonal w := by
    ext a b
    rw [hLMR, h]
    by_cases hab : a = b <;> simp [w, hab, eq_comm]
  have he : {a : Fin r // w a ≠ 0} ≃ Fin r :=
    { toFun := Subtype.val
      invFun := fun a => ⟨a, hij⟩
      left_inv := by intro a; cases a; rfl
      right_inv := by intro a; rfl }
  have hr : (Matrix.diagonal w).rank = r := by
    rw [Matrix.rank_diagonal, Fintype.card_congr he, Fintype.card_fin]
  calc
    r = (Matrix.diagonal w).rank := hr.symm
    _ ≤ M.rank := by
      rw [← hs]
      exact (Matrix.rank_mul_le_left (L * M) R).trans (Matrix.rank_mul_le_right L M)

theorem coefficient_factor_ne_zero {a b c d : ℕ}
    (L : Matrix (Fin a) (Fin b) ℂ) (Linv : Matrix (Fin b) (Fin a) ℂ)
    (C : Matrix (Fin b) (Fin c) ℂ)
    (R : Matrix (Fin c) (Fin d) ℂ) (Rinv : Matrix (Fin d) (Fin c) ℂ)
    (hL : Linv * L = 1) (hR : R * Rinv = 1) (hC : C ≠ 0) :
    (L * C) * R ≠ 0 := by
  intro hz
  apply hC
  calc
    C = ((Linv * L) * C) * (R * Rinv) := by simp [hL, hR]
    _ = (Linv * ((L * C) * R)) * Rinv := by simp only [Matrix.mul_assoc]
    _ = 0 := by simp [hz]

/-- Compactness step, separated from proving compactness of the matrix test set. -/
theorem uniform_positive_of_compact {X W : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsCompact S) (pair : W → X → ℝ)
    (hc : ∀ w, Continuous (pair w))
    (hp : ∀ x ∈ S, ∃ w, 0 < pair w x) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ x ∈ S, ∃ w, μ ≤ pair w x := by
  classical
  by_cases hn : S.Nonempty
  · let w : S → W := fun x => Classical.choose (hp x.1 x.2)
    have hw (x : S) : 0 < pair (w x) x.1 :=
      Classical.choose_spec (hp x.1 x.2)
    let δ : S → ℝ := fun x => pair (w x) x.1 / 2
    let U : S → Set X := fun x => {y | δ x < pair (w x) y}
    have hu (x : S) : IsOpen (U x) := isOpen_lt continuous_const (hc (w x))
    have cover : S ⊆ ⋃ x, U x := by
      intro x hx
      refine Set.mem_iUnion.mpr ⟨⟨x,hx⟩, ?_⟩
      change pair (w ⟨x,hx⟩) x / 2 < pair (w ⟨x,hx⟩) x
      have hh := hw ⟨x,hx⟩
      linarith
    obtain ⟨t,ht⟩ := hS.elim_finite_subcover U hu cover
    have ht' : t.Nonempty := by
      obtain ⟨x,hx⟩ := hn
      obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (ht hx)
      exact ⟨y, (Set.mem_iUnion.mp hy).choose⟩
    refine ⟨t.inf' ht' δ, ?_, ?_⟩
    · rw [Finset.lt_inf'_iff]
      intro y _
      exact half_pos (hw y)
    · intro x hx
      obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (ht hx)
      obtain ⟨hyT,hyU⟩ := Set.mem_iUnion.mp hy
      refine ⟨w y, le_trans ?_ (le_of_lt hyU)⟩
      exact Finset.inf'_le δ hyT
  · refine ⟨1, zero_lt_one, ?_⟩
    intro x hx
    exact (hn ⟨x,hx⟩).elim

end NousphereA1
