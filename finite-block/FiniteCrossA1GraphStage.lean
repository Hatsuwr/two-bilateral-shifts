import FiniteCrossA1MatrixDetection

/-! Candidate specialization to graph-coordinate arrays with slot support. -/
namespace NousphereA1

noncomputable def graphCoeff {m l r k h : ℕ}
    (Y : Fin k → Fin r → Fin m → ℂ) (Z : Fin h → Fin r → Fin l → ℂ)
    (v : Fin k × Fin h) : Matrix (Fin m) (Fin l) ℂ :=
  fun i j => ∑ t, Y v.1 t i * star (Z v.2 t j)

theorem graphAux_identity {m l r k h d e : ℕ}
    (Y : Fin k → Fin r → Fin m → ℂ) (Z : Fin h → Fin r → Fin l → ℂ)
    (V : Matrix (Fin d) (Fin k) ℂ) (U : Matrix (Fin e) (Fin h) ℂ)
    (row : Fin r × Fin d → Fin m) (col : Fin r × Fin e → Fin l)
    (hy : ∀ k t a i, Y k t (row (a,i)) = if a = t then V i k else 0)
    (hz : ∀ h t b j, Z h t (col (b,j)) = if b = t then U j h else 0)
    (C : Matrix (Fin k) (Fin h) ℂ) (a : Fin r) (i : Fin d) (b : Fin r) (j : Fin e) :
    (Fintype.linearCombination ℂ (graphCoeff Y Z) (fun z => C z.1 z.2))
      (row (a,i)) (col (b,j)) =
        if a = b then ((V * C) * U.conjTranspose) i j else 0 := by
  classical
  rw [Fintype.linearCombination_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, graphCoeff]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [hy, hz]
  exact auxiliary_block_factor U V C a b i j

theorem graph_finite_detection {n m l r k h d e : ℕ}
    (p : Fin m → Fin n) (q : Fin l → Fin n)
    (Y : Fin k → Fin r → Fin m → ℂ) (Z : Fin h → Fin r → Fin l → ℂ)
    (V : Matrix (Fin d) (Fin k) ℂ) (Vi : Matrix (Fin k) (Fin d) ℂ)
    (U : Matrix (Fin e) (Fin h) ℂ) (Uinv : Matrix (Fin e) (Fin h) ℂ)
    (hV : Vi * V = 1) (hU : U.conjTranspose * Uinv = 1)
    (row : Fin r × Fin d → Fin m) (col : Fin r × Fin e → Fin l)
    (hy : ∀ k t a i, Y k t (row (a,i)) = if a = t then V i k else 0)
    (hz : ∀ h t b j, Z h t (col (b,j)) = if b = t then U j h else 0) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ M : Matrix (Fin n) (Fin n) ℂ, M.rank < r →
      (1/4 : ℝ) ≤ ‖rectHS (M.submatrix p q)‖ → ‖rectHS M‖ ≤ 2 →
      ∃ X : Matrix (Fin m) (Fin l) ℂ,
        (∀ u : Fin k, ∀ v : Fin h,
          (∑ t : Fin r, ∑ j : Fin l, ∑ i : Fin m,
            (Z v t j * star (Y u t i)) * X i j) = 0) ∧
        ‖rectOp X‖ ≤ 1 ∧ μ ≤ (Matrix.trace ((M.submatrix p q).conjTranspose * X)).re := by
  obtain ⟨μ, hμ, H⟩ :=
    matrix_uniform_detection p q (graphCoeff Y Z) V Vi U.conjTranspose Uinv hV hU
      row col (graphAux_identity Y Z V U row col hy hz)
  refine ⟨μ,hμ,?_⟩
  intro M hM hlo hhi
  obtain ⟨X, hX, hn, hp⟩ := H M hM hlo hhi
  refine ⟨X, ?_, hn, hp⟩
  exact (graph_cross_iff_pairings Y Z X).mp hX

end NousphereA1
#print axioms NousphereA1.graphAux_identity
#print axioms NousphereA1.graph_finite_detection
