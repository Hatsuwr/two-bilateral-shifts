import FiniteCrossA1OpSpace
import FiniteCrossA1Synthesis
import FiniteCrossA1GraphMembership
import FiniteCrossA1Assembly
import Mathlib.Tactic.NormNum

/-! Candidate finite matrix detection, not yet compiled. The premise hAux
is the auxiliary block identity supplied by the private finite graph step. -/
namespace NousphereA1
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1500000

open scoped InnerProductSpace

def cornerMatrixLin {n m l : ℕ} (p : Fin m → Fin n) (q : Fin l → Fin n) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin l) ℂ where
  toFun := fun M => M.submatrix p q
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

theorem matrix_uniform_detection {n m l d e k h r : ℕ}
    (p : Fin m → Fin n) (q : Fin l → Fin n)
    (G : Fin k × Fin h → Matrix (Fin m) (Fin l) ℂ)
    (V : Matrix (Fin d) (Fin k) ℂ) (Vi : Matrix (Fin k) (Fin d) ℂ)
    (Ustar : Matrix (Fin h) (Fin e) ℂ) (Ustari : Matrix (Fin e) (Fin h) ℂ)
    (hV : Vi * V = 1) (hU : Ustar * Ustari = 1)
    (row : Fin r × Fin d → Fin m) (col : Fin r × Fin e → Fin l)
    (hAux : ∀ (C : Matrix (Fin k) (Fin h) ℂ) a i b j,
      (Fintype.linearCombination ℂ G (fun z => C z.1 z.2)) (row (a,i)) (col (b,j)) =
        if a = b then ((V * C) * Ustar) i j else 0) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ M : Matrix (Fin n) (Fin n) ℂ, M.rank < r →
      (1/4 : ℝ) ≤ ‖rectHS (M.submatrix p q)‖ → ‖rectHS M‖ ≤ 2 →
      ∃ X : Matrix (Fin m) (Fin l) ℂ,
        rectHS X ∈ (Submodule.span ℂ (Set.range (fun i => rectHS (G i))))ᗮ ∧
        ‖rectOp X‖ ≤ 1 ∧
        μ ≤ (Matrix.trace ((M.submatrix p q).conjTranspose * X)).re := by
  classical
  let A := rectHSEquiv n n
  let B := rectHSEquiv m l
  let T := (rectOpEquiv n n).toLinearMap.comp A.symm.toLinearMap
  let J := B.toLinearMap.comp ((cornerMatrixLin p q).comp A.symm.toLinearMap)
  let S := Submodule.span ℂ (Set.range G)
  let H := Submodule.span ℂ (Set.range (fun i => rectHS (G i)))
  have hSpan : S.map B.toLinearMap = H := by
    dsimp [S,H]
    rw [Submodule.map_span]
    congr 1
    ext v
    constructor
    · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨G i, ⟨i,rfl⟩, rfl⟩
  have hRank (x : RectHS n n) :
      ((A.symm x).rank : Cardinal) = LinearMap.rank (T x).toLinearMap := by
    rw [rectOp_rank (A.symm x), Module.finrank_eq_rank]
    rfl
  have hgraph : ∀ x, J x ∈ H → J x ≠ 0 →
      (r : Cardinal) ≤ LinearMap.rank (T x).toLinearMap := by
    intro x hx hn
    rw [← hSpan] at hx
    obtain ⟨Y,hY,hEq⟩ := hx
    have hne : Y ≠ 0 := by
      intro hz
      apply hn
      rw [← hEq, hz, map_zero]
    have heq : Y = (A.symm x).submatrix p q := B.injective hEq
    have hlow := rank_on_graph_span G V Vi Ustar Ustari hV hU row col hAux hY hne
    rw [heq] at hlow
    have htotal := hlow.trans (rank_submatrix_le_rect (A.symm x) p q)
    rw [← hRank x]
    exact_mod_cast htotal
  have hTc : Continuous T := T.continuous_of_finiteDimensional
  have hJc : Continuous J := J.continuous_of_finiteDimensional
  obtain ⟨μ,hμ,hμall⟩ := uniform_stage_cross_detection
    (X := RectHS n n) (H := RectHS m l) (E := EuclideanSpace ℂ (Fin n))
    (F := EuclideanSpace ℂ (Fin n)) (W := ↥(crossOperatorSpace H))
    T hTc J hJc
    H (crossOperatorLift H) (range_crossOperatorLift H) r hgraph
  refine ⟨μ,hμ,?_⟩
  intro M hM hlo hhi
  let x := A M
  have hx : A.symm x = M := A.symm_apply_apply M
  have hxr : ¬ (r : Cardinal) ≤ LinearMap.rank (T x).toLinearMap := by
    rw [← hRank x, hx]
    exact_mod_cast (not_le.mpr hM)
  have hjx : J x = rectHS (M.submatrix p q) := by
    change B ((A.symm x).submatrix p q) = _
    rw [hx]
    rfl
  have hlo' : (1/4 : ℝ) ≤ ‖J x‖ := by rwa [hjx]
  obtain ⟨w,hw,hwp⟩ := hμall x hxr hlo' hhi
  let X := (rectOpEquiv m l).symm (w : RectOp m l)
  have hXop : rectOp X = (w : RectOp m l) :=
    (rectOpEquiv m l).apply_symm_apply w
  have hXhs : crossOperatorLift H w = rectHS X := rfl
  have hXcross : rectHS X ∈ Hᗮ := w.property
  have hXnorm : ‖rectOp X‖ ≤ 1 := by rwa [hXop]
  refine ⟨X,hXcross,hXnorm,?_⟩
  simpa only [hjx, hXhs, rectHS_inner_eq_trace] using hwp

end NousphereA1
#print axioms NousphereA1.matrix_uniform_detection
