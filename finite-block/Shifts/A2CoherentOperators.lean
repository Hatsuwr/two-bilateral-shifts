import Shifts.DenseStageExtension
import Mathlib.Analysis.InnerProductSpace.Projection

noncomputable section
namespace Shifts.A2CoherentOperators
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The compatible stage values themselves define the missing linear map on
the dense union. Neither a chosen coordinate realization nor a separately
given map on the union is required. -/
theorem exists_stageOperator
    (K : ℕ → Submodule ℂ H) (hmon : Monotone K)
    (hden : Dense ((⨆ i, K i : Submodule ℂ H) : Set H))
    (B : ∀ i, K i →L[ℂ] K i)
    (hcoh : ∀ i j (hij : i ≤ j) (x : K i),
      (B j ⟨x.1, hmon hij x.2⟩ : H) = (B i x : H))
    {M : ℝ} (hM : 0 ≤ M) (hnorm : ∀ i, ‖B i‖ ≤ M) :
    ∃ A : H →L[ℂ] H, ‖A‖ ≤ M ∧ ∀ i (x : K i), A x = (B i x : H) := by
  let D : Submodule ℂ H := ⨆ i, K i
  have hm (x : D) : ∃ i, (x : H) ∈ K i :=
    (Submodule.mem_iSup_of_directed K hmon.directed_le).mp x.2
  let i0 (x : D) : ℕ := (hm x).choose
  let f (x : D) : H := (B (i0 x) ⟨x.1, (hm x).choose_spec⟩ : H)
  have hf (x : D) (j : ℕ) (hx : (x : H) ∈ K j) :
      f x = (B j ⟨x.1, hx⟩ : H) := by
    let l := max (i0 x) j
    exact (hcoh (i0 x) l (le_max_left _ _) ⟨x.1, (hm x).choose_spec⟩).symm.trans
      (hcoh j l (le_max_right _ _) ⟨x.1, hx⟩)
  let F : D →ₗ[ℂ] H :=
    { toFun := f
      map_add' := by
        intro x y
        let l := max (i0 x) (i0 y)
        have hx : (x : H) ∈ K l := hmon (le_max_left _ _) (hm x).choose_spec
        have hy : (y : H) ∈ K l := hmon (le_max_right _ _) (hm y).choose_spec
        rw [hf (x + y) l ((K l).add_mem hx hy), hf x l hx, hf y l hy]
        exact congrArg Subtype.val ((B l).map_add ⟨x.1, hx⟩ ⟨y.1, hy⟩)
      map_smul' := by
        intro c x
        have hx : (x : H) ∈ K (i0 x) := (hm x).choose_spec
        rw [hf (c • x) (i0 x) ((K (i0 x)).smul_mem c hx), hf x (i0 x) hx]
        exact congrArg Subtype.val ((B (i0 x)).map_smul c ⟨x.1, hx⟩) }
  have hbound (x : D) : ‖F x‖ ≤ M * ‖x‖ := by
    change ‖B (i0 x) ⟨x.1, (hm x).choose_spec⟩‖ ≤ M * ‖x‖
    exact ((B (i0 x)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hnorm (i0 x)) (norm_nonneg x))
  let A := A2DenseExtension.denseExtend D hden F M hbound
  refine ⟨A, A2DenseExtension.denseExtend_opNorm_le D hden F M hM hbound, ?_⟩
  intro i x
  let y : D := ⟨x.1, Submodule.mem_iSup_of_mem i x.2⟩
  exact (A2DenseExtension.denseExtend_apply D hden F M hbound y).trans (hf y i x.2)


omit [CompleteSpace H] in
/-- Successor compatibility suffices for the union map. -/
theorem coherence_of_successor
    (K : ℕ → Submodule ℂ H) (hmon : Monotone K)
    (B : ∀ i, K i →L[ℂ] K i)
    (hstep : ∀ i (x : K i),
      (B (i+1) ⟨x.1, hmon (Nat.le_succ i) x.2⟩ : H) = (B i x : H)) :
    ∀ i j (hij : i ≤ j) (x : K i),
      (B j ⟨x.1, hmon hij x.2⟩ : H) = (B i x : H) := by
  intro i j hij x
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hj ih => exact (hstep j ⟨x.1, hmon hj x.2⟩).trans ih

/-- Coherent adjoints on the finite stages extend as the ambient adjoint.
This proof uses only the dense pairing extension, not compactness of a
set of operators nor any choice of bases. -/
theorem adjoint_of_stageOperator
    (K : ℕ → Submodule ℂ H) [∀ i, CompleteSpace (K i)] (hmon : Monotone K)
    (hden : Dense ((⨆ i, K i : Submodule ℂ H) : Set H))
    (B : ∀ i, K i →L[ℂ] K i)
    (hstar : ∀ i j (hij : i ≤ j) (x : K i),
      ((B j).adjoint ⟨x.1, hmon hij x.2⟩ : H) = ((B i).adjoint x : H))
    (A : H →L[ℂ] H) (hA : ∀ i (x : K i), A x = (B i x : H))
    (i : ℕ) (x : K i) :
    A.adjoint x = ((B i).adjoint x : H) := by
  let D : Submodule ℂ H := ⨆ i, K i
  refine A2DenseExtension.adjoint_intertwines_of_dense_pairing D hden A
    (K i).subtypeₗᵢ (B i) x ?_
  intro y
  obtain ⟨j, hy⟩ := (Submodule.mem_iSup_of_directed K hmon.directed_le).mp y.2
  let l := max i j
  let x' : K l := ⟨x.1, hmon (le_max_left i j) x.2⟩
  let y' : K l := ⟨y.1, hmon (le_max_right i j) hy⟩
  change ⟪(x : H), A y'⟫_ℂ = ⟪((B i).adjoint x : H), (y' : H)⟫_ℂ
  rw [hA l y', ← hstar i l (le_max_left i j) x]
  exact (ContinuousLinearMap.adjoint_inner_left (B l) y' x').symm

/-- A uniformly bounded stage family with forward and adjoint successor
compatibility gives a single ambient operator reducing every stage. -/
theorem exists_reducing_stageOperator
    (K : ℕ → Submodule ℂ H) [∀ i, CompleteSpace (K i)] (hmon : Monotone K)
    (hden : Dense ((⨆ i, K i : Submodule ℂ H) : Set H))
    (B : ∀ i, K i →L[ℂ] K i)
    (hstep : ∀ i (x : K i),
      (B (i+1) ⟨x.1, hmon (Nat.le_succ i) x.2⟩ : H) = (B i x : H))
    (hstepStar : ∀ i (x : K i),
      ((B (i+1)).adjoint ⟨x.1, hmon (Nat.le_succ i) x.2⟩ : H) =
      ((B i).adjoint x : H))
    {M : ℝ} (hM : 0 ≤ M) (hnorm : ∀ i, ‖B i‖ ≤ M) :
    ∃ A : H →L[ℂ] H, ‖A‖ ≤ M ∧
      ∀ i (x : K i), A x = (B i x : H) ∧ A.adjoint x = ((B i).adjoint x : H) := by
  obtain ⟨A, hAM, hA⟩ := exists_stageOperator K hmon hden B
    (coherence_of_successor K hmon B hstep) hM hnorm
  exact ⟨A, hAM, fun i x => ⟨hA i x,
    adjoint_of_stageOperator K hmon hden B
      (coherence_of_successor K hmon (fun j => (B j).adjoint) hstepStar) A hA i x⟩⟩

end Shifts.A2CoherentOperators

#print axioms Shifts.A2CoherentOperators.exists_stageOperator

#print axioms Shifts.A2CoherentOperators.coherence_of_successor
#print axioms Shifts.A2CoherentOperators.adjoint_of_stageOperator
#print axioms Shifts.A2CoherentOperators.exists_reducing_stageOperator
