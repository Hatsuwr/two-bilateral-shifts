import Shifts.A2GraphChart
import Mathlib.Logic.Equiv.Fin.Basic

noncomputable section
namespace Shifts.A2OrderedGraphChart
open Shifts.A2InvariantFamily Shifts.A2ActualDiagonal Shifts.A2InstalledDiagonal
open scoped InnerProductSpace

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {k r d : ℕ}

abbrev SideIndex (k r d : ℕ) := Fin k ⊕ (Σ _ : Fin r, Fin d)

def sideIndex (k r d : ℕ) : SideIndex k r d ≃ Fin (k+r*d) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.sigmaEquivProd (Fin r) (Fin d)).trans
    finProdFinEquiv)).trans finSumFinEquiv

@[simp] theorem sideIndex_left (i : Fin k) :
    sideIndex k r d (Sum.inl i) = Fin.castAdd (r*d) i := by
  simp [sideIndex]

@[simp] theorem sideIndex_right (i : Fin r) (a : Fin d) :
    sideIndex k r d (Sum.inr ⟨i,a⟩) = Fin.natAdd k (finProdFinEquiv (i,a)) := by
  simp [sideIndex, Equiv.sigmaEquivProd]

/-- An ordered orthonormal chart of an actual side. The old coordinates
come first, followed by the ordered Cartesian product of auxiliary slots. -/
def sideBasis (b : OrthonormalBasis (Fin k) ℂ H) (c : OrthonormalBasis (Fin d) ℂ F) :
    OrthonormalBasis (Fin (k+r*d)) ℂ (Side H F r) :=
  (b.prod (Pi.orthonormalBasis (fun _ : Fin r => c))).reindex (sideIndex k r d)

abbrev chart (b : OrthonormalBasis (Fin k) ℂ H) (c : OrthonormalBasis (Fin d) ℂ F) :=
  (sideBasis (r := r) b c).repr

/-- Exact old-basis coordinate, so the chart agrees with canonical primary
insertion by linearity. -/
theorem chart_primary_basis (b : OrthonormalBasis (Fin k) ℂ H)
    (c : OrthonormalBasis (Fin d) ℂ F) (i : Fin k) :
    chart (r := r) b c (primary H (Tuples r F) (b i)) =
      EuclideanSpace.single (Fin.castAdd (r*d) i) (1 : ℂ) := by
  have hb : sideBasis (r := r) b c (sideIndex k r d (Sum.inl i)) =
      primary H (Tuples r F) (b i) := by
    rw [sideBasis, OrthonormalBasis.reindex_apply, Equiv.symm_apply_apply,
      OrthonormalBasis.prod_apply]
    rfl
  rw [← hb, chart, OrthonormalBasis.repr_self, sideIndex_left]

/-- Exact coordinate of an auxiliary slot's own basis vector. -/
theorem chart_slot_basis (b : OrthonormalBasis (Fin k) ℂ H)
    (c : OrthonormalBasis (Fin d) ℂ F) (i : Fin r) (a : Fin d) :
    chart (r := r) b c (auxiliary H (Tuples r F) (slot i (c a))) =
      EuclideanSpace.single (Fin.natAdd k (finProdFinEquiv (i,a))) (1 : ℂ) := by
  have hb : sideBasis (r := r) b c (sideIndex k r d (Sum.inr ⟨i,a⟩)) =
      auxiliary H (Tuples r F) (slot i (c a)) := by
    rw [sideBasis, OrthonormalBasis.reindex_apply, Equiv.symm_apply_apply,
      OrthonormalBasis.prod_apply]
    change auxiliary H (Tuples r F) (Pi.orthonormalBasis (fun _ : Fin r => c) ⟨i,a⟩) =
      auxiliary H (Tuples r F) (slot i (c a))
    rw [Pi.orthonormalBasis_apply]
    congr 1
    apply (WithLp.equiv 2 (Fin r → F)).injective
    funext t
    change (Pi.single i (c a) : Fin r → F) t = if t = i then c a else 0
    by_cases ht : t = i
    · subst t; simp
    · simp [ht]
  rw [← hb, chart, OrthonormalBasis.repr_self, sideIndex_right]


/-- The full fork coordinates concatenate the two already ordered side
charts. Both row restrictions are definitionally the appropriate side in
the installed graph, not a separately chosen chart. -/
def forkChart {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] {m n : ℕ}
    (b : OrthonormalBasis (Fin m) ℂ E) (c : OrthonormalBasis (Fin n) ℂ F) :=
  ((b.prod c).reindex finSumFinEquiv).repr

theorem forkChart_left {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] {m n : ℕ}
    (b : OrthonormalBasis (Fin m) ℂ E) (c : OrthonormalBasis (Fin n) ℂ F)
    (z : L2Pair E F) (i : Fin m) :
    forkChart b c z (Fin.castAdd n i) = b.repr z.fst i := by
  unfold forkChart
  rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
    OrthonormalBasis.reindex_apply, finSumFinEquiv_symm_apply_castAdd,
    OrthonormalBasis.prod_apply]
  change ⟪(WithLp.equiv 2 (E × F)).symm (b i,0), z⟫_ℂ = _
  simp [WithLp.prod_inner_apply]

theorem forkChart_right {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] {m n : ℕ}
    (b : OrthonormalBasis (Fin m) ℂ E) (c : OrthonormalBasis (Fin n) ℂ F)
    (z : L2Pair E F) (i : Fin n) :
    forkChart b c z (Fin.natAdd m i) = c.repr z.snd i := by
  unfold forkChart
  rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
    OrthonormalBasis.reindex_apply, finSumFinEquiv_symm_apply_natAdd,
    OrthonormalBasis.prod_apply]
  change ⟪(WithLp.equiv 2 (E × F)).symm (0,c i), z⟫_ℂ = _
  simp [WithLp.prod_inner_apply]

end Shifts.A2OrderedGraphChart

#print axioms Shifts.A2OrderedGraphChart.chart_primary_basis
#print axioms Shifts.A2OrderedGraphChart.chart_slot_basis

#print axioms Shifts.A2OrderedGraphChart.forkChart_left
#print axioms Shifts.A2OrderedGraphChart.forkChart_right
