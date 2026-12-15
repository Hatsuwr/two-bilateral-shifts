import Shifts.A2ActualDiagonal
import Shifts.A2ConcreteGraph

noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 2000000
namespace Shifts.A2InstalledDiagonal
open Shifts.A2InvariantFamily Shifts.A2RestrictedShrink Shifts.A2AuxiliaryOrder Shifts.A2ActualDiagonal
open Shifts.A2ConcreteGraph Shifts.A2GraphOrthogonal
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {r : ℕ}


def primary (H F : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup F] [NormedSpace ℂ F] : H →ₗ[ℂ] L2Pair H F where
  toFun x := (WithLp.equiv 2 (H × F)).symm (x, 0)
  map_add' x y := by
    apply (WithLp.equiv 2 _).injective
    exact Prod.ext rfl (by simp)
  map_smul' a x := by
    apply (WithLp.equiv 2 _).injective
    exact Prod.ext rfl (by simp)

def auxiliary (H F : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup F] [NormedSpace ℂ F] : F →ₗ[ℂ] L2Pair H F where
  toFun x := (WithLp.equiv 2 (H × F)).symm (0, x)
  map_add' x y := by
    apply (WithLp.equiv 2 _).injective
    exact Prod.ext (by simp) rfl
  map_smul' a x := by
    apply (WithLp.equiv 2 _).injective
    exact Prod.ext (by simp) rfl

def slot {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (i : Fin r) :
    F →ₗ[ℂ] Tuples r F where
  toFun x := (WithLp.equiv 2 (Fin r → F)).symm (fun j => if j = i then x else 0)
  map_add' x y := by
    apply (WithLp.equiv 2 _).injective
    funext j
    by_cases h : j = i <;> simp [h]
  map_smul' c x := by
    apply (WithLp.equiv 2 _).injective
    funext j
    by_cases h : j = i <;> simp [h]

theorem tupleAction_slot {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (B : F →L[ℂ] F) (i : Fin r) (x : F) :
    tupleAction r B (slot i x) = slot i (B x) := by
  apply (WithLp.equiv 2 _).injective
  funext j
  change B (if j = i then x else 0) = if j = i then B x else 0
  by_cases h : j = i <;> simp [h]

abbrev Side (H D : Type*) [NormedAddCommGroup D] (r : ℕ) := L2Pair H (Tuples r D)

def graphSide (D : Submodule ℂ (Tuples r H)) (U : D →ₗ[ℂ] D) (δ : ℂ) :
    D →ₗ[ℂ] Tuples r (Side H D r) :=
  installedGraph D (primary H (Tuples r D))
    (fun i => (auxiliary H (Tuples r D)).comp (slot i)) U δ

def minusSide (D : Submodule ℂ (Tuples r H)) (U Ui : D →L[ℂ] D) (A : H →L[ℂ] H)
    (hA : ∀ x ∈ D, tupleAction r A x ∈ D) :
    Side H D r →L[ℂ] Side H D r :=
  diagPair A (tupleAction r (minusAux D U Ui A hA))

def plusSide (D : Submodule ℂ (Tuples r H)) [CompleteSpace D]
    (U Ui : D →L[ℂ] D) (A : H →L[ℂ] H)
    (hA : ∀ x ∈ D, tupleAction r A.adjoint x ∈ D) :
    Side H D r →L[ℂ] Side H D r :=
  diagPair A (tupleAction r (plusAux D U Ui A hA))

/-- The actual left diagonal of (5), in the binary Hilbert sum carrier,
preserves its installed graph. -/
theorem minusSide_installedGraph
    (D : Submodule ℂ (Tuples r H)) (U Ui : D →L[ℂ] D)
    (hUi : U * Ui = 1) (hIu : Ui * U = 1)
    (A : H →L[ℂ] H) (hA : ∀ x ∈ D, tupleAction r A x ∈ D) (δ : ℂ) :
    ∀ z ∈ LinearMap.range (graphSide D U.toLinearMap δ),
      tupleAction r (minusSide D U Ui A hA) z ∈ LinearMap.range (graphSide D U.toLinearMap δ) := by
  let T := restrictOp D (tupleAction r A) hA
  let W := graphEquivOfInverses U Ui hUi hIu
  apply installedGraph_invariant D (primary H (Tuples r D))
    (fun i => (auxiliary H (Tuples r D)).comp (slot i)) W δ
    A.toLinearMap T.toLinearMap (minusSide D U Ui A hA).toLinearMap
    (tupleAction r (minusSide D U Ui A hA)).toLinearMap
  · intro x i
    rfl
  · intro d i
    rfl
  · intro x
    change (WithLp.equiv 2 (H × Tuples r D)).symm
      (A x, tupleAction r (minusAux D U Ui A hA) 0) =
      (WithLp.equiv 2 (H × Tuples r D)).symm (A x, 0)
    rw [map_zero]
  · intro i g
    change (WithLp.equiv 2 (H × Tuples r D)).symm
      (A 0, tupleAction r (minusAux D U Ui A hA) (slot i g)) =
      (WithLp.equiv 2 (H × Tuples r D)).symm (0, slot i (U (T (Ui g))))
    rw [map_zero, tupleAction_slot]
    rfl

/-- The plus block is constructed by taking the opposite adjoint. -/
theorem plusSide_adjoint_eq_minusSide
    (D : Submodule ℂ (Tuples r H)) [CompleteSpace D]
    [CompleteSpace (Tuples r D)] [CompleteSpace (Side H D r)] (U Ui : D →L[ℂ] D)
    (A : H →L[ℂ] H) (hA : ∀ x ∈ D, tupleAction r A.adjoint x ∈ D) :
    (plusSide D U Ui A hA).adjoint = minusSide D U Ui A.adjoint hA := by
  unfold plusSide minusSide plusAux minusAux
  rw [diagPair_adjoint, tupleAction_adjoint, ContinuousLinearMap.adjoint_adjoint]

theorem plusSide_preserves_graph_complement
    (D : Submodule ℂ (Tuples r H)) [CompleteSpace D]
    [CompleteSpace (Tuples r D)] [CompleteSpace (Side H D r)]
    [CompleteSpace (Tuples r (Side H D r))] (U Ui : D →L[ℂ] D)
    (hUi : U * Ui = 1) (hIu : Ui * U = 1)
    (A : H →L[ℂ] H) (hA : ∀ x ∈ D, tupleAction r A.adjoint x ∈ D) (δ : ℂ) :
    ∀ z ∈ (LinearMap.range (graphSide D U.toLinearMap δ))ᗮ,
      tupleAction r (plusSide D U Ui A hA) z ∈
        (LinearMap.range (graphSide D U.toLinearMap δ))ᗮ := by
  apply preserves_orthogonal_of_adjoint_preserves
  rw [tupleAction_adjoint, plusSide_adjoint_eq_minusSide]
  exact minusSide_installedGraph D U Ui hUi hIu A.adjoint hA δ


def installedForkDiag
    (D E : Submodule ℂ (Tuples r H)) [CompleteSpace E]
    (U Ui : D →L[ℂ] D) (V Vi : E →L[ℂ] E)
    (A B : H →L[ℂ] H)
    (hA : ∀ x ∈ D, tupleAction r A x ∈ D)
    (hB : ∀ x ∈ E, tupleAction r B.adjoint x ∈ E) :
    ForkSpace H (Tuples r D) (Tuples r E) →L[ℂ] ForkSpace H (Tuples r D) (Tuples r E) :=
  forkDiag A B (tupleAction r (minusAux D U Ui A hA)) (tupleAction r (plusAux E V Vi B hB))

/-- Independent side inputs have the old unit-ball bound; deviation from
the two pure-primary copies is controlled by the auxiliary shrink alone. -/
theorem installedForkDiag_norm_and_error
    (D E : Submodule ℂ (Tuples r H)) [CompleteSpace E]
    (U Ui : D →L[ℂ] D) (V Vi : E →L[ℂ] E)
    (A B : H →L[ℂ] H)
    (hA : ∀ x ∈ D, tupleAction r A x ∈ D)
    (hB : ∀ x ∈ E, tupleAction r B.adjoint x ∈ E)
    (γ : ℝ) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hU : ‖minusAux D U Ui A hA‖ ≤ γ * ‖A‖)
    (hV : ‖plusAux E V Vi B hB‖ ≤ γ * ‖B‖) :
    ‖installedForkDiag D E U Ui V Vi A B hA hB‖ ≤ max ‖A‖ ‖B‖ ∧
    ‖installedForkDiag D E U Ui V Vi A B hA hB -
      forkDiag A B (0 : Tuples r D →L[ℂ] Tuples r D) (0 : Tuples r E →L[ℂ] Tuples r E)‖ ≤
      γ * max ‖A‖ ‖B‖ := by
  let M := max ‖A‖ ‖B‖
  have hM : 0 ≤ M := (norm_nonneg A).trans (le_max_left _ _)
  have ha : ‖tupleAction r (minusAux D U Ui A hA)‖ ≤ γ * M :=
    (tupleAction_norm_le r (minusAux D U Ui A hA)).trans
    (hU.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hγ))
  have hb : ‖tupleAction r (plusAux E V Vi B hB)‖ ≤ γ * M :=
    (tupleAction_norm_le r (plusAux E V Vi B hB)).trans
    (hV.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hγ))
  have hγM : γ * M ≤ M := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hγ1 hM
  exact ⟨forkDiag_norm_le A B _ _ M hM (le_max_left _ _) (le_max_right _ _)
      (ha.trans hγM) (hb.trans hγM),
    forkDiag_primary_error A B _ _ (γ*M) (mul_nonneg hγ hM) ha hb⟩

/-- Since each side homomorphism has the correct order, the zero-cross
diagonal lifts multiply with their independent left and right inputs. -/
theorem installedForkDiag_mul
    (D E : Submodule ℂ (Tuples r H)) [CompleteSpace E]
    (U Ui : D →L[ℂ] D) (V Vi : E →L[ℂ] E) (hU : Ui*U = 1) (hV : Vi*V = 1)
    (A B A' B' : H →L[ℂ] H)
    (hA : ∀ x ∈ D, tupleAction r A x ∈ D)
    (hB : ∀ x ∈ E, tupleAction r B.adjoint x ∈ E)
    (hA' : ∀ x ∈ D, tupleAction r A' x ∈ D)
    (hB' : ∀ x ∈ E, tupleAction r B'.adjoint x ∈ E)
    (hAA' : ∀ x ∈ D, tupleAction r (A*A') x ∈ D)
    (hBB' : ∀ x ∈ E, tupleAction r (B*B').adjoint x ∈ E) :
    installedForkDiag D E U Ui V Vi A B hA hB *
      installedForkDiag D E U Ui V Vi A' B' hA' hB' =
    installedForkDiag D E U Ui V Vi (A*A') (B*B') hAA' hBB' := by
  unfold installedForkDiag
  rw [forkDiag_mul, minusAux_mul D U Ui hU A A' hA hA' hAA',
    plusAux_mul E V Vi hV B B' hB hB' hBB']
  rfl

/-- Equal inputs act on the balanced old primary copy by A and by A*
for the adjoint, and have exactly the old operator norm. -/
theorem installedForkDiag_equal_reduces
    (D E : Submodule ℂ (Tuples r H)) [CompleteSpace D] [CompleteSpace E]
    [CompleteSpace (Tuples r D)] [CompleteSpace (Tuples r E)]
    [CompleteSpace (Side H D r)] [CompleteSpace (Side H E r)]
    [CompleteSpace (ForkSpace H (Tuples r D) (Tuples r E))]
    (U Ui : D →L[ℂ] D) (V Vi : E →L[ℂ] E)
    (A : H →L[ℂ] H)
    (hA : ∀ x ∈ D, tupleAction r A x ∈ D)
    (hB : ∀ x ∈ E, tupleAction r A.adjoint x ∈ E)
    (hU : ‖minusAux D U Ui A hA‖ ≤ ‖A‖)
    (hV : ‖plusAux E V Vi A hB‖ ≤ ‖A‖)
    (c : ℂ) (hc : ‖c‖ ^ 2 * (2 : ℝ) = 1) :
    let T := installedForkDiag D E U Ui V Vi A A hA hB
    ‖T‖ = ‖A‖ ∧ ∀ x : H,
      T (balancedPrimary c hc x) = balancedPrimary c hc (A x) ∧
      T.adjoint (balancedPrimary c hc x) = balancedPrimary c hc (A.adjoint x) := by
  intro T
  exact ⟨forkDiag_equal_norm A _ _ c hc
      ((tupleAction_norm_le _ _).trans hU) ((tupleAction_norm_le _ _).trans hV),
    fun x => ⟨forkDiag_equal_intertwines A _ _ c hc x,
      forkDiag_equal_adjoint_intertwines A _ _ c hc x⟩⟩


/-- Apply a linear side inclusion on each tuple coordinate. -/
def tupleMap {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] (f : F →ₗ[ℂ] G) :
    Tuples r F →ₗ[ℂ] Tuples r G where
  toFun x := (WithLp.equiv 2 (Fin r → G)).symm (fun i => f (x i))
  map_add' x y := by
    apply (WithLp.equiv 2 _).injective
    funext i
    exact f.map_add (x i) (y i)
  map_smul' a x := by
    apply (WithLp.equiv 2 _).injective
    funext i
    exact f.map_smul a (x i)

def graphFork (D E : Submodule ℂ (Tuples r H)) (U : D →ₗ[ℂ] D) (V : E →ₗ[ℂ] E) (δ : ℂ) :
    Submodule ℂ (Tuples r (ForkSpace H (Tuples r D) (Tuples r E))) :=
  (LinearMap.range (graphSide D U δ)).map (tupleMap (primary (Side H D r) (Side H E r))) ⊔
    (LinearMap.range (graphSide E V δ))ᗮ.map (tupleMap (auxiliary (Side H D r) (Side H E r)))

/-- Independent diagonal inputs preserve the *actual* two-graph successor
subspace. The auxiliary scaling and norm of the diagonal are handled by
the independent lift theorems above. -/
theorem installedForkDiag_preserves
    (D E : Submodule ℂ (Tuples r H)) [CompleteSpace E]
    [CompleteSpace (Tuples r E)] [CompleteSpace (Side H E r)]
    [CompleteSpace (Tuples r (Side H E r))]
    (U Ui : D →L[ℂ] D) (V Vi : E →L[ℂ] E)
    (hUi : U*Ui = 1) (hIu : Ui*U = 1) (hVi : V*Vi = 1) (hIv : Vi*V = 1)
    (A B : H →L[ℂ] H)
    (hA : ∀ x ∈ D, tupleAction r A x ∈ D)
    (hB : ∀ x ∈ E, tupleAction r B.adjoint x ∈ E) (δ : ℂ) :
    ∀ z ∈ graphFork D E U.toLinearMap V.toLinearMap δ,
      tupleAction r (installedForkDiag D E U Ui V Vi A B hA hB) z ∈
        graphFork D E U.toLinearMap V.toLinearMap δ := by
  intro z hz
  let j := tupleMap (r := r) (primary (Side H D r) (Side H E r))
  let k := tupleMap (r := r) (auxiliary (Side H D r) (Side H E r))
  let L := LinearMap.range (graphSide D U.toLinearMap δ)
  let R := (LinearMap.range (graphSide E V.toLinearMap δ))ᗮ
  change z ∈ L.map j ⊔ R.map k at hz
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨x,hx,rfl⟩ := ha
  obtain ⟨y,hy,rfl⟩ := hb
  let AL := minusSide D U Ui A hA
  let AR := plusSide E V Vi B hB
  have hact :
      tupleAction r (installedForkDiag D E U Ui V Vi A B hA hB) (j x + k y) =
        j (tupleAction r AL x) + k (tupleAction r AR y) := by
    apply (WithLp.equiv 2 _).injective
    funext i
    apply (WithLp.equiv 2 _).injective
    change (AL (x i + 0), AR (0 + y i)) =
      (AL (x i) + 0, 0 + AR (y i))
    simp
  rw [hact]
  exact Submodule.mem_sup.mpr ⟨_, ⟨_, minusSide_installedGraph D U Ui hUi hIu A hA δ _ hx, rfl⟩,
    _, ⟨_, plusSide_preserves_graph_complement E V Vi hVi hIv B hB δ _ hy, rfl⟩, rfl⟩

end Shifts.A2InstalledDiagonal

#print axioms Shifts.A2InstalledDiagonal.tupleAction_slot
#print axioms Shifts.A2InstalledDiagonal.minusSide_installedGraph
#print axioms Shifts.A2InstalledDiagonal.plusSide_adjoint_eq_minusSide
#print axioms Shifts.A2InstalledDiagonal.plusSide_preserves_graph_complement

#print axioms Shifts.A2InstalledDiagonal.installedForkDiag_norm_and_error
#print axioms Shifts.A2InstalledDiagonal.installedForkDiag_mul
#print axioms Shifts.A2InstalledDiagonal.installedForkDiag_equal_reduces

#print axioms Shifts.A2InstalledDiagonal.installedForkDiag_preserves
