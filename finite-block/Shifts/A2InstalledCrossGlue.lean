import Shifts.A2InstalledDiagonal
import Shifts.A2MixedForkClosure

noncomputable section
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
namespace Shifts.A2InstalledCrossGlue
open A2InvariantFamily A2ActualDiagonal A2InstalledDiagonal A2MixedForkClosure
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {r : ℕ}

def CrossCondition (D E : Submodule ℂ (Tuples r H))
    (U : D →ₗ[ℂ] D) (V : E →ₗ[ℂ] E) (δ : ℂ)
    (X : Side H D r →L[ℂ] Side H E r) : Prop :=
  ∀ z ∈ LinearMap.range (graphSide D U δ),
    tupleMap X.toLinearMap z ∈ (LinearMap.range (graphSide E V δ))ᗮ

/-- The exact graph used for the diagonal is preserved after adding any
cross entry with the corresponding graph annihilation condition. -/
theorem mixed_preserves_actual_fork (D E : Submodule ℂ (Tuples r H))
    (U : D →ₗ[ℂ] D) (V : E →ₗ[ℂ] E) (δ : ℂ)
    (L : Side H D r →L[ℂ] Side H D r) (R : Side H E r →L[ℂ] Side H E r)
    (X : Side H D r →L[ℂ] Side H E r)
    (hL : ∀ z ∈ LinearMap.range (graphSide D U δ),
      tupleAction r L z ∈ LinearMap.range (graphSide D U δ))
    (hR : ∀ z ∈ (LinearMap.range (graphSide E V δ))ᗮ,
      tupleAction r R z ∈ (LinearMap.range (graphSide E V δ))ᗮ)
    (hX : CrossCondition D E U V δ X) :
    ∀ z ∈ graphFork D E U V δ,
      tupleAction r (mixed L X R) z ∈ graphFork D E U V δ := by
  intro z hz
  let j := tupleMap (r := r) (primary (Side H D r) (Side H E r))
  let k := tupleMap (r := r) (auxiliary (Side H D r) (Side H E r))
  let P := LinearMap.range (graphSide D U δ)
  let Q := (LinearMap.range (graphSide E V δ))ᗮ
  change z ∈ P.map j ⊔ Q.map k at hz
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨x,hx,rfl⟩ := ha
  obtain ⟨y,hy,rfl⟩ := hb
  have hact :
      tupleAction r (mixed L X R) (j x + k y) =
        j (tupleAction r L x) + k (tupleMap X.toLinearMap x + tupleAction r R y) := by
    apply (WithLp.equiv 2 _).injective
    funext i
    apply (WithLp.equiv 2 _).injective
    apply Prod.ext
    · change (mixed L X R ((j x + k y) i)).fst = L (x i) + 0
      rw [mixed_fst]
      change L (x i + 0) = L (x i) + 0
      simp
    · change (mixed L X R ((j x + k y) i)).snd = 0 + (X (x i) + R (y i))
      rw [mixed_snd]
      change X (x i + 0) + R (0 + y i) = 0 + (X (x i) + R (y i))
      simp
  rw [hact]
  exact Submodule.mem_sup.mpr ⟨_, ⟨_, hL x hx, rfl⟩,
    _, ⟨_, Q.add_mem (hX x hx) (hR y hy), rfl⟩, rfl⟩

theorem cross_add_comp (D E : Submodule ℂ (Tuples r H))
    (U : D →ₗ[ℂ] D) (V : E →ₗ[ℂ] E) (δ : ℂ)
    (L : Side H D r →L[ℂ] Side H D r) (R : Side H E r →L[ℂ] Side H E r)
    (X Y : Side H D r →L[ℂ] Side H E r)
    (hL : ∀ z ∈ LinearMap.range (graphSide D U δ),
      tupleAction r L z ∈ LinearMap.range (graphSide D U δ))
    (hR : ∀ z ∈ (LinearMap.range (graphSide E V δ))ᗮ,
      tupleAction r R z ∈ (LinearMap.range (graphSide E V δ))ᗮ)
    (hX : CrossCondition D E U V δ X) (hY : CrossCondition D E U V δ Y) :
    CrossCondition D E U V δ (X.comp L + R.comp Y) := by
  intro z hz
  have q₁ := hX _ (hL z hz)
  have q₂ := hR _ (hY z hz)
  have heq : tupleMap (X.comp L + R.comp Y).toLinearMap z =
      tupleMap X.toLinearMap (tupleAction r L z) +
        tupleAction r R (tupleMap Y.toLinearMap z) := by
    apply (WithLp.equiv 2 _).injective
    funext i
    rfl
  rw [heq]
  exact Submodule.add_mem _ q₁ q₂

theorem actual_mixed_preserves
    (D E : Submodule ℂ (Tuples r H)) [CompleteSpace E]
    [CompleteSpace (Tuples r E)] [CompleteSpace (Side H E r)]
    [CompleteSpace (Tuples r (Side H E r))]
    (U Ui : D →L[ℂ] D) (V Vi : E →L[ℂ] E)
    (hUi : U*Ui = 1) (hIu : Ui*U = 1) (hVi : V*Vi = 1) (hIv : Vi*V = 1)
    (A B : H →L[ℂ] H)
    (hA : ∀ x ∈ D, tupleAction r A x ∈ D)
    (hB : ∀ x ∈ E, tupleAction r B.adjoint x ∈ E) (δ : ℂ)
    (X : Side H D r →L[ℂ] Side H E r)
    (hX : CrossCondition D E U.toLinearMap V.toLinearMap δ X) :
    ∀ z ∈ graphFork D E U.toLinearMap V.toLinearMap δ,
      tupleAction r (mixed (minusSide D U Ui A hA) X (plusSide E V Vi B hB)) z ∈
        graphFork D E U.toLinearMap V.toLinearMap δ :=
  mixed_preserves_actual_fork D E U.toLinearMap V.toLinearMap δ _ _
    X (minusSide_installedGraph D U Ui hUi hIu A hA δ)
    (plusSide_preserves_graph_complement E V Vi hVi hIv B hB δ) hX

#print axioms actual_mixed_preserves
#print axioms mixed_preserves_actual_fork
#print axioms cross_add_comp
end Shifts.A2InstalledCrossGlue
