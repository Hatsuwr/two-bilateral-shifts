import Shifts.A2ActualLeftPath

noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 200000
namespace Shifts.A2ActualRightPath
open A2ActualDiagonal A2InstalledDiagonal A2InvariantFamily A2ActualLeftPath
open A2OppositePrimary A2BalancedPath A2GraphPerturbation
open scoped InnerProductSpace BigOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {r : ℕ}

/-- The two actual tuple sides form an orthogonal Hilbert sum in the binary chart. -/
theorem tuple_pair_inner {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (s a : Tuples r F) (t b : Tuples r G) :
    let j := tupleMap (r := r) (primary F G)
    let k := tupleMap (r := r) (auxiliary F G)
    ⟪j s + k t, j a + k b⟫_ℂ = ⟪s,a⟫_ℂ + ⟪t,b⟫_ℂ := by
  dsimp only
  simp only [PiLp.inner_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [WithLp.prod_inner_apply]
  change ⟪s i+0,a i+0⟫_ℂ + ⟪0+t i,0+b i⟫_ℂ = ⟪s i,a i⟫_ℂ + ⟪t i,b i⟫_ℂ
  simp

theorem actual_right_projection (D E : Submodule ℂ (Tuples r H))
    (U : D →ₗ[ℂ] D) (V : E →ₗ[ℂ] E) (δ c : ℂ) (hc : ‖c‖ ^ 2 * (2:ℝ)=1)
    (e : E) (he : (e : Tuples r H) ∈ Dᗮ)
    [(graphFork D E U V δ)ᗮ.HasOrthogonalProjection] :
    let x := tupleMap (r := r) (balancedPrimary c hc).toLinearMap (e : Tuples r H)
    ‖x - ((graphFork D E U V δ)ᗮ.orthogonalProjection x : _)‖ ≤
      ‖c‖ * (Real.sqrt (r : ℝ) * (‖δ‖ * ‖V e‖)) := by
  let u := primaryIso (H := H) (Tuples r D)
  let v := primaryIso (H := H) (Tuples r E)
  let J := fun i : Fin r => (auxiliaryIso H (Tuples r D)).comp (slotIso i)
  let O := fun i : Fin r => (auxiliaryIso H (Tuples r E)).comp (slotIso i)
  let j := tupleIso (r := r) (primaryIso (H := Side H D r) (Side H E r))
  let k := tupleIso (r := r) (auxiliaryIso (Side H D r) (Side H E r))
  let a := primaryTuple u (e : Tuples r H)
  let b := primaryTuple v (e : Tuples r H)
  let z := graphSide E V δ e
  let P := graphFork D E U V δ
  have hJ (i : Fin r) (s : D) (w : H) : ⟪J i s,u w⟫_ℂ = 0 := by
    rw [WithLp.prod_inner_apply]
    change ⟪(0:H),w⟫_ℂ + ⟪slot i s,(0:Tuples r D)⟫_ℂ = 0
    simp
  have ha : a ∈ (LinearMap.range (graphSide D U δ))ᗮ := by
    apply primaryTuple_mem_orthogonal_graph D _ u J U δ hJ _ he
    rintro _ ⟨q,rfl⟩
    exact ⟨q, fun _ => rfl⟩
  have hz : z ∈ LinearMap.range (graphSide E V δ) := ⟨e,rfl⟩
  have hcand : balance j k c a z ∈ Pᗮ := by
    apply Submodule.smul_mem _ c
    apply (Submodule.mem_orthogonal _ _).2
    intro w hw
    change w ∈ (LinearMap.range (graphSide D U δ)).map j.toLinearMap ⊔
      (LinearMap.range (graphSide E V δ))ᗮ.map k.toLinearMap at hw
    obtain ⟨s,hs,t,ht,rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨s,hs,rfl⟩ := hs
    obtain ⟨t,ht,rfl⟩ := ht
    change ⟪j s + k t, j a + k z⟫_ℂ = 0
    have hsa : ⟪s,a⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).1 ha s hs
    have hzt : ⟪z,t⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).1 ht z hz
    have htz : ⟪t,z⟫_ℂ = 0 := by
      rw [← inner_conj_symm, hzt, map_zero]
    exact (tuple_pair_inner s a t z).trans (by rw [hsa,htz,add_zero])
  have hpath := projected_right_path Pᗮ j k c a b z hcand
  have hdist : ‖z-b‖ = Real.sqrt (Fintype.card (Fin r) : ℝ) * (‖δ‖ * ‖V e‖) := by
    apply graph_displacement_bound O (V e) δ b z
    intro i
    change (v (e.val i) + δ • O i (V e)) - v (e.val i) = _
    abel
  have hx : tupleMap (r := r) (balancedPrimary c hc).toLinearMap (e : Tuples r H) =
      balance j k c a b := by
    apply (WithLp.equiv 2 _).injective
    funext i
    apply (WithLp.equiv 2 _).injective
    apply Prod.ext
    · change u (c • e.val i) = c • (u (e.val i) + 0)
      simp [map_smul]
    · change v (c • e.val i) = c • (0 + v (e.val i))
      simp [map_smul]
  dsimp only
  rw [hx]
  simpa only [norm_sub_rev b z, hdist, Fintype.card_fin] using hpath

#print axioms tuple_pair_inner
#print axioms actual_right_projection
end Shifts.A2ActualRightPath
