import Shifts.A2InstalledPath
import Shifts.A2ActualSuccessorImages

noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 200000
namespace Shifts.A2ActualLeftPath
open A2ActualDiagonal A2InstalledDiagonal A2InvariantFamily A2InstalledPath
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {r : ℕ}

def primaryIso (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] :
    H →ₗᵢ[ℂ] L2Pair H F where
  toLinearMap := primary H F
  norm_map' x := WithLp.norm_equiv_symm_fst 2 H F x

def auxiliaryIso (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] :
    F →ₗᵢ[ℂ] L2Pair E F where
  toLinearMap := auxiliary E F
  norm_map' x := WithLp.norm_equiv_symm_snd 2 E F x

def slotIso {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] (i : Fin r) :
    G →ₗᵢ[ℂ] Tuples r G where
  toLinearMap := slot i
  norm_map' x := by
    change ‖(WithLp.equiv 2 (Fin r → G)).symm (fun j => if j=i then x else 0)‖ = ‖x‖
    have he : (fun j : Fin r => if j=i then x else 0) = Pi.single i x := by
      funext j
      by_cases h : j=i
      · subst j; simp
      · simp [h,Pi.single_eq_of_ne h]
    rw [he]
    exact PiLp.norm_equiv_symm_single 2 (fun _ : Fin r => G) i x

def tupleIso {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] (f : F →ₗᵢ[ℂ] G) :
    Tuples r F →ₗᵢ[ℂ] Tuples r G where
  toLinearMap := tupleMap f.toLinearMap
  norm_map' x := by
    have h : ‖tupleMap (r := r) f.toLinearMap x‖^2 = ‖x‖^2 := by
      rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_congr rfl fun i _ => by change ‖f (x i)‖^2 = ‖x i‖^2; rw [f.norm_map]
    nlinarith [norm_nonneg (tupleMap (r := r) f.toLinearMap x), norm_nonneg x]

theorem actual_left_projection (D E : Submodule ℂ (Tuples r H))
    (U : D →ₗ[ℂ] D) (V : E →ₗ[ℂ] E) (δ c : ℂ) (hc : ‖c‖ ^ 2 * (2:ℝ)=1)
    (d : D) (hd : (d : Tuples r H) ∈ Eᗮ)
    [(graphFork D E U V δ).HasOrthogonalProjection] :
    let x := tupleMap (r := r) (balancedPrimary c hc).toLinearMap (d : Tuples r H)
    ‖x - ((graphFork D E U V δ).orthogonalProjection x : _)‖ ≤
      ‖c‖ * (Real.sqrt (r : ℝ) * (‖δ‖ * ‖U d‖)) := by
  let u := primaryIso (H := H) (Tuples r D)
  let v := primaryIso (H := H) (Tuples r E)
  let J := fun i : Fin r => (auxiliaryIso H (Tuples r D)).comp (slotIso i)
  let O := fun i : Fin r => (auxiliaryIso H (Tuples r E)).comp (slotIso i)
  let j := tupleIso (r := r) (primaryIso (H := Side H D r) (Side H E r))
  let k := tupleIso (r := r) (auxiliaryIso (Side H D r) (Side H E r))
  let P := graphFork D E U V δ
  have ho (i : Fin r) (a : E) (b : H) : ⟪O i a,v b⟫_ℂ = 0 := by
    rw [WithLp.prod_inner_apply]
    change ⟪(0:H),b⟫_ℂ + ⟪slot i a,(0:Tuples r E)⟫_ℂ = 0
    simp
  have hp := installed_left_path D E u v J O U V j k c δ d hd ho P rfl
  have hx : tupleMap (r := r) (balancedPrimary c hc).toLinearMap (d : Tuples r H) =
      A2BalancedPath.balance j k c
        (A2OppositePrimary.primaryTuple u (d : Tuples r H))
        (A2OppositePrimary.primaryTuple v (d : Tuples r H)) := by
    apply (WithLp.equiv 2 _).injective
    funext i
    apply (WithLp.equiv 2 _).injective
    apply Prod.ext
    · change u (c • d.val i) = c • (u (d.val i) + 0)
      simp [map_smul]
    · change v (c • d.val i) = c • (0 + v (d.val i))
      simp [map_smul]
  dsimp only
  rw [hx]
  simpa only [Fintype.card_fin] using hp

#print axioms tupleIso
#print axioms actual_left_projection
end Shifts.A2ActualLeftPath
