import Shifts.A2HilbertTowerCarrier
import Shifts.A2ActualDiagonal
import Mathlib.Algebra.BigOperators.Fin

noncomputable section
namespace Shifts.A2StageSnoc
open Shifts.A2HilbertTowerCarrier Shifts.A2ActualDiagonal

variable (V : ℕ → Type*) [∀ n, NormedAddCommGroup (V n)] [∀ n, InnerProductSpace ℂ (V n)]

def snocFun (n : ℕ) (z : L2Pair (StageK V n) (V (n+1))) : StageK V (n+1) :=
  (WithLp.equiv 2 _).symm (Fin.lastCases z.snd (fun i : Fin (n+1) => z.fst i))

@[simp] theorem snocFun_prefix (n : ℕ) (z : L2Pair (StageK V n) (V (n+1))) (i : Fin (n+1)) :
    snocFun V n z i.castSucc = z.fst i := by simp [snocFun]

@[simp] theorem snocFun_last (n : ℕ) (z : L2Pair (StageK V n) (V (n+1))) :
    snocFun V n z (Fin.last (n+1)) = z.snd := by simp [snocFun]

def snocIso (n : ℕ) : L2Pair (StageK V n) (V (n+1)) →ₗᵢ[ℂ] StageK V (n+1) where
  toLinearMap :=
    { toFun := snocFun V n
      map_add' := by
        intro x y
        apply (WithLp.equiv 2 _).injective
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [snocFun]
      map_smul' := by
        intro c x
        apply (WithLp.equiv 2 _).injective
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [snocFun] }
  norm_map' z := by
    have hs : ‖snocFun V n z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, Fin.sum_univ_castSucc,
        PiLp.norm_sq_eq_of_L2]
      simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs

theorem snoc_surjective (n : ℕ) : Function.Surjective (snocIso V n) := by
  intro z
  let w : StageK V n := (WithLp.equiv 2 _).symm (fun i => z i.castSucc)
  refine ⟨(WithLp.equiv 2 _).symm (w,z (Fin.last (n+1))),?_⟩
  change snocFun V n _ = z
  apply (WithLp.equiv 2 _).injective
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [snocFun,w]

def snoc (n : ℕ) : L2Pair (StageK V n) (V (n+1)) ≃ₗᵢ[ℂ] StageK V (n+1) :=
  LinearIsometryEquiv.ofSurjective _ (snoc_surjective V n)

variable [∀ n, CompleteSpace (V n)]

theorem snoc_old (n : ℕ) (x : StageK V n) :
    snoc V n ((WithLp.equiv 2 _).symm (x,0)) = stepEmbed V n x := by
  apply (WithLp.equiv 2 _).injective
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change snocFun V n ((WithLp.equiv 2 _).symm (x,0)) (Fin.last (n+1)) =
      (if h : n+1 < n+1 then x ⟨n+1,h⟩ else 0)
    simp
  · change snocFun V n ((WithLp.equiv 2 _).symm (x,0)) j.castSucc =
      (if h : j.val < n+1 then x ⟨j.val,h⟩ else 0)
    simp [j.isLt]

end Shifts.A2StageSnoc

#print axioms Shifts.A2StageSnoc.snocIso
#print axioms Shifts.A2StageSnoc.snoc
#print axioms Shifts.A2StageSnoc.snoc_old
