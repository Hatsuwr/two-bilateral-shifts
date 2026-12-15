import Shifts.A2IncrementSplit
import Shifts.A2StageSnoc

noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 140000
namespace Shifts.A2AmbientCoordinates
open Shifts.A2HilbertTowerCarrier Shifts.A2IncrementSplit Shifts.A2StageSnoc Shifts.A2ActualDiagonal

section Pair
variable {E F Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]

def pairMap (e : E ≃ₗᵢ[ℂ] F) : L2Pair E Z →ₗᵢ[ℂ] L2Pair F Z where
  toLinearMap :=
    { toFun := fun x => (WithLp.equiv 2 _).symm (e x.fst,x.snd)
      map_add' := by
        intro x y
        apply (WithLp.equiv 2 _).injective
        exact Prod.ext (e.map_add _ _) rfl
      map_smul' := by
        intro a x
        apply (WithLp.equiv 2 _).injective
        exact Prod.ext (e.map_smul _ _) rfl }
  norm_map' z := by
    have h : ‖(WithLp.equiv 2 (F × Z)).symm (e z.fst,z.snd)‖^2 = ‖z‖^2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
      exact congrArg (fun t : ℝ => t ^ 2 + ‖z.snd‖^2) (e.norm_map z.fst)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

def pairIso (e : E ≃ₗᵢ[ℂ] F) : L2Pair E Z ≃ₗᵢ[ℂ] L2Pair F Z :=
  LinearIsometryEquiv.ofSurjective (pairMap e) (by
    intro z
    refine ⟨(WithLp.equiv 2 _).symm (e.symm z.fst,z.snd),?_⟩
    apply (WithLp.equiv 2 _).injective
    exact Prod.ext (e.apply_symm_apply _) rfl)

theorem pairIso_old (e : E ≃ₗᵢ[ℂ] F) (x : E) :
    pairIso (Z := Z) e ((WithLp.equiv 2 _).symm (x,0)) =
      (WithLp.equiv 2 _).symm (e x,0) := rfl
end Pair

universe u
variable {K : ℕ → Type u} [∀ n, NormedAddCommGroup (K n)] [∀ n, InnerProductSpace ℂ (K n)]
  [∀ n, FiniteDimensional ℂ (K n)] [∀ n, CompleteSpace (K n)] (J : ∀ n, K n →ₗᵢ[ℂ] K (n+1))

def V : ℕ → Type u
  | 0 => K 0
  | n+1 => Inc (J n)

instance (n : ℕ) : NormedAddCommGroup (V J n) := by
  cases n <;> unfold V <;> infer_instance

instance (n : ℕ) : InnerProductSpace ℂ (V J n) := by
  cases n <;> unfold V <;> infer_instance

instance (n : ℕ) : FiniteDimensional ℂ (V J n) := by
  cases n <;> unfold V <;> infer_instance

instance (n : ℕ) : CompleteSpace (V J n) := FiniteDimensional.complete ℂ _

private def firstFun (x : K 0) : StageK (V J) 0 :=
  (WithLp.equiv 2 (∀ i : Fin 1, V J i.val)).symm
    (Fin.cases x (fun i : Fin 0 => Fin.elim0 i))

private def firstMap : K 0 →ₗᵢ[ℂ] StageK (V J) 0 where
  toLinearMap :=
    { toFun := firstFun J
      map_add' := by
        intro x y
        apply (WithLp.equiv 2 _).injective
        funext i
        rw [Fin.eq_zero i]
        rfl
      map_smul' := by
        intro a x
        apply (WithLp.equiv 2 _).injective
        funext i
        rw [Fin.eq_zero i]
        rfl }
  norm_map' x := by
    have h : ‖firstFun J x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
      rfl
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

private def first : K 0 ≃ₗᵢ[ℂ] StageK (V J) 0 :=
  LinearIsometryEquiv.ofSurjective (firstMap J) (by
    intro z
    refine ⟨z 0,?_⟩
    apply (WithLp.equiv 2 _).injective
    funext i
    rw [Fin.eq_zero i]
    rfl)

def coord : ∀ n, K n ≃ₗᵢ[ℂ] StageK (V J) n
  | 0 => first J
  | n+1 =>
    letI : CompleteSpace (LinearMap.range (J n).toLinearMap) := FiniteDimensional.complete ℂ _
    (split (J n)).symm.trans ((pairIso (coord n)).trans (snoc (V J) n))

theorem coord_step (n : ℕ) (x : K n) :
    coord J (n+1) (J n x) = stepEmbed (V J) n (coord J n x) := by
  letI : CompleteSpace (LinearMap.range (J n).toLinearMap) := FiniteDimensional.complete ℂ _
  rw [← split_old (J n) x]
  change snoc (V J) n (pairIso (coord J n)
    ((split (J n)).symm (split (J n) ((WithLp.equiv 2 _).symm (x,0))))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  exact (congrArg (fun w : L2Pair (StageK (V J) n) (V J (n+1)) => snoc (V J) n w)
    (pairIso_old (Z := Inc (J n)) (coord J n) x)).trans (snoc_old (V J) n _)

def ambient (n : ℕ) : K n →ₗᵢ[ℂ] TowerH (V J) :=
  (stageEmbed (V J) n).comp (coord J n).toLinearIsometry

theorem ambient_step (n : ℕ) (x : K n) :
    ambient J (n+1) (J n x) = ambient J n x := by
  change stageEmbed (V J) (n+1) (coord J (n+1) (J n x)) = _
  rw [coord_step, stageEmbed_comp_stepEmbed]
  rfl

theorem ambient_ranges (n : ℕ) :
    LinearMap.range (ambient J n).toLinearMap = LinearMap.range (stageEmbed (V J) n).toLinearMap := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨coord J n y,rfl⟩
  · rintro ⟨y,rfl⟩
    refine ⟨(coord J n).symm y,?_⟩
    change stageEmbed (V J) n (coord J n ((coord J n).symm y)) = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl

end Shifts.A2AmbientCoordinates

#print axioms Shifts.A2AmbientCoordinates.coord
#print axioms Shifts.A2AmbientCoordinates.coord_step
#print axioms Shifts.A2AmbientCoordinates.ambient_step
#print axioms Shifts.A2AmbientCoordinates.ambient_ranges
