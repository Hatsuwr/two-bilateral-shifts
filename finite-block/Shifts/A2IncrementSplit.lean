import Shifts.A2ActualDiagonal

noncomputable section
namespace Shifts.A2IncrementSplit
open Shifts.A2ActualDiagonal
open scoped InnerProductSpace

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

abbrev Inc (J : E →ₗᵢ[ℂ] H) := (LinearMap.range J.toLinearMap)ᗮ

/-- Split a genuinely embedded stage into its old coordinate and its
orthogonal increment. The isometry is onto when the old range is complete. -/
def splitMap (J : E →ₗᵢ[ℂ] H) : L2Pair E (Inc J) →ₗᵢ[ℂ] H where
  toLinearMap := (J.toLinearMap.coprod (Inc J).subtype).comp (WithLp.linearEquiv 2 ℂ _).toLinearMap
  norm_map' z := by
    change ‖J z.fst + (z.snd : H)‖ = ‖z‖
    have ho : ⟪J z.fst, (z.snd : H)⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).mp z.snd.property _ ⟨z.fst,rfl⟩
    have hs : ‖J z.fst + (z.snd : H)‖^2 = ‖z‖^2 := by
      have hp : ‖J z.fst + (z.snd : H)‖ ^ 2 =
          ‖J z.fst‖ ^ 2 + ‖(z.snd : H)‖ ^ 2 := by
        simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
      rw [hp, WithLp.prod_norm_sq_eq_of_L2, J.norm_map]
      rfl
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs

theorem split_surjective (J : E →ₗᵢ[ℂ] H) [(LinearMap.range J.toLinearMap).HasOrthogonalProjection] :
    Function.Surjective (splitMap J) := by
  intro x
  let P := (LinearMap.range J.toLinearMap)
  obtain ⟨y,hy⟩ : ∃ y, J y = (P.orthogonalProjection x : H) :=
    (P.orthogonalProjection x).property
  let v : Inc J := ⟨x - P.orthogonalProjection x, P.sub_orthogonalProjection_mem_orthogonal x⟩
  refine ⟨(WithLp.equiv 2 _).symm (y,v),?_⟩
  change J y + (x - (P.orthogonalProjection x : H)) = x
  rw [hy]
  abel

def split (J : E →ₗᵢ[ℂ] H) [(LinearMap.range J.toLinearMap).HasOrthogonalProjection] :
    L2Pair E (Inc J) ≃ₗᵢ[ℂ] H := LinearIsometryEquiv.ofSurjective _ (split_surjective J)

theorem split_old (J : E →ₗᵢ[ℂ] H) [(LinearMap.range J.toLinearMap).HasOrthogonalProjection] (x : E) :
    split J ((WithLp.equiv 2 _).symm (x,0)) = J x := by
  change J x + ((0 : Inc J) : H) = J x
  rw [Submodule.coe_zero, add_zero]

end Shifts.A2IncrementSplit

#print axioms Shifts.A2IncrementSplit.splitMap
#print axioms Shifts.A2IncrementSplit.split
#print axioms Shifts.A2IncrementSplit.split_old
