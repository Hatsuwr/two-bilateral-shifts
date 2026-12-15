import FiniteCrossA1Coordinates
import Mathlib.Topology.Algebra.Module.FiniteDimension

namespace NousphereA1

open scoped InnerProductSpace

abbrev RectOp (m n : ℕ) :=
  EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m)

noncomputable def rectFlat (m n : ℕ) :
    Matrix (Fin m) (Fin n) ℂ ≃ₗ[ℂ] ((Fin m × Fin n) → ℂ) where
  toFun := fun A ij => A ij.1 ij.2
  invFun := fun f i j => f (i,j)
  left_inv := fun _ => rfl
  right_inv := by
    intro f
    funext ij
    rcases ij with ⟨i,j⟩
    rfl
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

noncomputable def rectHSEquiv (m n : ℕ) :
    Matrix (Fin m) (Fin n) ℂ ≃ₗ[ℂ] RectHS m n :=
  (rectFlat m n).trans
    (EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin m × Fin n)).symm.toLinearEquiv

noncomputable def rectOpEquiv (m n : ℕ) :
    Matrix (Fin m) (Fin n) ℂ ≃ₗ[ℂ] RectOp m n :=
  Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap

noncomputable def rectOpToHS (m n : ℕ) : RectOp m n ≃ₗ[ℂ] RectHS m n :=
  (rectOpEquiv m n).symm.trans (rectHSEquiv m n)

noncomputable def crossOperatorSpace {m n : ℕ} (G : Submodule ℂ (RectHS m n)) :
    Submodule ℂ (RectOp m n) :=
  Gᗮ.comap (rectOpToHS m n).toLinearMap

noncomputable def crossOperatorLift {m n : ℕ} (G : Submodule ℂ (RectHS m n)) :
    crossOperatorSpace G →ₗ[ℂ] RectHS m n :=
  (rectOpToHS m n).toLinearMap.comp (crossOperatorSpace G).subtype

theorem range_crossOperatorLift {m n : ℕ} (G : Submodule ℂ (RectHS m n)) :
    LinearMap.range (crossOperatorLift G) = Gᗮ := by
  ext x
  constructor
  · rintro ⟨w,rfl⟩
    exact w.property
  · intro hx
    obtain ⟨w,rfl⟩ := (rectOpToHS m n).surjective x
    exact ⟨⟨w,hx⟩,rfl⟩

end NousphereA1
#print axioms NousphereA1.range_crossOperatorLift
