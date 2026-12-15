import Shifts.B4CoefficientFibreBasics
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
namespace Shifts.B4CoefficientCandidate
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {n : ℕ}

def coeffFibreL2 (D : Submodule ℂ (Fin n → E)) (e : E) :
    Submodule ℂ (EuclideanSpace ℂ (Fin n)) :=
  (coeffFibre D e).comap (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).toLinearMap

def coeffBasisRank (D : Submodule ℂ (Fin n → E)) (e : E) : ℕ :=
  Module.finrank ℂ ↥(coeffFibreL2 D e)

def coeffBasisL2 (D : Submodule ℂ (Fin n → E)) (e : E) :
    OrthonormalBasis (Fin (coeffBasisRank D e)) ℂ ↥(coeffFibreL2 D e) :=
  stdOrthonormalBasis ℂ ↥(coeffFibreL2 D e)

def coeffBasis (D : Submodule ℂ (Fin n → E)) (e : E) :
    Fin (coeffBasisRank D e) → Fin n → ℂ :=
  fun j => WithLp.linearEquiv 2 ℂ (Fin n → ℂ) (coeffBasisL2 D e j : EuclideanSpace ℂ (Fin n))

theorem coeffBasis_mem (D : Submodule ℂ (Fin n → E)) (e : E)
    (j : Fin (coeffBasisRank D e)) :
    coeffBasis D e j ∈ coeffFibre D e :=
  (coeffBasisL2 D e j).2

theorem coeffBasis_orthonormal_sum (D : Submodule ℂ (Fin n → E)) (e : E)
    (j₁ j₂ : Fin (coeffBasisRank D e)) :
    ∑ k : Fin n, starRingEnd ℂ (coeffBasis D e j₁ k) * coeffBasis D e j₂ k =
      if j₁ = j₂ then 1 else 0 := by
  have h := orthonormal_iff_ite.mp (coeffBasisL2 D e).orthonormal j₁ j₂
  rw [Submodule.coe_inner, PiLp.inner_apply] at h
  simpa [coeffBasis, RCLike.inner_apply, mul_comm] using h

theorem coeffBasis_reconstruct (D : Submodule ℂ (Fin n → E)) (e : E)
    {a : Fin n → ℂ} (ha : a ∈ coeffFibre D e) (i : Fin n) :
    a i = ∑ j : Fin (coeffBasisRank D e),
      coeffBasis D e j i * ∑ k : Fin n, starRingEnd ℂ (coeffBasis D e j k) * a k := by
  let eL := WithLp.linearEquiv 2 ℂ (Fin n → ℂ)
  let v : ↥(coeffFibreL2 D e) := ⟨eL.symm a, by simpa [coeffFibreL2, eL] using ha⟩
  let J := eL.toLinearMap.comp (coeffFibreL2 D e).subtype
  have hrepr := congrFun (congrArg J ((coeffBasisL2 D e).sum_repr' v)) i
  have hinner (j : Fin (coeffBasisRank D e)) :
      ⟪coeffBasisL2 D e j, v⟫_ℂ =
        ∑ k : Fin n, starRingEnd ℂ (coeffBasis D e j k) * a k := by
    rw [Submodule.coe_inner, PiLp.inner_apply]
    simp [v, eL, coeffBasis, RCLike.inner_apply, mul_comm]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply] at hrepr
  have hEq :
      (∑ j : Fin (coeffBasisRank D e),
        coeffBasis D e j i * ∑ k : Fin n, starRingEnd ℂ (coeffBasis D e j k) * a k) = a i := by
    simpa [J, v, eL, coeffBasis, hinner, mul_comm] using hrepr
  exact hEq.symm

end Shifts.B4CoefficientCandidate
