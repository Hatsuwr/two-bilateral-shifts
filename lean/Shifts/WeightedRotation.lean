import Shifts.Telescope
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Pointwise weighted rotation
This is an algebraic identity on all functions. The descent to the
measure-theoretic L² operator is a separate statement.
-/

noncomputable section

open Finset
open scoped ComplexConjugate

namespace Shifts

/-- Weighted composition by a rotation, as an endomorphism of the pointwise
complex vector space of functions. -/
def pointwiseWeightedRotation (ω : ℂ) (w : ℂ → ℂ) :
    Module.End ℂ (ℂ → ℂ) where
  toFun f := fun z => w z * f (ω * z)
  map_add' f g := by
    funext z
    change w z * (f (ω * z) + g (ω * z)) =
      w z * f (ω * z) + w z * g (ω * z)
    exact mul_add _ _ _
  map_smul' a f := by
    funext z
    change w z * (a * f (ω * z)) = a * (w z * f (ω * z))
    exact mul_left_comm _ _ _

/-- The n-fold operator is a finite product of weights followed by the
n-fold rotation; no root-of-unity or measurability input is needed. -/
theorem pointwiseWeightedRotation_pow_apply (ω : ℂ) (w f : ℂ → ℂ)
    (n : ℕ) (z : ℂ) :
    ((pointwiseWeightedRotation ω w) ^ n) f z =
       (∏ i ∈ range n, w (ω ^ i * z)) * f (ω ^ n * z) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
      rw [pow_succ']
      change w z * (((pointwiseWeightedRotation ω w) ^ n) f (ω * z)) = _
      rw [ih]
      have hs (i : ℕ) : ω ^ i * (ω * z) = ω ^ (i + 1) * z := by
        rw [pow_succ, mul_assoc]
      simp only [hs]
      rw [Finset.prod_range_succ' (fun i => w (ω ^ i * z))]
      simp only [pow_zero, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm]

/-- Weight used for the circular realization of the scalar shift. -/
def circleCoboundaryWeight (ω : ℂ) (m : ℕ) (Ψ : ℂ → ℂ) (z : ℂ) : ℂ :=
  z ^ m * conj (Ψ z) * Ψ (ω * z)

/-- The qth power is a multiplication operator on functions. Its scalar phase
is the already defined `orbitPhase`, independent of the base point. -/
theorem pointwiseCircleRotation_pow_period {q : ℕ} {ω : ℂ} (hω : ω ^ q = 1)
    (m : ℕ) (Ψ f : ℂ → ℂ) (z : ℂ) (hu : ∀ i < q, ‖Ψ (ω ^ i * z)‖ = 1) :
    ((pointwiseWeightedRotation ω (circleCoboundaryWeight ω m Ψ)) ^ q) f z =
      (orbitPhase q m 1 ω * z ^ (m * q)) * f z := by
  rw [pointwiseWeightedRotation_pow_apply, hω, one_mul]
  congr 1
  apply determinant_orbit_product m 0 (ζ := (1 : ℂ)) hω
    (fun _ => 1) Ψ (circleCoboundaryWeight ω m Ψ) z hu
  · simp
  · intro i hi
    simp [circleCoboundaryWeight, mul_assoc]

/-- The rotation phase expressed as the triangular-exponent monomial. -/
theorem orbitPhase_eq_triangular (q m : ℕ) (ω : ℂ) :
    orbitPhase q m 1 ω = ω ^ (m * (q * (q - 1) / 2)) := by
  rw [orbitPhase, one_pow, one_mul]
  simp only [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, ← Finset.sum_mul, Finset.sum_range_id]
  rw [Nat.mul_comm (q * (q - 1) / 2) m]

end Shifts
