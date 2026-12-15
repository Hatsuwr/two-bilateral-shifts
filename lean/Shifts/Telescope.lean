import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Polynomial.Roots

/-!
# The determinant around a finite orbit

The scalar formula for the determinant gives a monomial after multiplication
around an orbit. The monomial's coefficient is independent of the base point.
All hypotheses here are pointwise, so no choice of values on null sets is needed.
-/

noncomputable section
open Finset
open scoped ComplexConjugate

namespace Shifts

/-- A coboundary has trivial product along any closed orbit. -/
theorem coboundary_product {q : ℕ} {ω : ℂ} (hω : ω ^ q = 1)
    (u : ℂ → ℂ) (y : ℂ) (hu : ∀ i < q, ‖u (ω ^ i * y)‖ = 1) :
    ∏ i ∈ range q, (conj (u (ω ^ i * y)) * u (ω * (ω ^ i * y))) = 1 := by
  let a := fun i : ℕ => u (ω ^ i * y)
  have hshift : (∏ i ∈ range q, u (ω * (ω ^ i * y))) = ∏ i ∈ range q, a i := by
    simp only [← mul_assoc, ← pow_succ', a]
    cases q with
    | zero => simp
    | succ q =>
      rw [prod_range_succ, prod_range_succ' (fun i => u (ω ^ i * y)), hω, pow_zero]
  rw [prod_mul_distrib, hshift, ← prod_mul_distrib]
  refine prod_eq_one ?_
  intro i hi
  unfold a
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu i (mem_range.mp hi),
    one_pow, Complex.ofReal_one]

/-- The phase remaining after both coboundaries telescope. -/
def orbitPhase (q d : ℕ) (ζ ω : ℂ) : ℂ := ζ ^ q * ∏ i ∈ range q, (ω ^ i) ^ d

theorem norm_orbitPhase {q : ℕ} (hq : 0 < q) (d : ℕ) {ζ ω : ℂ}
    (hζ : ‖ζ‖ = 1) (hω : ω ^ q = 1) : ‖orbitPhase q d ζ ω‖ = 1 := by
  have hw : ‖ω‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg ω) hq.ne').mp (by
    rw [← norm_pow, hω, norm_one])
  simp [orbitPhase, norm_mul, norm_prod, norm_pow, hζ, hw]

/-- The determinant product used in the stability argument. The factor C
may be any function with trivial product over this orbit. -/
theorem determinant_orbit_product {q : ℕ} (d s : ℕ) {ζ ω : ℂ} (hω : ω ^ q = 1)
    (C u G : ℂ → ℂ) (y : ℂ)
    (hu : ∀ i < q, ‖u (ω ^ i * y)‖ = 1)
    (hC : ∏ i ∈ range q, C (ω ^ i * y) = 1)
    (hG : ∀ i < q, let z := ω ^ i * y
      G z = ζ * z ^ d * C z ^ s * conj (u z) * u (ω * z)) :
    ∏ i ∈ range q, G (ω ^ i * y) = orbitPhase q d ζ ω * y ^ (d * q) := by
  calc
    _ = ∏ i ∈ range q, ((ζ * ((ω ^ i) ^ d * y ^ d) * C (ω ^ i * y) ^ s) *
        (conj (u (ω ^ i * y)) * u (ω * (ω ^ i * y)))) := by
      refine prod_congr rfl ?_
      intro i hi
      have h := hG i (mem_range.mp hi)
      dsimp only at h
      rw [h, mul_pow, mul_assoc (ζ * _ * _)]
    _ = _ := by
      rw [prod_mul_distrib, coboundary_product hω u y hu, mul_one,
        prod_mul_distrib, prod_pow, hC, one_pow, mul_one, prod_mul_distrib,
        prod_mul_distrib, prod_const, prod_const, card_range, ← pow_mul, ← mul_assoc]
      rfl

/-- The phase C obtained by taking the product on a fiber of z ↦ z^h. -/
def fiberPhase (h : ℕ) (ω : ℂ) (ψ : ℂ → ℂ) (y : ℂ) : ℂ :=
  ∏ z ∈ Polynomial.nthRootsFinset h y, (conj (ψ z) * ψ (ω * z))

/-- Rotating the h-th roots by ω^i carries the fiber at y bijectively
to the fiber at (ω^h)^i y. Interchanging the two products then gives
one closed coboundary product for each root of the starting point. -/
theorem fiberPhase_product {q h : ℕ} (hq : 0 < q) (hh : 0 < h)
    {ω : ℂ} (hω : ω ^ q = 1) (ψ : ℂ → ℂ) (y : ℂ)
    (hψ : ∀ z : ℂ, z ^ h = y → ∀ i < q, ‖ψ (ω ^ i * z)‖ = 1) :
    ∏ i ∈ range q, fiberPhase h ω ψ ((ω ^ h) ^ i * y) = 1 := by
  have hw : ω ≠ 0 := by
    intro he
    rw [he, zero_pow hq.ne'] at hω
    exact zero_ne_one hω
  calc
    _ = ∏ i ∈ range q, ∏ z ∈ Polynomial.nthRootsFinset h y,
        (conj (ψ (ω ^ i * z)) * ψ (ω * (ω ^ i * z))) := by
      refine prod_congr rfl ?_
      intro i _
      symm
      unfold fiberPhase
      have he : (ω ^ i) ^ h = (ω ^ h) ^ i := (pow_mul ω i h).symm.trans (pow_mul' ω i h)
      refine prod_bij (fun z _ => ω ^ i * z) ?_ ?_ ?_ (fun z _ => rfl)
      · intro z hz
        rw [Polynomial.mem_nthRootsFinset hh, mul_pow, he,
          (Polynomial.mem_nthRootsFinset hh _).mp hz]
      · intro a _ b _ hab
        exact mul_left_cancel₀ (pow_ne_zero i hw) hab
      · intro b hb
        refine ⟨(ω ^ i)⁻¹ * b, ?_, mul_inv_cancel_left₀ (pow_ne_zero i hw) b⟩
        rw [Polynomial.mem_nthRootsFinset hh, mul_pow, inv_pow, he,
          (Polynomial.mem_nthRootsFinset hh _).mp hb,
          inv_mul_cancel_left₀ (pow_ne_zero i (pow_ne_zero h hw))]
    _ = _ := by
      rw [prod_comm]
      refine prod_eq_one ?_
      intro z hz
      exact coboundary_product hω ψ z (hψ z ((Polynomial.mem_nthRootsFinset hh _).mp hz))

/-- A single phase β works at every point satisfying the scalar determinant
formula and the unimodularity hypotheses along the lifted orbit. -/
theorem lifted_determinant_orbit {q h : ℕ} (hq : 0 < q) (hh : 0 < h) (d s : ℕ)
    {ζ ω : ℂ} (hζ : ‖ζ‖ = 1) (hω : ω ^ q = 1) (ψ u G : ℂ → ℂ) :
    ∃ β : ℂ, ‖β‖ = 1 ∧ ∀ y : ℂ,
      (∀ z : ℂ, z ^ h = y → ∀ i < q, ‖ψ (ω ^ i * z)‖ = 1) →
      (∀ i < q, ‖u ((ω ^ h) ^ i * y)‖ = 1) →
      (∀ i < q, let z := (ω ^ h) ^ i * y
        G z = ζ * z ^ d * fiberPhase h ω ψ z ^ s * conj (u z) * u (ω ^ h * z)) →
      ∏ i ∈ range q, G ((ω ^ h) ^ i * y) = β * y ^ (d * q) := by
  have hw : (ω ^ h) ^ q = 1 := by rw [← pow_mul, pow_mul', hω, one_pow]
  refine ⟨orbitPhase q d ζ (ω ^ h), norm_orbitPhase hq d hζ hw, ?_⟩
  intro y hψ hu hG
  exact determinant_orbit_product d s hw (fiberPhase h ω ψ) u G y hu
    (fiberPhase_product hq hh hω ψ y hψ) hG

end Shifts
