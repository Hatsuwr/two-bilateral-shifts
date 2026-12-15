import Shifts.PhaseFrameFactors

noncomputable section

namespace Shifts
open Matrix
open scoped Matrix ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Order matters: each new stage is multiplied on the left. -/
def phaseLeftProduct {R : Type*} [Monoid R] (a : ℕ → R) : ℕ → R
  | 0 => 1
  | n+1 => a n * phaseLeftProduct a n

@[simp] theorem phaseLeftProduct_zero {R : Type*} [Monoid R] (a : ℕ → R) :
    phaseLeftProduct a 0 = 1 := rfl

@[simp] theorem phaseLeftProduct_succ {R : Type*} [Monoid R] (a : ℕ → R) (n : ℕ) :
    phaseLeftProduct a (n+1) = a n * phaseLeftProduct a n := rfl

theorem phaseLeftProduct_unitary (a : ℕ → PhaseFrameMatrix ι)
    (ha : ∀ n, PhaseDetOneUnitary (a n)) (n : ℕ) :
    PhaseDetOneUnitary (phaseLeftProduct a n) := by
  induction n with
  | zero => simp [PhaseDetOneUnitary]
  | succ n ih =>
    obtain ⟨hL,hR,hd⟩ := ha n
    obtain ⟨hPL,hPR,hPd⟩ := ih
    rw [phaseLeftProduct_succ]
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (a n),
        hL, one_mul, hPL]
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (phaseLeftProduct a n),
        hPR, one_mul, hR]
    · rw [Matrix.det_mul, hd, hPd, one_mul]

theorem phaseLeftProduct_cancel_tail (a b : ℕ → PhaseFrameMatrix ι)
    (ha : ∀ n, (a n)ᴴ * a n = 1) {k n : ℕ} (hkn : k ≤ n)
    (htail : ∀ j ≥ k, a j = b j) :
    (phaseLeftProduct a n)ᴴ * phaseLeftProduct b n =
      (phaseLeftProduct a k)ᴴ * phaseLeftProduct b k := by
  induction n, hkn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [phaseLeftProduct_succ, phaseLeftProduct_succ, ← htail n hn, Matrix.conjTranspose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc (a n)ᴴ, ha, one_mul, ih]

namespace PhaseFrameFactors
variable {δ : ℕ → ℝ} (F : PhaseFrameFactors ι δ)

/-- Length n, normalized finite frame. -/
def Θ (n : ℕ) (x : UnitAddCircle) : PhaseFrameMatrix ι :=
  phaseLeftProduct (fun j => F.H j x) n

/-- Length n, unnormalized matrix Laurent product. -/
def P (n : ℕ) (x : UnitAddCircle) : PhaseFrameMatrix ι :=
  phaseLeftProduct (fun j => F.B j x) n

theorem Θ_unitary (n : ℕ) (x : UnitAddCircle) : PhaseDetOneUnitary (F.Θ n x) :=
  phaseLeftProduct_unitary _ (fun j => F.H_unitary j x) n

theorem P_unitary (n : ℕ) (x : UnitAddCircle) : PhaseDetOneUnitary (F.P n x) :=
  phaseLeftProduct_unitary _ (fun j => F.B_unitary j x) n

theorem Θ_eq_scaled_P (n : ℕ) (x : UnitAddCircle) :
    F.Θ n x = conj (∏ j ∈ Finset.range n, F.φ j x) • F.P n x := by
  induction n with
  | zero => simp [Θ, P]
  | succ n ih =>
    change F.H n x * F.Θ n x = _ • (F.B n x * F.P n x)
    rw [ih, H, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Finset.prod_range_succ, map_mul, mul_comm (conj (F.φ n x))]

theorem Θ_tail_pair {k n : ℕ} (hkn : k+1 ≤ n) (x : UnitAddCircle) :
    (F.Θ n x)ᴴ * F.Θ n (haarRotate (phaseStageAngle (phaseFrameRank ι) k) x) =
      (F.Θ (k+1) x)ᴴ * F.Θ (k+1) (haarRotate (phaseStageAngle (phaseFrameRank ι) k) x) :=
  phaseLeftProduct_cancel_tail _ _ (fun j => (F.H_unitary j x).1) hkn
    (fun j hj => (F.H_later_invariant (by omega : k < j) x).symm)

theorem φ_prod_norm (n : ℕ) (x : UnitAddCircle) :
    ‖∏ j ∈ Finset.range n, F.φ j x‖ = 1 := by
  simp [norm_prod, F.φ_norm]

theorem φ_prod_eq_phaseStepProduct (k : ℕ) (x : UnitAddCircle) :
    (∏ j ∈ Finset.range (k+1), F.φ j x) =
      (phaseStepProduct (phaseFrameRank ι) (concretePhaseRoot (phaseFrameRank ι))
        (concretePhaseRoot_pow (Nat.succ_ne_zero _)) k x : ℂ) := by
  unfold phaseStepProduct
  exact (map_prod Circle.coeHom _ _).symm

/-- The cancellation identity already holds exactly at every finite length
past the stage. Passing it to a measurable limit is a separate step. -/
theorem Θ_finite_cocycle {k n : ℕ} (hkn : k+1 ≤ n) (x : UnitAddCircle) :
    concretePhaseRatio (phaseFrameRank ι) (concretePhaseRoot (phaseFrameRank ι))
      (concretePhaseRoot_pow (Nat.succ_ne_zero _)) k x •
      ((F.Θ n x)ᴴ * F.Θ n (haarRotate (phaseStageAngle (phaseFrameRank ι) k) x)) =
    (F.P (k+1) x)ᴴ * F.P (k+1) (haarRotate (phaseStageAngle (phaseFrameRank ι) k) x) := by
  let y := haarRotate (phaseStageAngle (phaseFrameRank ι) k) x
  rw [F.Θ_tail_pair hkn x]
  change _ • ((F.Θ (k+1) x)ᴴ * F.Θ (k+1) y) = (F.P (k+1) x)ᴴ * F.P (k+1) y
  rw [concretePhaseRatio_eq_real, F.Θ_eq_scaled_P, F.Θ_eq_scaled_P,
    F.φ_prod_eq_phaseStepProduct, F.φ_prod_eq_phaseStepProduct]
  let u : ℂ := phaseStepProduct (phaseFrameRank ι) (concretePhaseRoot (phaseFrameRank ι))
    (concretePhaseRoot_pow (Nat.succ_ne_zero _)) k x
  let v : ℂ := phaseStepProduct (phaseFrameRank ι) (concretePhaseRoot (phaseFrameRank ι))
    (concretePhaseRoot_pow (Nat.succ_ne_zero _)) k y
  change (conj u * v) • ((conj u • F.P (k+1) x)ᴴ * (conj v • F.P (k+1) y)) = _
  rw [Matrix.conjTranspose_smul, Complex.star_def, starRingEnd_self_apply,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
  have hu : conj u * u = 1 := by simp [Complex.conj_mul', show ‖u‖ = 1 from Circle.norm_coe _]
  have hv : v * conj v = 1 := by simp [Complex.mul_conj', show ‖v‖ = 1 from Circle.norm_coe _]
  have hsum : conj u * v * u * conj v = 1 := by
    rw [show conj u * v * u * conj v = (conj u * u) * (v * conj v) by ring, hu, hv, one_mul]
  rw [hsum, one_smul]

end PhaseFrameFactors
end Shifts
