import Shifts.B4CoefficientFibreBasis
import Shifts.PhaseB4TupleInterface
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

noncomputable section
namespace Shifts.B4CoefficientCandidate
open scoped InnerProductSpace BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {n s : ℕ}

abbrev HilbTuple (m : ℕ) := PiLp 2 (fun _ : Fin m => E)

def mixLinear (b : Fin s → Fin n → ℂ) :
    (Fin s → E) →ₗ[ℂ] (Fin n → E) where
  toFun := mix b
  map_add' x y := by
    funext i
    simp [mix, smul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext i
    simp only [mix, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm (b j i) c (x j)

def mixPi (b : Fin s → Fin n → ℂ) :
    HilbTuple (E := E) s →ₗ[ℂ] HilbTuple (E := E) n :=
  let es := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin s => E)
  let en := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => E)
  en.symm.toLinearEquiv.toLinearMap.comp ((mixLinear b).comp es.toLinearEquiv.toLinearMap)

theorem mixPi_apply (b : Fin s → Fin n → ℂ) (x : HilbTuple (E := E) s) (i : Fin n) :
    mixPi b x i = ∑ j, b j i • x j := rfl

theorem mixPi_inner (b : Fin s → Fin n → ℂ)
    (hG : ∀ j k, (∑ i, (starRingEnd ℂ) (b j i) * b k i) = if j = k then 1 else 0)
    (x y : HilbTuple (E := E) s) :
    ⟪mixPi b x, mixPi b y⟫_ℂ = ⟪x,y⟫_ℂ := by
  classical
  simp only [PiLp.inner_apply, mixPi_apply]
  let A (i : Fin n) (j k : Fin s) := ((starRingEnd ℂ) (b j i) * b k i) * ⟪x j, y k⟫_ℂ
  calc
    _ = ∑ i, ∑ j, ∑ k, A i j k := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [sum_inner]
      simp only [inner_smul_left, inner_sum, inner_smul_right, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro k hk
      dsimp [A]
      ring
    _ = ∑ j, ∑ i, ∑ k, A i j k := Finset.sum_comm
    _ = ∑ j, ∑ k, ∑ i, A i j k := by
      apply Finset.sum_congr rfl
      intro j hj
      exact Finset.sum_comm
    _ = ∑ j, ⟪x j,y j⟫_ℂ := by
      apply Finset.sum_congr rfl
      intro j hj
      have hf (k : Fin s) : (∑ i, A i j k) =
          (if j = k then 1 else 0) * ⟪x j,y k⟫_ℂ := by
        dsimp [A]
        rw [← Finset.sum_mul, hG]
      simp_rw [hf]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k hk hne
        simp [Ne.symm hne]
      · simp

def mixIsometry (b : Fin s → Fin n → ℂ)
    (hG : ∀ j k, (∑ i, (starRingEnd ℂ) (b j i) * b k i) = if j = k then 1 else 0) :
    HilbTuple (E := E) s →ₗᵢ[ℂ] HilbTuple (E := E) n :=
  (mixPi b).isometryOfInner (mixPi_inner b hG)

theorem mix_onto_of_reconstruct (D : Submodule ℂ (Fin n → E)) (e : E)
    (hD : ∀ C : E →L[ℂ] E, Preserves D C)
    (b : Fin s → Fin n → ℂ)
    (hb : ∀ (a : Fin n → ℂ), a ∈ coeffFibre D e → ∀ i,
      (∑ j, b j i * ∑ k, (starRingEnd ℂ) (b j k) * a k) = a i)
    (x : Fin n → E) (hx : x ∈ D) :
    ∃ u : Fin s → E, mix b u = x := by
  let u (j : Fin s) : E := ∑ k, (starRingEnd ℂ) (b j k) • x k
  refine ⟨u, ?_⟩
  funext i
  apply ext_inner_left ℂ
  intro y
  have h := hb (fun k => ⟪y, x k⟫_ℂ) (inner_mem D e hD hx y) i
  simpa only [mix, u, inner_sum, inner_smul_right] using h

end Shifts.B4CoefficientCandidate



noncomputable section
namespace Shifts.B4CoefficientCandidate
open scoped InnerProductSpace BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {n : ℕ}

def unPi (m : ℕ) : HilbTuple (E := E) m ≃ₗ[ℂ] (Fin m → E) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin m => E)).toLinearEquiv

theorem exists_const_isometry_exact_range
    (D : Submodule ℂ (Fin n → E)) {e : E}
    (he : ⟪e,e⟫_ℂ = 1) (hD : ∀ C : E →L[ℂ] E, Preserves D C) :
    ∃ (s : ℕ) (K : HilbTuple (E := E) s →ₗᵢ[ℂ] HilbTuple (E := E) n)
      (C : Matrix (Fin n) (Fin s) ℂ),
      (∀ f i, K f i = ∑ j, C i j • f j) ∧
      LinearMap.range K.toLinearMap = D.comap (unPi (E := E) n).toLinearMap := by
  let s := coeffBasisRank D e
  let b := coeffBasis D e
  have hb : ∀ j, b j ∈ coeffFibre D e := coeffBasis_mem D e
  have hG : ∀ j k, (∑ i, (starRingEnd ℂ) (b j i) * b k i) =
      if j = k then 1 else 0 := coeffBasis_orthonormal_sum D e
  have hR (a : Fin n → ℂ) (ha : a ∈ coeffFibre D e) (i : Fin n) :
      (∑ j, b j i * ∑ k, (starRingEnd ℂ) (b j k) * a k) = a i :=
    (coeffBasis_reconstruct D e ha i).symm
  let K := mixIsometry (E := E) b hG
  let C : Matrix (Fin n) (Fin s) ℂ := fun i j => b j i
  refine ⟨s, K, C, ?_, le_antisymm ?_ ?_⟩
  · intro f i
    exact mixPi_apply b f i
  · rintro x ⟨f, rfl⟩
    change mix b (unPi (E := E) s f) ∈ D
    exact mix_mem D he hD b hb (unPi (E := E) s f)
  · intro x hx
    change unPi (E := E) n x ∈ D at hx
    obtain ⟨u, hu⟩ := mix_onto_of_reconstruct D e hD b hR _ hx
    refine ⟨(unPi (E := E) s).symm u, ?_⟩
    apply (unPi (E := E) n).injective
    change mix b (unPi (E := E) s ((unPi (E := E) s).symm u)) =
      unPi (E := E) n x
    rw [LinearEquiv.apply_symm_apply, hu]

end Shifts.B4CoefficientCandidate


namespace Shifts
open scoped InnerProductSpace

theorem phaseB4TupleConstantRange_of_finite_coeffBase (n : ℕ) :
    PhaseB4TupleConstantRange n := by
  intro D hD
  have he : ⟪phaseConcreteFourierZero, phaseConcreteFourierZero⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K]
    rw [show ‖phaseConcreteFourierZero‖ = 1 from circleFourierUnitary_generator_norm]
    norm_num
  obtain ⟨s, K, C, hK, hr⟩ :=
    B4CoefficientCandidate.exists_const_isometry_exact_range D he hD
  exact ⟨s, K, C, hK, hr⟩

end Shifts
