import Shifts.Threshold
import Shifts.Multiplicity
import Shifts.Estimates

/-! Dense, controlled inputs on every reducing subspace. The seminorm used
for recovery is the norm of evaluation on the shift commutant at a fixed
Fourier vector. This gives an intrinsic analogue of the norm from bounded
functions to square integrable functions. -/

noncomputable section
namespace Shifts
open scoped InnerProductSpace
open Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {S : E ≃ₗᵢ[ℂ] E} {e : E} {n : ℕ}

/-- The bounded operators commuting with the shift. -/
def shiftCommutant (S : E ≃ₗᵢ[ℂ] E) : Submodule ℂ (E →L[ℂ] E) where
  carrier := {B | ∀ z, B (S z) = S (B z)}
  zero_mem' := fun z => (map_zero S).symm
  add_mem' := by
    intro A B hA hB z
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply, hA z, hB z, map_add]
  smul_mem' := by
    intro c A hA z
    rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, hA z, map_smul]

/-- Evaluate a multiplier on the generator. -/
def multiplierEval (S : E ≃ₗᵢ[ℂ] E) (e : E) : shiftCommutant S →L[ℂ] E :=
  (ContinuousLinearMap.apply ℂ E e).comp (shiftCommutant S).subtypeL

private def restrictionSeminorm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (V : F →L[ℂ] E) : Seminorm ℂ (E →L[ℂ] E) where
  toFun A := ‖A.comp V‖
  map_zero' := by simp
  add_le' A B := norm_add_le (A.comp V) (B.comp V)
  neg' A := norm_neg (A.comp V)
  smul' c A := norm_smul c (A.comp V)

/-- Operator norm on the image of the unit ball of the shift commutant. -/
def multiplierSeminorm (S : E ≃ₗᵢ[ℂ] E) (e : E) : Seminorm ℂ (E →L[ℂ] E) :=
  restrictionSeminorm (multiplierEval S e)

theorem multiplier_bound (S : E ≃ₗᵢ[ℂ] E) (e : E) (A : E →L[ℂ] E)
    (B : shiftCommutant S) :
    ‖A (B.val e)‖ ≤ multiplierSeminorm S e A * ‖B‖ :=
  (A.comp (multiplierEval S e)).le_opNorm B

theorem multiplier_le (S : E ≃ₗᵢ[ℂ] E) (e : E) (A : E →L[ℂ] E)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ B : shiftCommutant S, ‖A (B.val e)‖ ≤ c * ‖B‖) :
    multiplierSeminorm S e A ≤ c :=
  (A.comp (multiplierEval S e)).opNorm_le_bound hc h

theorem multiplier_left_bound (S : E ≃ₗᵢ[ℂ] E) (e : E) (L A : E →L[ℂ] E) :
    multiplierSeminorm S e (L * A) ≤ ‖L‖ * multiplierSeminorm S e A :=
  L.opNorm_comp_le (A.comp (multiplierEval S e))

theorem multiplier_left_isometry (S : E ≃ₗᵢ[ℂ] E) (e : E)
    (U : E ≃ₗᵢ[ℂ] E) (A : E →L[ℂ] E) :
    multiplierSeminorm S e (op U * A) = multiplierSeminorm S e A := by
  have h (B : shiftCommutant S) : ‖(op U * A) (B.val e)‖ = ‖A (B.val e)‖ := U.norm_map _
  apply le_antisymm
  · exact multiplier_le S e _ (apply_nonneg _ _) fun B => (h B).trans_le (multiplier_bound S e A B)
  · exact multiplier_le S e _ (apply_nonneg _ _) fun B =>
      (h B).symm.trans_le (multiplier_bound S e (op U * A) B)

theorem multiplier_right_bound (S : E ≃ₗᵢ[ℂ] E) (e : E)
    (U : E ≃ₗᵢ[ℂ] E) (hu : ∀ z, U (S z) = S (U z)) (A : E →L[ℂ] E) :
    multiplierSeminorm S e (A * op U) ≤ multiplierSeminorm S e A := by
  apply multiplier_le S e _ (apply_nonneg _ _)
  intro B
  let B' : shiftCommutant S := ⟨op U * B.val, fun z => by
    change U (B.val (S z)) = S (U (B.val z))
    rw [B.property z, hu]⟩
  have h : ‖B'‖ ≤ ‖B‖ := by
    apply B'.val.opNorm_le_bound (norm_nonneg _)
    intro v
    change ‖U (B.val v)‖ ≤ _
    rw [U.norm_map]
    exact B.val.le_opNorm v
  exact (multiplier_bound S e A B').trans (mul_le_mul_of_nonneg_left h (apply_nonneg _ _))

theorem multiplier_right_shift (S : E ≃ₗᵢ[ℂ] E) (e : E) (A : E →L[ℂ] E) :
    multiplierSeminorm S e (A * op S) = multiplierSeminorm S e A := by
  refine le_antisymm (multiplier_right_bound S e S (fun _ => rfl) A) ?_
  have h : (A * op S) * op S.symm = A := by
    ext z
    change A (S (S.symm z)) = A z
    rw [S.apply_symm_apply]
  have h' := multiplier_right_bound S e S.symm (fun z => by simp) (A * op S)
  rwa [h] at h'

/-- Fourier partial sums converge after projection. Each coordinate of
each projected sum is itself the evaluation of a multiplier. -/
theorem multiplier_dense [CompleteSpace E] (he : FourierGenerator S e)
    (M : Submodule ℂ (Fin n → E)) (hc : IsClosed (M : Set (Fin n → E)))
    (hs : Preserves M (op S)) (hb : Preserves M (op S.symm))
    (q : E → Prop) (hq : ∀ B : shiftCommutant S, q (B.val e)) :
    (M : Set (Fin n → E)) ⊆ closure {x : Fin n → E | x ∈ M ∧ ∀ i, q (x i)} := by
  let F := PiLp.continuousLinearEquiv (p := 2) (𝕜 := ℂ) (β := fun _ : Fin n => E)
  let D := M.comap F.toLinearEquiv.toLinearMap
  letI : CompleteSpace (PiLp 2 (fun _ : Fin n => E)) :=
    inferInstanceAs (CompleteSpace (Fin n → E))
  have hdc : IsClosed (D : Set (PiLp 2 (fun _ : Fin n => E))) := hc.preimage F.continuous
  letI : CompleteSpace D := hdc.completeSpace_coe
  let P := F.toContinuousLinearMap.comp
    (D.subtypeL.comp (D.orthogonalProjection.comp F.symm.toContinuousLinearMap))
  have hp (v : Fin n → E) : P (fun i => S (v i)) = fun i => S (P v i) := by
    exact congrArg F (projection_commutes_unitary (ampShift S n) D
      (fun z hz => hs (F z) hz) (fun z hz => hb (F z) hz) (F.symm v))
  intro x hx
  have hfix : P x = x :=
    congrArg F ((Submodule.orthogonalProjection_eq_self_iff
      (K := D) (v := F.symm x)).2 hx)
  let C (t : Finset ℤ) (i : Fin n) : E →L[ℂ] E :=
    ∑ k ∈ t, ⟪(S ^ k) e, x i⟫_ℂ • op (S ^ k)
  have hC (t : Finset ℤ) (i : Fin n) : C t i ∈ shiftCommutant S := by
    apply (shiftCommutant S).sum_mem
    intro k _
    apply (shiftCommutant S).smul_mem
    intro z
    change (S ^ k * S) z = (S * S ^ k) z
    exact congrArg (fun U : E ≃ₗᵢ[ℂ] E => U z) (Commute.refl S |>.zpow_left k).eq
  let V (t : Finset ℤ) := ContinuousLinearMap.pi (C t)
  have hlim : Tendsto (fun t => V t e) atTop (𝓝 x) := by
    apply tendsto_pi_nhds.mpr
    intro i
    change Tendsto (fun t => C t i e) atTop (𝓝 (x i))
    simp only [C, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
    exact he (x i)
  have hlim' := (P.continuous.tendsto x).comp hlim
  rw [hfix] at hlim'
  apply isClosed_closure.mem_of_tendsto hlim'
  refine Eventually.of_forall fun t => subset_closure ⟨?_, ?_⟩
  · exact (D.orthogonalProjection (F.symm (V t e))).property
  · intro i
    let B := (ContinuousLinearMap.proj (φ := fun _ : Fin n => E) i).comp (P.comp (V t))
    have hB : B ∈ shiftCommutant S := by
      intro z
      change P (V t (S z)) i = S (P (V t z) i)
      have hV : V t (S z) = fun j => S (V t z j) := funext fun j => hC t j z
      rw [hV, hp]
    exact hq ⟨B, hB⟩

/-- A Bessel bound for the integer translates of a single vector. -/
def BesselInput (S : E ≃ₗᵢ[ℂ] E) (x : E) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ (v : E) (t : Finset ℤ),
    ∑ k ∈ t, ‖⟪(S ^ k) x, v⟫_ℂ‖ ^ 2 ≤ c * ‖v‖ ^ 2

theorem multiplier_bessel [CompleteSpace E] (he : FourierGenerator S e)
    (B : shiftCommutant S) : BesselInput S (B.val e) := by
  let A := ContinuousLinearMap.adjoint B.val
  refine ⟨‖A‖ ^ 2, sq_nonneg _, fun v t => ?_⟩
  have hs := he.parseval (A v)
  have h := hs.summable.sum_le_tsum t (fun _ _ => sq_nonneg _)
  rw [hs.tsum_eq] at h
  have hh (k : ℤ) : ⟪(S ^ k) (B.val e), v⟫_ℂ = ⟪(S ^ k) e, A v⟫_ℂ := by
    rw [← commute_integer (B := B.val) (S := S) B.property]
    exact (ContinuousLinearMap.adjoint_inner_right B.val _ _).symm
  simp only [hh]
  apply h.trans
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm v) _

theorem bessel_dense [CompleteSpace E] (he : FourierGenerator S e)
    (M : Submodule ℂ (Fin n → E)) (hc : IsClosed (M : Set (Fin n → E)))
    (hs : Preserves M (op S)) (hb : Preserves M (op S.symm)) :
    (M : Set (Fin n → E)) ⊆ closure {x : Fin n → E | x ∈ M ∧ ∀ i, BesselInput S (x i)} :=
  multiplier_dense he M hc hs hb _ (multiplier_bessel he)

theorem controlled_dense [CompleteSpace E] (he : FourierGenerator S e)
    (M : Submodule ℂ (Fin n → E)) (hc : IsClosed (M : Set (Fin n → E)))
    (hs : Preserves M (op S)) (hb : Preserves M (op S.symm)) :
    (M : Set (Fin n → E)) ⊆ closure {x : Fin n → E | x ∈ M ∧
      ∀ i, ControlledInput (multiplierSeminorm S e) (x i)} := by
  apply multiplier_dense he M hc hs hb
  intro B
  exact ⟨‖B‖, norm_nonneg _, fun A => by rw [mul_comm]; exact multiplier_bound S e A B⟩

end Shifts
