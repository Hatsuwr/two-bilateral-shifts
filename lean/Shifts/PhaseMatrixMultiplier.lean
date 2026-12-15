import Shifts.PhaseLimitFrame
import Shifts.PhaseIntegratedApprox

noncomputable section

namespace Shifts
open MeasureTheory Matrix Filter
open scoped Matrix ENNReal

private theorem phaseEntryMemLp {w : UnitAddCircle → ℂ}
    (hw : AEStronglyMeasurable w circleHaar) (hn : ∀ᵐ x ∂circleHaar, ‖w x‖ ≤ 1) (f : PhaseL2) :
    MemLp (fun x => w x * f x) 2 circleHaar := by
  refine (Lp.memLp f).of_le_mul (c := 1) (hw.mul (Lp.memLp f).1) ?_
  exact hn.mono fun x hx => by simpa [norm_mul] using mul_le_mul_of_nonneg_right hx (norm_nonneg (f x))

private def phaseEntryApply {w : UnitAddCircle → ℂ}
    (hw : AEStronglyMeasurable w circleHaar) (hn : ∀ᵐ x ∂circleHaar, ‖w x‖ ≤ 1) (f : PhaseL2) :
    PhaseL2 := (phaseEntryMemLp hw hn f).toLp _

private theorem phaseEntryApply_ae {w : UnitAddCircle → ℂ}
    (hw : AEStronglyMeasurable w circleHaar) (hn : ∀ᵐ x ∂circleHaar, ‖w x‖ ≤ 1) (f : PhaseL2) :
    phaseEntryApply hw hn f =ᵐ[circleHaar] fun x => w x * f x :=
  (phaseEntryMemLp hw hn f).coeFn_toLp

def phaseEntryMultiplier {w : UnitAddCircle → ℂ}
    (hw : AEStronglyMeasurable w circleHaar) (hn : ∀ᵐ x ∂circleHaar, ‖w x‖ ≤ 1) :
    PhaseL2 →L[ℂ] PhaseL2 := by
  let f : PhaseL2 →ₗ[ℂ] PhaseL2 :=
    { toFun := phaseEntryApply hw hn
      map_add' f g := by
        apply Lp.ext
        filter_upwards [phaseEntryApply_ae hw hn (f + g), Lp.coeFn_add f g,
          Lp.coeFn_add (phaseEntryApply hw hn f) (phaseEntryApply hw hn g),
          phaseEntryApply_ae hw hn f, phaseEntryApply_ae hw hn g] with x hfg hsum hadd hf hg
        rw [hfg, hsum, hadd]
        simp [Pi.add_apply, hf, hg, mul_add]
      map_smul' a f := by
        change phaseEntryApply hw hn (a • f) = a • phaseEntryApply hw hn f
        apply Lp.ext
        filter_upwards [phaseEntryApply_ae hw hn (a • f), Lp.coeFn_smul a f,
          Lp.coeFn_smul a (phaseEntryApply hw hn f), phaseEntryApply_ae hw hn f]
          with x haf hsmul hright hf
        rw [haf, hsmul, hright]
        simp [Pi.smul_apply, smul_eq_mul, hf, mul_left_comm] }
  exact f.mkContinuous 1 (fun u => by
    rw [one_mul]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [phaseEntryApply_ae hw hn u, hn] with x hx hwx
    change ‖phaseEntryApply hw hn u x‖ ≤ ‖u x‖
    rw [hx, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hwx)

theorem phaseEntryMultiplier_ae {w : UnitAddCircle → ℂ}
    (hw : AEStronglyMeasurable w circleHaar) (hn : ∀ᵐ x ∂circleHaar, ‖w x‖ ≤ 1) (f : PhaseL2) :
    phaseEntryMultiplier hw hn f =ᵐ[circleHaar] fun x => w x * f x :=
  phaseEntryApply_ae hw hn f

variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev PhaseL2Family (I : Type*) := I → PhaseL2

theorem phaseUnitary_entry_bound (A : Matrix I I ℂ) (hA : Aᴴ * A = 1) (i j : I) :
    ‖A i j‖ ≤ 1 := by
  have h := congrArg (fun B : Matrix I I ℂ => (B j j).re) hA
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Complex.re_sum,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, Matrix.one_apply_eq, Complex.one_re] at h
  have hb : ‖A i j‖ ^ 2 ≤ 1 := by
    rw [← h]
    exact Finset.single_le_sum (f := fun l => ‖A l j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith [norm_nonneg (A i j)]

def phaseMatrixMultiplier (A : UnitAddCircle → Matrix I I ℂ)
    (hme : ∀ i j, AEStronglyMeasurable (fun x => A x i j) circleHaar)
    (hu : ∀ x, (A x)ᴴ * A x = 1) : PhaseL2Family I →L[ℂ] PhaseL2Family I :=
  ContinuousLinearMap.pi fun i => ∑ j, (phaseEntryMultiplier (hme i j)
    (Eventually.of_forall fun x => phaseUnitary_entry_bound (A x) (hu x) i j)).comp
      (ContinuousLinearMap.proj j)

private theorem phaseLp_sum_ae {κ : Type*} (s : Finset κ) (f : κ → PhaseL2)
    (g : κ → UnitAddCircle → ℂ) (hg : ∀ i ∈ s, f i =ᵐ[circleHaar] g i) :
    ((∑ i ∈ s, f i : PhaseL2) : UnitAddCircle → ℂ) =ᵐ[circleHaar] fun x => ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℂ 2 circleHaar
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (f i) (∑ j ∈ s, f j), hg i (Finset.mem_insert_self _ _),
      ih (fun j hj => hg j (Finset.mem_insert_of_mem hj))] with x h h₁ h₂
    rw [h, Pi.add_apply, h₁, h₂]

theorem phaseMatrixMultiplier_ae (A : UnitAddCircle → Matrix I I ℂ)
    (hme : ∀ i j, AEStronglyMeasurable (fun x => A x i j) circleHaar)
    (hu : ∀ x, (A x)ᴴ * A x = 1) (f : PhaseL2Family I) (i : I) :
    phaseMatrixMultiplier A hme hu f i =ᵐ[circleHaar] fun x => (A x).mulVec (fun j => f j x) i := by
  unfold phaseMatrixMultiplier
  simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Matrix.mulVec, dotProduct]
  exact phaseLp_sum_ae Finset.univ _ _ fun j _ => phaseEntryMultiplier_ae _ _ _


theorem phaseMatrixMultiplier_inverse (A B : UnitAddCircle → Matrix I I ℂ)
    (ha : ∀ i j, AEStronglyMeasurable (fun x => A x i j) circleHaar)
    (hb : ∀ i j, AEStronglyMeasurable (fun x => B x i j) circleHaar)
    (hAu : ∀ x, (A x)ᴴ * A x = 1) (hBu : ∀ x, (B x)ᴴ * B x = 1)
    (hAB : ∀ x, A x * B x = 1) (f : PhaseL2Family I) :
    phaseMatrixMultiplier A ha hAu (phaseMatrixMultiplier B hb hBu f) = f := by
  funext i
  apply Lp.ext
  have hB := Filter.eventually_all.2 (fun j : I => phaseMatrixMultiplier_ae B hb hBu f j)
  filter_upwards [phaseMatrixMultiplier_ae A ha hAu (phaseMatrixMultiplier B hb hBu f) i, hB]
    with x hx hj
  rw [hx]
  rw [show (fun j => phaseMatrixMultiplier B hb hBu f j x) = (B x).mulVec (fun j => f j x)
    from funext hj, Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]

end Shifts
