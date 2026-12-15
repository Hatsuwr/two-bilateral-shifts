import Shifts.B5UnitaryField
import Shifts.B5ReplayEndpoints

noncomputable section
namespace Shifts
open Set Filter MeasureTheory
open scoped InnerProductSpace

/-- A field model of the finite splitting, with the rank statement for
the singled-out summand already checked on a common conull set. -/
structure B5FieldSplit {r : ℕ} {a₀ : Fin r} (M : B6CircleSplit r a₀) where
  P : Fin r → UnitAddCircle → B5FibreOp
  Q : Fin r → UnitAddCircle → B5FibreOp
  R : Fin r → UnitAddCircle → B5FibreOp
  p_apply : ∀ a g, ∀ᵐ y ∂circleHaar, M.P a g y = P a y (g y)
  q_apply : ∀ a g, ∀ᵐ y ∂circleHaar, M.Q a g y = Q a y (g y)
  r_apply : ∀ a g, ∀ᵐ y ∂circleHaar, (M.Q a).symm g y = R a y (g y)
  p_meas : ∀ a v, AEStronglyMeasurable (fun y => P a y v) circleHaar
  p_projection : ∀ᵐ y ∂circleHaar, ∀ a,
    ‖P a y‖ ≤ 1 ∧ ContinuousLinearMap.adjoint (P a y) = P a y ∧ (P a y).comp (P a y) = P a y
  swap_inverse : ∀ᵐ y ∂circleHaar, ∀ a,
    (R a y).comp (Q a y) = ContinuousLinearMap.id ℂ B6CountableFibre ∧
    (Q a y).comp (R a y) = ContinuousLinearMap.id ℂ B6CountableFibre
  partition : ∀ᵐ y ∂circleHaar, ∀ v, ∑ a : Fin r, P a y v = v
  intertwine : ∀ᵐ y ∂circleHaar, ∀ a v, P a y (Q a y v) = Q a y (P a₀ y v)
  rank_infinite : ∀ᵐ y ∂circleHaar, ¬ FiniteDimensional ℂ (LinearMap.range (P a₀ y).toLinearMap)

theorem b5_fibre_infiniteDimensional : ¬ FiniteDimensional ℂ B6CountableFibre := by
  intro h
  exact Module.Finite.not_linearIndependent_of_infinite _ b5_fibreBasis.orthonormal.linearIndependent

theorem b5_l2_sum_ae {ι : Type*} (s : Finset ι) (f : ι → B6CircleL2) :
    ∀ᵐ y ∂circleHaar, (∑ i ∈ s, f i) y = ∑ i ∈ s, f i y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, Pi.zero_apply] using Lp.coeFn_zero B6CountableFibre 2 circleHaar
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (f i) (∑ j ∈ s, f j), ih] with y hy h
    exact hy.trans (congrArg (fun z : B6CountableFibre => f i y + z) h)

theorem b5_field_split {r : ℕ} (hr : 0 < r) (M : B6CircleSplit r ⟨0,hr⟩) :
    Nonempty (B5FieldSplit M) := by
  classical
  let a₀ : Fin r := ⟨0,hr⟩
  choose P hpProj hp hpMeas using fun a => b5_projection_field M a
  choose Q R hInv hq hRApply using fun a => b5_unitary_field M.Z (M.Q a) M.z_apply (M.q_commute a)
  have Hproj := ae_all_iff.mpr hpProj
  have Hinv := ae_all_iff.mpr hInv
  have part (i : ℕ) : ∀ᵐ y ∂circleHaar, ∑ a : Fin r, P a y (b5_fibreBasis i) = b5_fibreBasis i := by
    let f := b5_constBasis i
    have hf : ∀ᵐ y ∂circleHaar, f y = b5_fibreBasis i := b5_constBasis_ae i
    have hs : ∀ᵐ y ∂circleHaar, (∑ a : Fin r, M.P a f) y = ∑ a : Fin r, M.P a f y :=
      b5_l2_sum_ae Finset.univ (fun a : Fin r => M.P a f)
    filter_upwards [hf,hs,ae_all_iff.mpr (fun a => hp a f)] with y hy hsy hpy
    calc
      ∑ a : Fin r, P a y (b5_fibreBasis i) = ∑ a : Fin r, M.P a f y :=
        Finset.sum_congr rfl (fun a _ => by rw [← hy, ← hpy a])
      _ = (∑ a : Fin r, M.P a f) y := hsy.symm
      _ = b5_fibreBasis i := by rw [M.partition f,hy]
  have hpall : ∀ᵐ y ∂circleHaar, ∀ v, ∑ a : Fin r, P a y v = v := by
    filter_upwards [ae_all_iff.mpr part] with y hy
    have he : (∑ a : Fin r, P a y) = ContinuousLinearMap.id ℂ B6CountableFibre := by
      apply ContinuousLinearMap.ext_on (b5_hilbertBasis_dense_span b5_fibreBasis)
      rintro _ ⟨i,rfl⟩
      simpa only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.id_apply] using hy i
    intro v
    simpa only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.id_apply] using
      congrArg (fun K : B5FibreOp => K v) he
  have mix (a : Fin r) (i : ℕ) : ∀ᵐ y ∂circleHaar,
      P a y (Q a y (b5_fibreBasis i)) = Q a y (P a₀ y (b5_fibreBasis i)) := by
    let f := b5_constBasis i
    have hf : ∀ᵐ y ∂circleHaar, f y = b5_fibreBasis i := b5_constBasis_ae i
    filter_upwards [hf, hq a f, hp a (M.Q a f), hp a₀ f, hq a (M.P a₀ f)]
      with y hy hqy hpy hp0y hq0y
    rw [← hy, ← hqy, ← hpy, ← hp0y, ← hq0y, M.swap_intertwine]
  have hmix : ∀ᵐ y ∂circleHaar, ∀ a v, P a y (Q a y v) = Q a y (P a₀ y v) := by
    filter_upwards [ae_all_iff.mpr (fun a => ae_all_iff.mpr (mix a))] with y hy
    intro a v
    have he : (P a y).comp (Q a y) = (Q a y).comp (P a₀ y) := by
      apply ContinuousLinearMap.ext_on (b5_hilbertBasis_dense_span b5_fibreBasis)
      rintro _ ⟨i,rfl⟩
      exact hy a i
    exact congrArg (fun K : B5FibreOp => K v) he
  refine ⟨⟨P,Q,R,hp,hq,hRApply,hpMeas,Hproj,Hinv,hpall,hmix,?_⟩⟩
  filter_upwards [Hinv,hpall,hmix] with y hy hpa hma
  have hbij (a : Fin r) : Function.Bijective (Q a y) := by
    constructor
    · intro u v huv
      have hh (x : B6CountableFibre) : R a y (Q a y x) = x :=
        congrArg (fun K : B5FibreOp => K x) (hy a).1
      rw [← hh u, ← hh v, huv]
    · intro v
      exact ⟨R a y v,congrArg (fun K : B5FibreOp => K v) (hy a).2⟩
  exact B5.Replay.not_finiteDimensional_range_zero b5_fibre_infiniteDimensional
    hr (fun a => (P a y).toLinearMap) hpa
    (fun a => LinearEquiv.ofBijective (Q a y).toLinearMap (hbij a))
    hma

end Shifts
