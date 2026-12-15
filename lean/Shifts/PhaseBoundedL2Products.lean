import Shifts.PhaseBoundedL2Metric

noncomputable section
namespace Shifts.PhaseBoundedL2
open MeasureTheory Filter
open scoped BigOperators

theorem prod_ae {I : Type*} (s : Finset I) (f : I → PhaseBoundedL2) :
    ((∏ i ∈ s, f i : PhaseBoundedL2).1 : UnitAddCircle → ℂ) =ᵐ[circleHaar]
      fun x => ∏ i ∈ s, (f i).1 x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact one_ae
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    filter_upwards [mul_ae (f i) (∏ j ∈ s, f j), ih] with x hx hj
    rw [hx, hj, Finset.prod_insert hi]

theorem sum_ae {I : Type*} (s : Finset I) (f : I → PhaseBoundedL2) :
    ((∑ i ∈ s, f i : PhaseBoundedL2).1 : UnitAddCircle → ℂ) =ᵐ[circleHaar]
      fun x => ∑ i ∈ s, (f i).1 x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℂ 2 circleHaar
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (f i).1 (∑ j ∈ s, f j : PhaseBoundedL2).1, ih] with x hx hj
    change ((f i).1 + (∑ j ∈ s, f j : PhaseBoundedL2).1) x = _
    rw [hx, Pi.add_apply, hj, Finset.sum_insert hi]

theorem signedProducts_ae {I J : Type*} (s : Finset I) (t : Finset J) (c : I → ℂ)
    (f : I → J → PhaseBoundedL2) :
    ((FourierRules.signedProducts s t c f).1 : UnitAddCircle → ℂ) =ᵐ[circleHaar]
      fun x => ∑ i ∈ s, c i * ∏ j ∈ t, (f i j).1 x := by
  classical
  have he (i : I) :
      ((c i • ∏ j ∈ t, f i j : PhaseBoundedL2).1 : UnitAddCircle → ℂ) =ᵐ[circleHaar]
        fun x => c i * ∏ j ∈ t, (f i j).1 x := by
    filter_upwards [Lp.coeFn_smul (c i) (∏ j ∈ t, f i j : PhaseBoundedL2).1,
      prod_ae t (f i)] with x hs hp
    change (c i • (∏ j ∈ t, f i j : PhaseBoundedL2).1) x = _
    rw [hs, Pi.smul_apply, smul_eq_mul, hp]
  unfold FourierRules.signedProducts
  have he' : ∀ᵐ x ∂circleHaar, ∀ i ∈ s,
      (c i • ∏ j ∈ t, f i j : PhaseBoundedL2).1 x = c i * ∏ j ∈ t, (f i j).1 x := by
    have hh := (eventually_all.2 fun i : {i // i ∈ s} => he i.1)
    exact hh.mono fun _ hx i hi => hx ⟨i, hi⟩
  filter_upwards [sum_ae s (fun i => c i • ∏ j ∈ t, f i j), he'] with x hs hx
  rw [hs]
  exact Finset.sum_congr rfl hx

end Shifts.PhaseBoundedL2
