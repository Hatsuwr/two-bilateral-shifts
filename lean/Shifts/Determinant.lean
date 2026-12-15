import Shifts.Compactness

/-!
# From bounded entry approximants to the scalar determinant test

We expand the determinant as a signed sum of products (the Leibniz
formula), and bound the two errors needed in the fixed-orbit argument.
All bounds use multiplication by bounded functions on L².
-/

noncomputable section
open Polynomial Finset
open scoped InnerProductSpace

namespace Shifts.FourierRules

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CommMonoid F]
  {ι κ : Type*}

/-- A bound on the multiplier in the ambient metric. -/
def MultBound (x : F) (K : ℝ) : Prop :=
  ∀ u v : F, dist (x*u) (x*v) ≤ K * dist u v

omit [InnerProductSpace ℂ F] in
private theorem product_bound (s : Finset ι) (x : ι → F)
    {K : ℝ} (hK : 0 ≤ K) (hx : ∀ i ∈ s, MultBound (x i) K) :
    MultBound (∏ i ∈ s, x i) (K ^ s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro u v
    simp
  | @insert i s hi ih =>
    intro u v
    rw [prod_insert hi, card_insert_of_not_mem hi, pow_succ', mul_assoc, mul_assoc, mul_assoc]
    exact (hx i (mem_insert_self _ _) _ _).trans
      (mul_le_mul_of_nonneg_left (ih (fun j hj => hx j (mem_insert_of_mem hj)) u v) hK)

/-- The geometric factor allows an approximating determinant to have a
multiplier bound greater than one. -/
def cost (K : ℝ) (n : ℕ) : ℝ := ∑ j ∈ range n, K ^ j

private theorem cost_nonneg {K : ℝ} (hK : 0 ≤ K) (n : ℕ) : 0 ≤ cost K n :=
  sum_nonneg fun _ _ => pow_nonneg hK _

omit [InnerProductSpace ℂ F] in
theorem product_error (s : Finset ι) (x y : ι → F)
    {K ε : ℝ} (hK : 0 ≤ K)
    (hx : ∀ i ∈ s, MultBound (x i) 1)
    (hy : ∀ i ∈ s, MultBound (y i) K)
    (he : ∀ i ∈ s, dist (x i) (y i) ≤ ε) :
    dist (∏ i ∈ s, x i) (∏ i ∈ s, y i) ≤ cost K s.card * ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cost]
  | @insert i s hi ih =>
    have hs {i' : ι} (h : i' ∈ s) : i' ∈ insert i s := mem_insert_of_mem h
    have htail := ih (fun j hj => hx j (hs hj)) (fun j hj => hy j (hs hj))
      (fun j hj => he j (hs hj))
    have hb := product_bound s y hK (fun j hj => hy j (hs hj))
    rw [prod_insert hi, prod_insert hi, card_insert_of_not_mem hi]
    unfold cost
    rw [sum_range_succ, add_mul]
    refine (dist_triangle _ (x i * ∏ j ∈ s, y j) _).trans (add_le_add ?_ ?_)
    · refine (hx i (mem_insert_self _ _) _ _).trans ?_
      rw [one_mul]
      exact htail
    · rw [mul_comm (x i), mul_comm (y i)]
      exact (hb _ _).trans
        (mul_le_mul_of_nonneg_left (he i (mem_insert_self _ _)) (pow_nonneg hK _))

variable {M : RotationModel F} (H : FourierRules M)

/-- One signed Leibniz sum. The terms and positions are arbitrary finite
sets, allowing both the determinant and the size-one case. -/
def signedProducts (s : Finset ι) (t : Finset κ) (c : ι → ℂ) (x : ι → κ → F) : F :=
  ∑ i ∈ s, c i • ∏ j ∈ t, x i j

theorem signedProducts_error (s : Finset ι) (t : Finset κ) (c : ι → ℂ) (x y : ι → κ → F)
    (hc : ∀ i ∈ s, ‖c i‖ = 1)
    (hx : ∀ i ∈ s, ∀ j ∈ t, MultBound (x i j) 1)
    (hy : ∀ i ∈ s, ∀ j ∈ t, MultBound (y i j) 1)
    {ε : ℝ} (he : ∀ i ∈ s, ∀ j ∈ t, dist (x i j) (y i j) ≤ ε) :
    dist (signedProducts s t c x) (signedProducts s t c y) ≤
      (s.card : ℝ) * cost 1 t.card * ε := by
  unfold signedProducts
  refine (dist_sum_sum_le _ _ _).trans ?_
  rw [mul_assoc, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum ?_
  intro i hi
  refine (dist_smul_pair _ _ _).trans ?_
  rw [dist_zero_right, hc i hi, one_mul]
  exact product_error t (x i) (y i) zero_le_one (hx i hi) (hy i hi) (he i hi)

include H

private theorem signed_mul (s : Finset ι) (c : ι → ℂ) (x : ι → F) (u : F) :
    (∑ i ∈ s, c i • x i) * u = ∑ i ∈ s, c i • (x i * u) := by
  apply ext_inner_right ℂ
  intro v
  rw [H.mul_adjoint, sum_inner, sum_inner]
  exact sum_congr rfl fun i _ => by
    rw [inner_smul_left, inner_smul_left, H.mul_adjoint (x i)]

theorem signedProducts_bound (s : Finset ι) (t : Finset κ) (c : ι → ℂ)
    (x : ι → κ → F) (hc : ∀ i ∈ s, ‖c i‖ = 1)
    (hx : ∀ i ∈ s, ∀ j ∈ t, MultBound (x i j) 1) :
    MultBound (signedProducts s t c x) s.card := by
  intro u v
  unfold signedProducts
  rw [H.signed_mul, H.signed_mul]
  refine (dist_sum_sum_le _ _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum ?_
  intro i hi
  refine (dist_smul_pair _ _ _).trans ?_
  rw [dist_zero_right, hc i hi, one_mul]
  simpa only [one_pow, one_mul] using product_bound t (x i) zero_le_one (hx i hi) u v

/-- Fixed-orbit determinant stability from entrywise approximants. Set s to
the permutations, t to the columns, and c to the signs. For each rotation
r, x r i j is the entry in column j selected by permutation i. The entries
and their analytic approximants must act by contractions. No bound on the
degrees of the analytic polynomials is required. -/
theorem stability_of_bounded_entries {q : ℕ} (hq : 0 < q) (d : ℕ)
    (s : Finset ι) (t : Finset κ) (c : ι → ℂ) (hc : ∀ i ∈ s, ‖c i‖ = 1)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f : F, M.OrbitData q d f →
    ∀ (x : ℕ → ι → κ → F) (P : ℕ → ι → κ → ℂ[X]),
      (∀ r < q, M.R r f = signedProducts s t c (x r)) →
      (∀ r < q, ∀ i ∈ s, ∀ j ∈ t, MultBound (x r i j) 1) →
      (∀ r < q, ∀ i ∈ s, ∀ j ∈ t, MultBound (M.ev (P r i j)) 1) →
      (∀ r < q, ∀ i ∈ s, ∀ j ∈ t, dist (x r i j) (M.ev (P r i j)) ≤ δ) →
      ∃ a : ℂ, ‖a‖ = 1 ∧ dist f (a • M.ev (X ^ d)) < ρ := by
  obtain ⟨η,hη,hst⟩ := H.stability_of_two_approximations hq d hρ
  let R := (range q).erase 0
  let A : ℝ := (s.card : ℝ) * cost 1 t.card
  let B : ℝ := cost s.card R.card
  have hA : 0 ≤ A := mul_nonneg (Nat.cast_nonneg _) (cost_nonneg zero_le_one _)
  have hB : 0 ≤ B := cost_nonneg (Nat.cast_nonneg _) _
  have hAB : 0 ≤ B*A := mul_nonneg hB hA
  have hC : 0 < A + B*A + 1 := add_pos_of_nonneg_of_pos (add_nonneg hA hAB) one_pos
  let δ := η / (A + B*A + 1)
  have hδ : 0 < δ := div_pos hη hC
  have heq : (A + B*A + 1) * δ = η := mul_div_cancel₀ _ hC.ne'
  have h₁ : A * δ < η := by
    rw [← heq]
    apply mul_lt_mul_of_pos_right _ hδ
    exact lt_of_le_of_lt (le_add_of_nonneg_right hAB) (lt_add_of_pos_right _ one_pos)
  have h₂ : B * (A * δ) < η := by
    rw [← heq, ← mul_assoc]
    apply mul_lt_mul_of_pos_right _ hδ
    exact lt_of_le_of_lt (le_add_of_nonneg_left hA) (lt_add_of_pos_right _ one_pos)
  refine ⟨δ, hδ, ?_⟩
  intro f hf x P hdet hx hp he
  let y := fun r i j => M.ev (P r i j)
  let Q := fun r => ∑ i ∈ s, c i • ∏ j ∈ t, P r i j
  let E : ℂ[X] →* F := ⟨⟨M.ev, M.ev_one⟩, M.ev_mul⟩
  have hQ : ∀ r, M.ev (Q r) = signedProducts s t c (y r) := by
    intro r
    unfold Q signedProducts
    rw [map_sum]
    refine sum_congr rfl ?_
    intro i _
    rw [map_smul]
    exact congrArg (fun z => c i • z) (map_prod E (P r i) t)
  have herr : ∀ r < q, dist (M.R r f) (M.ev (Q r)) ≤ A * δ := by
    intro r hr
    rw [hQ, hdet r hr]
    exact signedProducts_error s t c (x r) (y r) hc (hx r hr) (hp r hr) (he r hr)
  refine hst f hf (Q 0) (∏ i ∈ R, Q i) ?_ ?_
  · have h := herr 0 hq
    rw [H.rot_zero] at h
    exact h.trans_lt h₁
  · change dist _ (E (∏ i ∈ R, Q i)) < η
    rw [map_prod]
    refine lt_of_le_of_lt (product_error R (fun i => M.R i f) (fun i => M.ev (Q i))
      (Nat.cast_nonneg s.card) ?_ ?_ ?_) h₂
    · intro i hi u v
      rw [(hf.2.1 i (mem_range.mp (mem_erase.mp hi).2)).dist_eq, one_mul]
    · intro i hi
      change MultBound (M.ev (Q i)) (s.card : ℝ)
      rw [hQ]
      exact H.signedProducts_bound s t c (y i) hc (hp i (mem_range.mp (mem_erase.mp hi).2))
    · intro i hi
      exact herr i (mem_range.mp (mem_erase.mp hi).2)

end Shifts.FourierRules
