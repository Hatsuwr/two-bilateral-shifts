import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.GeomSum
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.NormedSpace.OperatorNorm.Mul
import Mathlib.Analysis.Seminorm
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Topology.Algebra.Algebra

/-!
# Forward extraction of a rotation

This is the finite character calculation and perturbation estimate in the
proof of Lemma 5. The calculation is algebraic. The perturbation estimate
uses any complex seminorm invariant under multiplication on either side
by the shift. In particular it does not require convergence in operator norm.
-/

noncomputable section
open Finset

namespace Shifts

variable {A : Type*} [Ring A] [Algebra ℂ A]
variable {ι : Type*}

/-- A finite Fourier average with no negative powers of the operator. -/
def forwardAverage (Y : A) (D : ℕ) (ω : ℂ) (T : A) : A :=
  (D : ℂ)⁻¹ • ∑ v ∈ range D, (ω⁻¹ ^ v) • (Y ^ (D - 1 - v) * T * Y ^ v)

theorem forwardAverage_mem_adjoin (Y T : A) (D : ℕ) (ω : ℂ) :
    forwardAverage Y D ω T ∈ Algebra.adjoin ℂ ({Y, T} : Set A) := by
  let S := Algebra.adjoin ℂ ({Y, T} : Set A)
  have hy : Y ∈ S := Algebra.subset_adjoin (by simp)
  have ht : T ∈ S := Algebra.subset_adjoin (by simp)
  refine S.smul_mem (S.sum_mem ?_) _
  intro v _
  exact S.smul_mem (S.mul_mem (S.mul_mem (S.pow_mem hy _) ht) (S.pow_mem hy _)) _

theorem forwardAverage_sub (Y : A) (D : ℕ) (ω : ℂ) (T T' : A) :
    forwardAverage Y D ω (T - T') =
      forwardAverage Y D ω T - forwardAverage Y D ω T' := by
  simp only [forwardAverage, mul_sub, sub_mul, smul_sub, sum_sub_distrib]

/-- The eigenrelation for a generator implies the relation for every forward power. -/
theorem rotation_pow {Y B : A} {ξ : ℂ} (h : B * Y = ξ • (Y * B)) (n : ℕ) :
    B * Y ^ n = ξ ^ n • (Y ^ n * B) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h, mul_smul_comm,
      smul_smul, ← pow_succ, ← mul_assoc, ← pow_succ]

theorem forwardAverage_eigen {Y B : A} {ξ : ℂ} (h : B * Y = ξ • (Y * B))
    (D : ℕ) (ω : ℂ) :
    forwardAverage Y D ω B =
      ((D : ℂ)⁻¹ * ∑ v ∈ range D, (ω⁻¹ * ξ) ^ v) • (Y ^ (D - 1) * B) := by
  unfold forwardAverage
  rw [mul_smul, sum_smul]
  congr 1
  refine sum_congr rfl ?_
  intro v hv
  have hle : v ≤ D - 1 := Nat.le_sub_one_of_lt (mem_range.mp hv)
  rw [mul_assoc, rotation_pow h, mul_smul_comm, smul_smul, ← mul_pow,
    ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]

private theorem root_ne_zero {ω : ℂ} {D : ℕ} (hD : 0 < D) (hw : ω ^ D = 1) :
    ω ≠ 0 := by
  intro h
  rw [h, zero_pow hD.ne'] at hw
  exact zero_ne_one hw

/-- A specified frequency is isolated from a finite sum. -/
theorem forwardAverage_sum {Y : A} {D : ℕ} (hD : 0 < D)
    (s : Finset ι) (j : ι) (hj : j ∈ s)
    (ω : ι → ℂ) (B : ι → A)
    (hroot : ∀ i ∈ s, ω i ^ D = 1)
    (hsep : ∀ i ∈ s, i ≠ j → ω i ≠ ω j)
    (hcov : ∀ i ∈ s, B i * Y = ω i • (Y * B i)) :
    forwardAverage Y D (ω j) (∑ i ∈ s, B i) = Y ^ (D - 1) * B j := by
  have hw := root_ne_zero hD (hroot j hj)
  have hsum : forwardAverage Y D (ω j) (∑ i ∈ s, B i) =
      ∑ i ∈ s, forwardAverage Y D (ω j) (B i) := by
    simp only [forwardAverage, mul_sum, sum_mul, smul_sum]
    exact sum_comm
  rw [hsum, sum_eq_single j _ (by intro h; exact (h hj).elim)]
  · rw [forwardAverage_eigen (hcov j hj), inv_mul_cancel₀ hw]
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hD.ne' : (D : ℂ) ≠ 0), one_smul]
  · intro i hi hij
    have hne : (ω j)⁻¹ * ω i ≠ 1 := fun he =>
      hsep i hi hij ((inv_mul_eq_one₀ hw).mp he).symm
    rw [forwardAverage_eigen (hcov i hi), geom_sum_eq hne, mul_pow, inv_pow,
      hroot i hi, hroot j hj, inv_one, one_mul, sub_self, zero_div, mul_zero, zero_smul]

/-- In particular, the extracted component, with the prescribed extra shift,
belongs to the algebraic two-generator algebra. -/
theorem shifted_component_mem_adjoin {Y : A} {D : ℕ} (hD : 0 < D)
    (s : Finset ι) (j : ι) (hj : j ∈ s)
    (ω : ι → ℂ) (B : ι → A)
    (hroot : ∀ i ∈ s, ω i ^ D = 1)
    (hsep : ∀ i ∈ s, i ≠ j → ω i ≠ ω j)
    (hcov : ∀ i ∈ s, B i * Y = ω i • (Y * B i)) :
    Y ^ (D - 1) * B j ∈ Algebra.adjoin ℂ ({Y, ∑ i ∈ s, B i} : Set A) := by
  rw [← forwardAverage_sum hD s j hj ω B hroot hsep hcov]
  exact forwardAverage_mem_adjoin _ _ _ _

/-- The change of variable from the shift to its h-th power preserves
separation of frequencies when h and D are coprime. -/
theorem root_power_injective {D h : ℕ} (hD : 0 < D) (hh : h.Coprime D)
    {ξ ω : ℂ} (hξ : ξ ^ D = 1) (hω : ω ^ D = 1) (heq : ξ ^ h = ω ^ h) : ξ = ω := by
  have hw := root_ne_zero hD hω
  have he : (ξ / ω) ^ h = 1 := by rw [div_pow, heq, div_self (pow_ne_zero _ hw)]
  have hd : (ξ / ω) ^ D = 1 := by rw [div_pow, hξ, hω, div_one]
  have hdiv : orderOf (ξ / ω) ∣ h.gcd D :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one he) (orderOf_dvd_of_pow_eq_one hd)
  rw [hh.gcd_eq_one] at hdiv
  exact (div_eq_one_iff_eq hw).mp (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hdiv))

private theorem seminorm_shift_pow (p : Seminorm ℂ A) (Y : A)
    (hL : ∀ Z, p (Y * Z) = p Z) (hR : ∀ Z, p (Z * Y) = p Z)
    (Z : A) (m n : ℕ) : p (Y ^ m * Z * Y ^ n) = p Z := by
  induction n with
  | zero =>
    rw [pow_zero, mul_one]
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', mul_assoc, hL, ih]
  | succ n ih => rw [pow_succ, ← mul_assoc, hR, ih]

theorem forwardAverage_contracts (p : Seminorm ℂ A) {Y : A}
    (hL : ∀ Z, p (Y * Z) = p Z) (hR : ∀ Z, p (Z * Y) = p Z)
    {D : ℕ} (hD : 0 < D) {ω : ℂ} (hw : ω ^ D = 1) (T : A) :
    p (forwardAverage Y D ω T) ≤ p T := by
  have hn : ‖ω‖ = 1 :=
    IsOfFinOrder.norm_eq_one (isOfFinOrder_iff_pow_eq_one.mpr ⟨D, hD, hw⟩)
  unfold forwardAverage
  rw [map_smul_eq_mul, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left
    (Finset.le_sum_of_subadditive p (map_zero p) (map_add_le_add p) _ _)
    (inv_nonneg.mpr (Nat.cast_nonneg D))).trans ?_
  simp only [map_smul_eq_mul, norm_pow, norm_inv, hn, inv_one, one_pow, one_mul,
    seminorm_shift_pow p Y hL hR, sum_const, card_range, nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hD.ne' : (D : ℝ) ≠ 0), le_refl]

/-- The finite part of the approximation argument, including the inverse multiplier.
For an approximate sum T, applying the same polynomial average and multiplying
by L in the closed algebra costs at most the bound C on left multiplication
by L. This estimate accommodates different inverse bounds at every stage. -/
theorem extract_with_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Y T L X : E →L[ℂ] E) (p : Seminorm ℂ (E →L[ℂ] E))
    {D : ℕ} (hD : 0 < D) (s : Finset ι) (j : ι) (hj : j ∈ s)
    (ω : ι → ℂ) (B : ι → E →L[ℂ] E)
    (hroot : ∀ i ∈ s, ω i ^ D = 1)
    (hsep : ∀ i ∈ s, i ≠ j → ω i ≠ ω j)
    (hcov : ∀ i ∈ s, B i * Y = ω i • (Y * B i))
    (hL : ∀ Z, p (Y * Z) = p Z) (hR : ∀ Z, p (Z * Y) = p Z)
    (hm : L ∈ (Algebra.adjoin ℂ ({Y, T} : Set (E →L[ℂ] E))).topologicalClosure)
    (hc : Commute L Y) (hx : L * B j = X)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ Z, p (L * Z) ≤ C * p Z)
    {δ : ℝ} (ht : p (T - ∑ i ∈ s, B i) ≤ δ) :
    ∃ V ∈ (Algebra.adjoin ℂ ({Y, T} : Set (E →L[ℂ] E))).topologicalClosure,
      p (V - Y ^ (D - 1) * X) ≤ C * δ := by
  refine ⟨L * forwardAverage Y D (ω j) T, ?_, ?_⟩
  · exact mul_mem hm (Subalgebra.le_topologicalClosure _ (forwardAverage_mem_adjoin Y T D (ω j)))
  · have hk : L * forwardAverage Y D (ω j) (∑ i ∈ s, B i) = Y ^ (D - 1) * X := by
      rw [forwardAverage_sum hD s j hj ω B hroot hsep hcov, ← mul_assoc,
        (hc.pow_right _).eq, mul_assoc, hx]
    rw [← hk, ← mul_sub, ← forwardAverage_sub]
    exact (hb _).trans (mul_le_mul_of_nonneg_left
      ((forwardAverage_contracts p hL hR hD (hroot j hj) _).trans ht) hC)

/-! ### Finite products with pairwise coprime rotation orders -/

/-- The displayed summand B of T has frequency ω, all frequencies are
D-th roots of unity, and no other summand has that frequency. Only the
marked frequency needs to be isolated. -/
def IsRotationComponent (Y : A) (D : ℕ) (T : A) (ω : ℂ) (B : A) : Prop :=
  0 < D ∧ ∃ (κ : Type) (s : Finset κ) (j : κ) (ξ : κ → ℂ) (F : κ → A),
    j ∈ s ∧ (∀ i ∈ s, ξ i ^ D = 1) ∧ (∀ i ∈ s, i ≠ j → ξ i ≠ ξ j) ∧
    (∀ i ∈ s, F i * Y = ξ i • (Y * F i)) ∧
    ξ j = ω ∧ F j = B ∧ (∑ i ∈ s, F i) = T

namespace IsRotationComponent

variable {Y T Z B C : A} {D d h : ℕ} {ω ξ : ℂ}

theorem extract (hT : IsRotationComponent Y D T ω B) :
    forwardAverage Y D ω T = Y ^ (D-1) * B := by
  obtain ⟨hD, κ, s, j, w, F, hj, hr, hs, hc, rfl, rfl, rfl⟩ := hT
  exact forwardAverage_sum hD s j hj w F hr hs hc

theorem one (Y : A) : IsRotationComponent Y 1 1 1 1 := by
  refine ⟨Nat.zero_lt_one, Unit, {()}, (), fun _ => 1, fun _ => 1, ?_⟩
  simp

/-- A left factor commuting with Y does not change the labels. -/
theorem mul_left (hT : IsRotationComponent Y D T ω B) (hcZ : Commute Z Y) :
    IsRotationComponent Y D (Z * T) ω (Z * B) := by
  obtain ⟨hD, κ, s, j, w, F, hj, hr, hs, hc, rfl, rfl, rfl⟩ := hT
  refine ⟨hD, κ, s, j, w, fun i => Z * F i, hj, hr, hs, ?_, rfl, rfl, (mul_sum _ _ _).symm⟩
  intro i hi
  rw [mul_assoc, hc i hi, mul_smul_comm, ← mul_assoc, hcZ.eq, mul_assoc]

theorem shift_pow (hT : IsRotationComponent Y D T ω B) (hh : h.Coprime D) :
    IsRotationComponent (Y ^ h) D T (ω ^ h) B := by
  obtain ⟨hD, κ, s, j, w, F, hj, hr, hs, hc, rfl, rfl, rfl⟩ := hT
  refine ⟨hD, κ, s, j, fun i => w i ^ h, F, hj, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · intro i hi
    rw [← pow_mul, Nat.mul_comm, pow_mul, hr i hi, one_pow]
  · intro i hi hij he
    exact hs i hi hij (root_power_injective hD hh (hr i hi) (hr j hj) he)
  · intro i hi
    exact rotation_pow (hc i hi) h

private theorem prod_root {a b : ℂ} (ha : a ^ D = 1) (hb : b ^ d = 1) :
    (a * b) ^ (D * d) = 1 := by
  rw [mul_pow, pow_mul, ha, one_pow, Nat.mul_comm, pow_mul, hb, one_pow, one_mul]

private theorem prod_left_unique (hD : 0 < D) (hco : d.Coprime D)
    {a b a' b' : ℂ} (ha : a ^ D = 1) (hb : b ^ d = 1)
    (ha' : a' ^ D = 1) (hb' : b' ^ d = 1) (he : a * b = a' * b') : a = a' := by
  apply root_power_injective hD hco ha ha'
  simpa only [mul_pow, hb, hb', mul_one] using congrArg (fun z => z ^ d) he

/-- Product of two ordered finite expansions. The operator factors need
not commute. Pairwise coprimality gives uniqueness of the marked term. -/
theorem mul (hT : IsRotationComponent Y D T ω B)
    (hZ : IsRotationComponent Y d Z ξ C) (hco : D.Coprime d) :
    IsRotationComponent Y (D*d) (T * Z) (ω * ξ) (B * C) := by
  obtain ⟨hD, κ, s, j, w, F, hj, hr, hs, hc, rfl, rfl, rfl⟩ := hT
  obtain ⟨hd, κ', t, l, u, G, hl, hr', hs', hc', rfl, rfl, rfl⟩ := hZ
  refine ⟨Nat.mul_pos hD hd, κ × κ', s ×ˢ t, (j,l),
    fun z => w z.1 * u z.2, fun z => F z.1 * G z.2, mem_product.mpr ⟨hj,hl⟩,
    ?_, ?_, ?_, rfl, rfl, ?_⟩
  · intro z hz
    obtain ⟨hi,hk⟩ := mem_product.mp hz
    exact prod_root (hr _ hi) (hr' _ hk)
  · intro z hz hne he
    obtain ⟨hi,hk⟩ := mem_product.mp hz
    have h₁ := prod_left_unique hD hco.symm (hr _ hi) (hr' _ hk) (hr _ hj) (hr' _ hl) he
    have h₂ := mul_left_cancel₀ (root_ne_zero hD (hr j hj)) (show w j * u z.2 = w j * u l by
      exact (congrArg (fun a => a * u z.2) h₁.symm).trans he)
    exact hne (Prod.ext (Classical.byContradiction fun h => hs _ hi h h₁)
      (Classical.byContradiction fun h => hs' _ hk h h₂))
  · intro z hz
    obtain ⟨hi,hk⟩ := mem_product.mp hz
    rw [mul_assoc, hc' _ hk, mul_smul_comm, ← mul_assoc, hc _ hi, smul_mul_assoc,
      mul_assoc, smul_smul, mul_comm (u z.2)]
  · rw [sum_product, sum_mul]
    simp only [mul_sum]

/-- The finite products W_k are ordered products of labelled sums. -/
theorem list_prod (s : List ι) (q : ι → ℕ) (T : ι → A) (w : ι → ℂ) (F : ι → A)
    (hco : s.Pairwise fun i j => (q i).Coprime (q j))
    (hT : ∀ i ∈ s, IsRotationComponent Y (q i) (T i) (w i) (F i)) :
    IsRotationComponent Y (s.map q).prod (s.map T).prod (s.map w).prod (s.map F).prod := by
  induction s with
  | nil => exact one Y
  | cons i s ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hco
    refine (hT i (by simp)).mul (ih htail (fun j hj => hT j (by simp [hj]))) ?_
    apply Nat.coprime_list_prod_right_iff.mpr
    intro n hn
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hn
    exact hhead j hj

private theorem operator_pow {U : A} (hc : U * Y = ω • (Y * U)) (n : ℕ) :
    U ^ n * Y = ω ^ n • (Y * U ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, mul_smul_comm, ← mul_assoc, hc, smul_mul_assoc,
      mul_assoc, smul_smul, ← pow_succ]

/-- One finite expansion. For a Blaschke factor the coefficients are the
multipliers in equation (6), and the marked index is zero or one. -/
theorem of_rotated_powers {U : A} (hD : 0 < D) (ho : orderOf ω = D)
    (hc : U * Y = ω • (Y * U)) (coeff : ℕ → A)
    (hcomm : ∀ i < D, Commute (coeff i) Y) {j : ℕ} (hj : j < D) :
    IsRotationComponent Y D (∑ i ∈ range D, coeff i * U ^ i) (ω ^ j) (coeff j * U ^ j) := by
  refine ⟨hD, ℕ, range D, j, fun i => ω ^ i, fun i => coeff i * U ^ i, mem_range.mpr hj,
    ?_, ?_, ?_, rfl, rfl, rfl⟩
  · intro i _
    have hr : ω ^ D = 1 := by rw [← ho]; exact pow_orderOf_eq_one ω
    rw [← pow_mul, Nat.mul_comm, pow_mul, hr, one_pow]
  · intro i hi hne he
    apply hne
    exact pow_injOn_Iio_orderOf (by simpa [Set.mem_Iio, ho] using mem_range.mp hi)
      (by simpa [Set.mem_Iio, ho] using hj) he
  · intro i hi
    rw [mul_assoc, operator_pow hc, mul_smul_comm, ← mul_assoc,
      (hcomm i (mem_range.mp hi)).eq, mul_assoc]

end IsRotationComponent

/-! ### Finite regrouping of the operator Blaschke factor -/

/-- With q = n+1, H = U^q, L = (1 - t^q H)⁻¹, these are the coefficients
of powers of U in (6), writing the constant coefficient in the second
form used in the following paragraph of the proof. -/
def blaschkeCoeff (t : ℂ) (n : ℕ) (H L : A) : ℕ → A
  | 0 => t • (1 : A) - ((1 - t ^ 2) * t ^ n) • (L * H)
  | i + 1 => (-((1 - t ^ 2) * t ^ i)) • L

/-- Algebraic identity for a factor, with the inverses supplied explicitly.
No limit or interchange of infinite sums is used. -/
theorem blaschke_sum (t : ℂ) (n : ℕ) (U M L : A)
    (hM : M * (1 - t • U) = 1) (hM' : (1 - t • U) * M = 1)
    (hL : L * (1 - t ^ (n+1) • U ^ (n+1)) = 1) :
    M * (t • (1 : A) - U) =
      ∑ i ∈ range (n+1), blaschkeCoeff t n (U ^ (n+1)) L i * U ^ i := by
  have hN : M = L * ∑ v ∈ range (n+1), (t • U) ^ v := by
    refine (left_inv_eq_right_inv ?_ hM').symm
    rw [mul_assoc, geom_sum_mul_neg, smul_pow, hL]
  have hnum : t • (1 : A) - U = t • (1 - t • U) - (1 - t ^ 2) • U := by
    rw [smul_sub, smul_smul, ← pow_two, sub_smul, one_smul,
      sub_sub, add_sub_cancel]
  rw [hnum, mul_sub, mul_smul_comm, hM, mul_smul_comm, hN, mul_assoc,
    sum_mul, mul_sum, smul_sum, sum_range_succ' (fun i => blaschkeCoeff t n
      (U ^ (n+1)) L i * U ^ i), sum_range_succ]
  simp only [blaschkeCoeff, smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul,
    ← pow_succ, pow_zero, mul_one, neg_smul, neg_mul, sum_neg_distrib]
  rw [add_comm, sub_add_eq_sub_sub, sub_eq_add_neg, sub_eq_add_neg, add_comm]

/-- A Blaschke factor is a labelled rotation sum, with every coefficient
available as the distinguished one. The inverse of the full-orbit
denominator commutes with Y by covariance and the order of ω. -/
theorem IsRotationComponent.blaschke {Y U M L : A} {ω : ℂ} (t : ℂ) (n : ℕ)
    (ho : orderOf ω = n+1) (hc : U * Y = ω • (Y * U))
    (hM : M * (1 - t • U) = 1) (hM' : (1 - t • U) * M = 1)
    (hL : L * (1 - t ^ (n+1) • U ^ (n+1)) = 1)
    (hL' : (1 - t ^ (n+1) • U ^ (n+1)) * L = 1)
    {j : ℕ} (hj : j < n+1) :
    IsRotationComponent Y (n+1) (M * (t • (1 : A) - U)) (ω ^ j)
      (blaschkeCoeff t n (U ^ (n+1)) L j * U ^ j) := by
  have hH : Commute (U ^ (n+1)) Y := by
    have hr : ω ^ (n+1) = 1 := by rw [← ho]; exact pow_orderOf_eq_one ω
    exact (IsRotationComponent.operator_pow hc (n+1)).trans
      (by rw [hr, one_smul])
  have hLc : Commute L Y := by
    let V : Aˣ := ⟨1 - t ^ (n+1) • U ^ (n+1), L, hL', hL⟩
    have hVc : Commute (↑V : A) Y :=
      (Commute.one_left Y).sub_left (hH.smul_left (t ^ (n+1)))
    exact hVc.units_inv_left
  rw [blaschke_sum t n U M L hM hM' hL]
  refine IsRotationComponent.of_rotated_powers (Nat.succ_pos n) ho hc _ ?_ hj
  intro i _
  cases i with
  | zero =>
    exact ((Commute.one_left Y).smul_left t).sub_left
      ((hLc.mul_left hH).smul_left ((1 - t ^ 2) * t ^ n))
  | succ i => exact hLc.smul_left (-((1 - t ^ 2) * t ^ i))

/-- Apply the finite-product decomposition, change variables by h, prepend
the extra shift Z, and perturb the input. The resulting approximant uses
only the two generators Y^h and T in the norm-closed unital algebra. -/
theorem extract_product_with_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Y T L X Z : E →L[ℂ] E) (p : Seminorm ℂ (E →L[ℂ] E))
    (s : List ι) (q : ι → ℕ) (F B : ι → E →L[ℂ] E) (w : ι → ℂ)
    (hco : s.Pairwise fun i j => (q i).Coprime (q j))
    (hF : ∀ i ∈ s, IsRotationComponent Y (q i) (F i) (w i) (B i))
    {h : ℕ} (hh : h.Coprime (s.map q).prod) (hZ : Commute Z Y)
    (hL : ∀ A, p (Y ^ h * A) = p A) (hR : ∀ A, p (A * Y ^ h) = p A)
    (hm : L ∈ (Algebra.adjoin ℂ ({Y ^ h, T} : Set (E →L[ℂ] E))).topologicalClosure)
    (hc : Commute L (Y ^ h)) (hx : L * (Z * (s.map B).prod) = X)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ A, p (L * A) ≤ C * p A)
    {δ : ℝ} (ht : p (T - Z * (s.map F).prod) ≤ δ) :
    ∃ V ∈ (Algebra.adjoin ℂ ({Y ^ h, T} : Set (E →L[ℂ] E))).topologicalClosure,
      p (V - (Y ^ h) ^ ((s.map q).prod - 1) * X) ≤ C * δ := by
  have H := ((IsRotationComponent.list_prod s q F w B hco hF).mul_left hZ).shift_pow hh
  obtain ⟨hD, κ, t, j, ξ, G, hj, hr, hs, hcov, _, hB, hT⟩ := H
  exact extract_with_error (Y ^ h) T L X p hD t j hj ξ G hr hs hcov hL hR hm hc
    (by rw [hB, hx]) hC hb (by rw [hT]; exact ht)

end Shifts
