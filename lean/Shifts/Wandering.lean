import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Wandering spaces for the restriction of a unitary

The geometric part of Sections 4 and 5.  All assertions below hold for a
unitary on any complex Hilbert space.  No spectral representation is assumed.
-/

noncomputable section
open scoped ComplexInnerProductSpace

namespace Shifts.Wold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (Y : E ≃ₗᵢ[ℂ] E) (M : Submodule ℂ E)

/-- The orthogonal difference of M and Y M. -/
def wander : Submodule ℂ E := M ⊓ (M.map (Y.toLinearEquiv : E →ₗ[ℂ] E))ᗮ

theorem mem_wander {v : E} :
    v ∈ wander Y M ↔ v ∈ M ∧ ∀ x ∈ M, ⟪Y x, v⟫ = 0 := by
  constructor
  · intro hv
    exact ⟨hv.1, fun x hx => hv.2 _ (Submodule.mem_map_of_mem hx)⟩
  · rintro ⟨hv, ho⟩
    refine ⟨hv, ?_⟩
    rintro x ⟨y, hy, rfl⟩
    exact ho y hy

theorem pow_mem (hi : ∀ x ∈ M, Y x ∈ M) {x : E} (hx : x ∈ M) (n : ℕ) :
    (Y ^ n) x ∈ M := by
  induction n with
  | zero => simpa using hx
  | succ n hn =>
    rw [pow_succ']
    exact hi _ hn

/-- An earlier wandering level is orthogonal to any later translate of M. -/
theorem inner_translate_zero_of_lt (hi : ∀ x ∈ M, Y x ∈ M) {x y : E}
    (hx : x ∈ wander Y M) (hy : y ∈ M) {i j : ℤ} (hij : i < j) :
    ⟪(Y ^ i) x, (Y ^ j) y⟫ = 0 := by
  let n := (j - i - 1).toNat
  have h : j = i + ((n + 1 : ℕ) : ℤ) := by unfold n; omega
  rw [h, zpow_add, zpow_natCast, pow_succ', LinearIsometryEquiv.coe_mul,
    Function.comp_apply, LinearIsometryEquiv.inner_map_map, inner_eq_zero_symm]
  exact ((mem_wander Y M).mp hx).2 _ (pow_mem Y M hi hy n)

/-- Distinct integer translates of the entire wandering space are orthogonal. -/
theorem inner_translate_zero (hi : ∀ x ∈ M, Y x ∈ M) {x y : E}
    (hx : x ∈ wander Y M) (hy : y ∈ wander Y M) {i j : ℤ} (hij : i ≠ j) :
    ⟪(Y ^ i) x, (Y ^ j) y⟫ = 0 := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact inner_translate_zero_of_lt Y M hi hx hy.1 h
  · rw [inner_eq_zero_symm]
    exact inner_translate_zero_of_lt Y M hi hy hx.1 h

variable [CompleteSpace E]

/-- Every vector of M splits into a vector of Y M and a wandering vector. -/
theorem split (hc : IsClosed (M : Set E)) (hi : ∀ x ∈ M, Y x ∈ M)
    {v : E} (hv : v ∈ M) :
    ∃ y ∈ M, ∃ w ∈ wander Y M, v = Y y + w := by
  letI : CompleteSpace M := hc.completeSpace_coe
  obtain ⟨z, ⟨y, hy, rfl⟩, w, hw, he⟩ :=
    (M.map (Y.toLinearEquiv : E →ₗ[ℂ] E)).exists_add_mem_mem_orthogonal v
  have hw' : w ∈ M := by
    rw [he] at hv
    exact (M.add_mem_iff_right (hi y hy)).mp hv
  exact ⟨y, hy, w, ⟨hw', hw⟩, he⟩

/-- A nonreducing closed invariant subspace has a unit wandering vector. -/
theorem exists_wandering (hc : IsClosed (M : Set E)) (hi : ∀ x ∈ M, Y x ∈ M)
    (hn : ¬ ∀ x ∈ M, Y.symm x ∈ M) :
    ∃ x ∈ wander Y M, ‖x‖ = 1 ∧
      ∀ i j : ℤ, i ≠ j → ⟪(Y ^ i) x, (Y ^ j) x⟫ = 0 := by
  push_neg at hn
  obtain ⟨v, hv, hnv⟩ := hn
  obtain ⟨y, hy, w, hw, he⟩ := split Y M hc hi hv
  have hw0 : w ≠ 0 := by
    intro h
    apply hnv
    simpa [he, h] using hy
  let x := (‖w‖ : ℂ)⁻¹ • w
  have hx : x ∈ wander Y M := (wander Y M).smul_mem _ hw
  refine ⟨x, hx, ?_, fun _ _ hij => inner_translate_zero Y M hi hx hx hij⟩
  simp [x, norm_smul, hw0]


section
omit [CompleteSpace E]

/-- The decreasing intersection of the forward images of M. -/
def tail : Submodule ℂ E :=
  ⨅ n : ℕ, M.map ((Y ^ n).toLinearEquiv : E →ₗ[ℂ] E)

/-- The algebraic sum of the nonnegative translates of the wandering space. -/
def forward : Submodule ℂ E :=
  ⨆ n : ℕ, (wander Y M).map ((Y ^ n).toLinearEquiv : E →ₗ[ℂ] E)

/-- The algebraic sum of all integer translates of the wandering space. -/
def bilateral : Submodule ℂ E :=
  ⨆ i : ℤ, (wander Y M).map ((Y ^ i).toLinearEquiv : E →ₗ[ℂ] E)

theorem mem_tail {x : E} :
    x ∈ tail Y M ↔ ∀ n : ℕ, ∃ y ∈ M, (Y ^ n) y = x := by
  rw [tail, Submodule.mem_iInf]
  rfl

theorem tail_le : tail Y M ≤ M := by
  intro x hx
  obtain ⟨y, hy, he⟩ := (mem_tail Y M).mp hx 0
  simpa [← he] using hy

theorem tail_invariant (hi : ∀ x ∈ M, Y x ∈ M) {x : E} (hx : x ∈ tail Y M) :
    Y x ∈ tail Y M := by
  refine (mem_tail Y M).mpr ?_
  intro n
  obtain ⟨y, hy, rfl⟩ := (mem_tail Y M).mp hx n
  refine ⟨Y y, hi y hy, ?_⟩
  change (Y ^ n * Y) y = (Y * Y ^ n) y
  rw [← pow_succ, ← pow_succ']

theorem tail_symm_invariant {x : E} (hx : x ∈ tail Y M) :
    Y.symm x ∈ tail Y M := by
  refine (mem_tail Y M).mpr ?_
  intro n
  obtain ⟨y, hy, rfl⟩ := (mem_tail Y M).mp hx (n+1)
  exact ⟨y, hy, by simp [pow_succ']⟩

theorem le_tail {K : Submodule ℂ E} (hK : K ≤ M)
    (hinv : ∀ x ∈ K, Y.symm x ∈ K) : K ≤ tail Y M := by
  intro x hx
  refine (mem_tail Y M).mpr fun n =>
    ⟨_, hK (pow_mem Y.symm K hinv hx n), ?_⟩
  change (Y ^ n * Y⁻¹ ^ n) x = x
  rw [inv_pow, mul_inv_cancel]
  rfl

theorem forward_le (hi : ∀ x ∈ M, Y x ∈ M) : forward Y M ≤ M := by
  refine iSup_le fun n => ?_
  rintro _ ⟨x, hx, rfl⟩
  exact pow_mem Y M hi hx.1 n

theorem mem_forward_orthogonal {x : E} :
    x ∈ (forward Y M)ᗮ ↔ ∀ n : ℕ, ∀ w ∈ wander Y M, ⟪(Y ^ n) w, x⟫ = 0 := by
  rw [forward, ← Submodule.iInf_orthogonal, Submodule.mem_iInf]
  constructor
  · exact fun h n w hw => h n _ (Submodule.mem_map_of_mem hw)
  · intro h n
    rintro _ ⟨w, hw, rfl⟩
    exact h n w hw

theorem tail_orthogonal : tail Y M ≤ (forward Y M)ᗮ := by
  intro x hx
  refine (mem_forward_orthogonal Y M).mpr ?_
  intro n w hw
  obtain ⟨y, hy, rfl⟩ := (mem_tail Y M).mp hx (n+1)
  rw [pow_succ, LinearIsometryEquiv.coe_mul, Function.comp_apply,
    LinearIsometryEquiv.inner_map_map, inner_eq_zero_symm]
  exact ((mem_wander Y M).mp hw).2 y hy

end

/-- The tail is exactly the part of M orthogonal to every forward wandering level. -/
theorem tail_eq_inf (hc : IsClosed (M : Set E)) (hi : ∀ x ∈ M, Y x ∈ M) :
    tail Y M = M ⊓ (forward Y M)ᗮ := by
  refine le_antisymm (le_inf (tail_le Y M) (tail_orthogonal Y M)) ?_
  intro x hx
  apply (mem_tail Y M).mpr
  intro n
  induction n with
  | zero => exact ⟨x, hx.1, by simp⟩
  | succ n ih =>
    obtain ⟨y, hy, he⟩ := ih
    obtain ⟨z, hz, w, hw, hyw⟩ := split Y M hc hi hy
    have h := (mem_forward_orthogonal Y M).mp hx.2 n w hw
    rw [← he, LinearIsometryEquiv.inner_map_map, hyw, inner_add_right,
      inner_eq_zero_symm.mpr (((mem_wander Y M).mp hw).2 z hz), zero_add] at h
    have hw0 := inner_self_eq_zero.mp h
    refine ⟨z, hz, ?_⟩
    rw [pow_succ, LinearIsometryEquiv.coe_mul, Function.comp_apply, ← he, hyw, hw0, add_zero]

/-- Wold decomposition. The second summand is the closed span of the mutually
orthogonal nonnegative translates described by inner_translate_zero. -/
theorem decomposition (hc : IsClosed (M : Set E)) (hi : ∀ x ∈ M, Y x ∈ M) :
    M = tail Y M ⊔ (forward Y M).topologicalClosure ∧
    tail Y M ≤ (forward Y M).topologicalClosureᗮ := by
  let K := (forward Y M).topologicalClosure
  have hK : K ≤ M := (forward Y M).topologicalClosure_minimal (forward_le Y M hi) hc
  constructor
  · refine le_antisymm ?_ (sup_le (tail_le Y M) hK)
    intro x hx
    obtain ⟨y, hy, z, hz, he⟩ := K.exists_add_mem_mem_orthogonal x
    have hzM : z ∈ M := by
      rw [he] at hx
      exact (M.add_mem_iff_right (hK hy)).mp hx
    rw [tail_eq_inf Y M hc hi]
    exact Submodule.mem_sup.mpr
      ⟨z, ⟨hzM, Submodule.orthogonal_le (forward Y M).le_topologicalClosure hz⟩,
        y, hy, by rw [add_comm, he]⟩
  · rw [← Submodule.orthogonal_orthogonal_eq_closure,
      Submodule.orthogonal_orthogonal]
    exact tail_orthogonal Y M


/-- In the pure case, the wandering translates generate M densely. -/
theorem pure (hc : IsClosed (M : Set E)) (hi : ∀ x ∈ M, Y x ∈ M)
    (ht : tail Y M = ⊥) : (forward Y M).topologicalClosure = M := by
  simpa [ht] using (decomposition Y M hc hi).1.symm

/-- The full translates span when M is pure and its inverse translates exhaust E. -/
theorem bilateral_dense (hc : IsClosed (M : Set E)) (hi : ∀ x ∈ M, Y x ∈ M)
    (ht : tail Y M = ⊥) (hd : Dense {x : E | ∃ n : ℕ, (Y ^ n) x ∈ M}) :
    Dense (bilateral Y M : Set E) := by
  have incl : {x : E | ∃ n : ℕ, (Y ^ n) x ∈ M} ⊆
      ((bilateral Y M).topologicalClosure : Set E) := by
    rintro x ⟨n, hn⟩
    change x ∈ (bilateral Y M).topologicalClosure
    rw [← Submodule.orthogonal_orthogonal_eq_closure]
    intro z hz
    have horth : (Y ^ n) z ∈ (forward Y M)ᗮ := by
      apply (mem_forward_orthogonal Y M).mpr
      intro k w hw
      have h := hz ((Y ^ ((k : ℤ) - n)) w)
        (show (Y ^ ((k : ℤ) - n)) w ∈ bilateral Y M from
          (le_iSup (fun i : ℤ =>
            (wander Y M).map ((Y ^ i).toLinearEquiv : E →ₗ[ℂ] E)) ((k : ℤ) - n))
              (Submodule.mem_map_of_mem hw))
      have eq : Y ^ n * Y ^ ((k : ℤ) - n) = Y ^ k := by
        rw [← zpow_natCast, ← zpow_add, add_sub_cancel, zpow_natCast]
      rw [← eq, LinearIsometryEquiv.coe_mul, Function.comp_apply,
        LinearIsometryEquiv.inner_map_map]
      exact h
    rw [← pure Y M hc hi ht, ← Submodule.orthogonal_orthogonal_eq_closure] at hn
    rw [← (Y ^ n).inner_map_map]
    exact hn _ horth
  have h := hd.mono incl
  rw [Submodule.topologicalClosure_coe, dense_iff_closure_eq, closure_closure] at h
  exact dense_iff_closure_eq.mpr h

/-- Intrinsic bilateral shift criterion, with a specified wandering subspace K. -/
def IsBilateralWith (K : Submodule ℂ E) : Prop :=
  IsClosed (K : Set E) ∧
  (∀ x ∈ K, ∀ y ∈ K, ∀ i j : ℤ, i ≠ j → ⟪(Y ^ i) x, (Y ^ j) y⟫ = 0) ∧
  Dense (↑(⨆ i : ℤ, K.map ((Y ^ i).toLinearEquiv : E →ₗ[ℂ] E)) : Set E)

/-- The bilateral-shift argument of Section 5. The filtration need not be formed
from the powers of Y. Only one-sided level advance is required. -/
theorem from_filtration (D : ℤ → Submodule ℂ E)
    (hc : IsClosed (D 0 : Set E)) (hdec : ∀ i, D (i+1) ≤ D i)
    (hstep : ∀ i, ∀ x ∈ D i, Y x ∈ D (i+1))
    (hsep : ∀ x : E, (∀ n : ℕ, x ∈ D n) → x = 0)
    (hd : Dense {x : E | ∃ n : ℕ, x ∈ D (-(n : ℤ))}) :
    IsBilateralWith Y (wander Y (D 0)) := by
  have hi : ∀ x ∈ D 0, Y x ∈ D 0 := fun x hx => hdec _ (hstep _ x hx)
  have hpow : ∀ (n : ℕ) (i : ℤ), ∀ x ∈ D i, (Y ^ n) x ∈ D (i + n) := by
    intro n
    induction n with
    | zero => intro i x hx; simpa using hx
    | succ n ih =>
      intro i x hx
      rw [Nat.cast_succ, ← add_assoc, pow_succ']
      exact hstep _ _ (ih i x hx)
  have ht : tail Y (D 0) = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    rw [Submodule.mem_bot]
    apply hsep
    intro n
    obtain ⟨y, hy, rfl⟩ := (mem_tail Y (D 0)).mp hx n
    simpa using hpow n 0 y hy
  have hd' : Dense {x : E | ∃ n : ℕ, (Y ^ n) x ∈ D 0} := by
    apply hd.mono
    rintro x ⟨n, hx⟩
    exact ⟨n, by simpa using hpow n _ x hx⟩
  refine ⟨?_, fun _ hx _ hy _ _ hij => inner_translate_zero Y (D 0) hi hx hy hij,
    bilateral_dense Y (D 0) hc hi ht hd'⟩
  exact hc.inter (Submodule.isClosed_orthogonal _)



omit [CompleteSpace E] in
/-- A nonzero wandering vector cannot be in the range of t - Y on M when
|t| < 1. This bypasses the reproducing-kernel series in Section 5. -/
theorem not_blaschke_image {w : E} (hw : w ∈ wander Y M) (h0 : w ≠ 0)
    {t : ℂ} (ht : ‖t‖ < 1) {v : E} (hv : v ∈ M) :
    t • v - Y v ≠ w := by
  intro he
  have eq : t • v = Y v + w := by rw [add_comm]; exact sub_eq_iff_eq_add.mp he
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (Y v) w (((mem_wander Y M).mp hw).2 v hv)
  rw [← eq, norm_smul, Y.norm_map] at h
  have hv' : ‖t‖ * ‖v‖ ≤ ‖v‖ := mul_le_of_le_one_left (norm_nonneg v) ht.le
  have hle := pow_le_pow_left₀ (mul_nonneg (norm_nonneg t) (norm_nonneg v)) hv' 2
  simp only [← sq] at h
  rw [h] at hle
  exact (not_le_of_gt (lt_add_of_pos_right _ (sq_pos_of_pos (norm_pos_iff.mpr h0)))) hle

/-- Every proper inclusion of closed subspaces supplies a unit defect vector. -/
theorem exists_unit_defect {K : Submodule ℂ E} (hc : IsClosed (K : Set E))
    (hlt : K < M) : ∃ w ∈ M ⊓ Kᗮ, ‖w‖ = 1 := by
  letI : CompleteSpace K := hc.completeSpace_coe
  obtain ⟨v, hv, hvK⟩ := Set.not_subset.mp
    (show ¬ (M : Set E) ⊆ K from hlt.2)
  obtain ⟨y, hy, z, hz, he⟩ := K.exists_add_mem_mem_orthogonal v
  have hzM : z ∈ M := by
    rw [he] at hv
    exact (M.add_mem_iff_right (hlt.le hy)).mp hv
  have h0 : z ≠ 0 := by
    intro h
    exact hvK (by simpa [he, h] using hy)
  exact ⟨(‖z‖ : ℂ)⁻¹ • z, (M ⊓ Kᗮ : Submodule ℂ E).smul_mem _ ⟨hzM, hz⟩,
    by simp [norm_smul, h0]⟩

/-- A strictly decreasing sequence of closed ranges between M and Y M
forces infinite dimension of the wandering space. -/
theorem infinite_wander_of_nested (K : ℕ → Submodule ℂ E)
    (hc : ∀ n, IsClosed (K n : Set E)) (h0 : K 0 ≤ M)
    (hd : ∀ n, K (n+1) < K n)
    (hbot : ∀ n, ∀ x ∈ M, Y x ∈ K n) :
    ¬ FiniteDimensional ℂ (wander Y M) := by
  have ha := antitone_nat_of_succ_le (fun n => (hd n).le)
  choose w hw hnorm using fun n => exists_unit_defect (K n) (hc _) (hd n)
  have hmem : ∀ n, w n ∈ wander Y M := by
    intro n
    apply (mem_wander Y M).mpr
    exact ⟨h0 (ha (Nat.zero_le n) (hw n).1),
      fun x hx => (hw n).2 _ (hbot _ x hx)⟩
  have horth : ∀ i j : ℕ, i < j → ⟪w j, w i⟫ = 0 := by
    intro i j hij
    exact (hw i).2 _ (ha hij (hw j).1)
  let f : ℕ → wander Y M := fun n => ⟨w n, hmem n⟩
  have ho : Orthonormal ℂ f := by
    refine ⟨hnorm, ?_⟩
    intro i j hij
    change ⟪w i, w j⟫ = 0
    rcases lt_or_gt_of_ne hij with h | h
    · exact inner_eq_zero_symm.mpr (horth i j h)
    · exact horth j i h
  intro hfin
  exact Module.Finite.not_linearIndependent_of_infinite f ho.linearIndependent

open Filter Topology

/-- Infinite defect for a strong limit of a product of disk automorphisms.
R n represents the finite products, including any initial shift.  The
factorization assumption records that R (n+1) is R n times (t - U)
applied after an operator carrying M to M. -/
theorem infinite_wander_of_product (hc : IsClosed (M : Set E))
    (R U : ℕ → E ≃ₗᵢ[ℂ] E) (t : ℕ → ℂ)
    (h0 : ∀ x ∈ M, R 0 x ∈ M) (hu : ∀ n, ∀ x ∈ M, U n x ∈ M)
    (ht : ∀ n, ‖t n‖ < 1)
    (hw : ∀ n, ∃ w ∈ wander (U n) M, w ≠ 0)
    (hfactor : ∀ n, ∀ v ∈ M, ∃ u ∈ M, R (n+1) v = R n (t n • u - U n u))
    (hlim : ∀ x ∈ M, Tendsto (fun n => R n x) atTop (𝓝 (Y x))) :
    ¬ FiniteDimensional ℂ (wander Y M) := by
  let K : ℕ → Submodule ℂ E := fun n => M.map ((R n).toLinearEquiv : E →ₗ[ℂ] E)
  have hcl : ∀ n, IsClosed (K n : Set E) := fun n =>
    (R n).toHomeomorph.isClosedMap _ hc
  have hd : ∀ n, K (n+1) < K n := by
    intro n
    constructor
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨u, huM, he⟩ := hfactor n v hv
      exact ⟨_, M.sub_mem (M.smul_mem _ huM) (hu n _ huM), he.symm⟩
    · intro hle
      obtain ⟨w, hwM, hw0⟩ := hw n
      obtain ⟨v, hv, he⟩ := hle (show R n w ∈ K n from ⟨w, hwM.1, rfl⟩)
      obtain ⟨u, huM, he'⟩ := hfactor n v hv
      exact not_blaschke_image (U n) M hwM hw0 (ht n) huM
        ((R n).injective (he'.symm.trans he))
  refine infinite_wander_of_nested Y M K hcl ?_ hd ?_
  · rintro _ ⟨v, hv, rfl⟩
    exact h0 _ hv
  · intro n x hx
    have ha := antitone_nat_of_succ_le (fun i => (hd i).le)
    apply (hcl n).mem_of_tendsto (hlim x hx)
    exact (eventually_ge_atTop n).mono fun i hi => ha hi ⟨x, hx, rfl⟩

end Shifts.Wold

