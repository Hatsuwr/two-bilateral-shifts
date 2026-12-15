import Shifts.ConcreteCircle

/-! The scalar Hardy filtration on the normalized concrete Hilbert space.
Transport by a matrix-valued unitary is independent of these facts. -/

noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace Topology

namespace Shifts

local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

abbrev CircleL2 := Lp ℂ 2 circleHaar
abbrev circleFourierBasis : HilbertBasis ℤ ℂ CircleL2 := fourierBasis

def haarHardyLevel (l : ℤ) : Submodule ℂ CircleL2 where
  carrier := {f | ∀ k : ℤ, k < l → ⟪circleFourierBasis k, f⟫_ℂ = 0}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg k hk
    rw [inner_add_right, hf k hk, hg k hk, add_zero]
  smul_mem' := by
    intro a f hf k hk
    rw [inner_smul_right, hf k hk, mul_zero]

theorem mem_haarHardyLevel (l : ℤ) (f : CircleL2) :
    f ∈ haarHardyLevel l ↔ ∀ k : ℤ, k < l → ⟪circleFourierBasis k, f⟫_ℂ = 0 :=
  Iff.rfl

theorem haarHardyLevel_closed (l : ℤ) : IsClosed (haarHardyLevel l : Set CircleL2) := by
  have h (k : {k : ℤ // k < l}) :
      IsClosed {f : CircleL2 | ⟪circleFourierBasis k.1, f⟫_ℂ = 0} :=
    isClosed_eq (innerSL ℂ (circleFourierBasis k.1)).continuous continuous_const
  convert isClosed_iInter h using 1
  ext f
  change (f ∈ haarHardyLevel l) ↔ _
  simp only [mem_haarHardyLevel, Set.mem_iInter, Set.mem_setOf_eq, Subtype.forall]

theorem haarHardyLevel_anti : Antitone haarHardyLevel := by
  intro l j hlj f hf k hk
  exact hf k (hk.trans_le hlj)

theorem circleFourierBasis_in_haarHardy {l j : ℤ} (h : l ≤ j) :
    circleFourierBasis j ∈ haarHardyLevel l := by
  intro k hk
  exact circleFourierBasis.orthonormal.2 (ne_of_lt (hk.trans_le h))

theorem haarHardyLevel_separated (f : CircleL2)
    (hf : ∀ n : ℕ, f ∈ haarHardyLevel n) : f = 0 := by
  apply circleFourierBasis.repr.injective
  ext k
  have hi : k < ((k.natAbs + 1 : ℕ) : ℤ) := by omega
  rw [map_zero]
  change circleFourierBasis.repr f k = 0
  rw [HilbertBasis.repr_apply_apply]
  exact hf (k.natAbs + 1) k hi

theorem haarHardyLevel_shift (l : ℤ) (f : CircleL2) (hf : f ∈ haarHardyLevel l) :
    circleFourierUnitary (p := 2) f ∈ haarHardyLevel (l + 1) := by
  intro k hk
  have hs : circleFourierUnitary (p := 2) (circleFourierBasis (k - 1)) =
      circleFourierBasis k := by
    simp only [coe_fourierBasis, circleFourierUnitary_shift, sub_add_cancel]
  rw [← hs, LinearIsometryEquiv.inner_map_map]
  exact hf (k - 1) (by omega)

theorem haarHardyLevel_dense :
    Dense {f : CircleL2 | ∃ n : ℕ, f ∈ haarHardyLevel (-(n : ℤ))} := by
  intro f
  let A : Set CircleL2 := {y | ∃ n : ℕ, y ∈ haarHardyLevel (-(n : ℤ))}
  change f ∈ closure A
  refine isClosed_closure.mem_of_tendsto (circleFourierBasis.hasSum_repr f) ?_
  apply Eventually.of_forall
  intro s
  apply subset_closure
  let n := ∑ k ∈ s, Int.natAbs k
  refine ⟨n, (haarHardyLevel (-(n : ℤ))).sum_mem ?_⟩
  intro k hk
  apply (haarHardyLevel (-(n : ℤ))).smul_mem
  apply circleFourierBasis_in_haarHardy
  have h : k.natAbs ≤ n := Finset.single_le_sum (f := Int.natAbs) (fun _ _ => Nat.zero_le _) hk
  omega

theorem haarHardyLevel_witness (l : ℤ) :
    ∃ f ∈ haarHardyLevel l, f ∈ (haarHardyLevel (l + 1))ᗮ ∧ f ≠ 0 := by
  refine ⟨circleFourierBasis l, circleFourierBasis_in_haarHardy le_rfl,
    (Submodule.mem_orthogonal' _ _).2 ?_, ?_⟩
  · exact fun g hg => hg l (by omega)
  · intro h
    have hn := circleFourierBasis.orthonormal.1 l
    simp [h] at hn

end Shifts
