import Shifts.B3Increment

/-! Exact analytic left corrections for the constant and linear frequencies. -/
noncomputable section
namespace Shifts.B3
open Filter Set
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {S U V W X : E ≃ₗᵢ[ℂ] E} {e : E} {q d D : ℕ} {c t ω : ℂ}

abbrev poly (S : E ≃ₗᵢ[ℂ] E) :=
  (Algebra.adjoin ℂ ({op S} : Set (E →L[ℂ] E))).topologicalClosure

theorem generator (S : E ≃ₗᵢ[ℂ] E) : op S ∈ poly S :=
  Subalgebra.le_topologicalClosure _ (Algebra.subset_adjoin (mem_singleton _))

theorem poly_comm {L : E →L[ℂ] E} (hl : L ∈ poly S) : Commute L (op S) := by
  have hc : IsClosed {A : E →L[ℂ] E | A * op S = op S * A} :=
    isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
  change L ∈ closure (Algebra.adjoin ℂ ({op S} : Set (E →L[ℂ] E)) : Set (E →L[ℂ] E)) at hl
  refine closure_minimal (t := {A : E →L[ℂ] E | A * op S = op S * A})
    (s := (Algebra.adjoin ℂ ({op S} : Set (E →L[ℂ] E)) : Set (E →L[ℂ] E))) ?_ hc hl
  intro A ha
  change A ∈ Algebra.adjoin ℂ ({op S} : Set (E →L[ℂ] E)) at ha
  change Commute A (op S)
  induction ha using Algebra.adjoin_induction with
  | mem A h => rw [mem_singleton_iff.mp h]
  | algebraMap z => exact Algebra.commutes z _
  | add _ _ _ _ h g => exact h.add_left g
  | mul _ _ _ _ h g => exact h.mul_left g

theorem transport {L : E →L[ℂ] E} (hl : L ∈ poly S)
    (hx : op X * op S = ω • (op S * op X)) :
    op X * L * op X.symm ∈ poly S := by
  let f := fun A : E →L[ℂ] E => op X * A * op X.symm
  have hc : Continuous f := (continuous_const.mul continuous_id).mul continuous_const
  have hh : IsClosed (poly S : Set (E →L[ℂ] E)) := Subalgebra.isClosed_topologicalClosure _
  change L ∈ closure (Algebra.adjoin ℂ ({op S} : Set (E →L[ℂ] E)) : Set (E →L[ℂ] E)) at hl
  refine closure_minimal (s := (Algebra.adjoin ℂ ({op S} : Set (E →L[ℂ] E)) : Set (E →L[ℂ] E)))
    ?_ (hh.preimage hc) hl
  intro A ha
  change A ∈ Algebra.adjoin ℂ ({op S} : Set (E →L[ℂ] E)) at ha
  change op X * A * op X.symm ∈ poly S
  induction ha using Algebra.adjoin_induction with
  | mem A h =>
    rw [mem_singleton_iff.mp h, hx, smul_mul_assoc, mul_assoc, cancel, mul_one]
    exact (poly S).smul_mem (generator S) _
  | algebraMap z =>
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc, cancel]
    exact (poly S).smul_mem (poly S).one_mem _
  | add _ _ _ _ h g =>
    rw [mul_add, add_mul]
    exact (poly S).add_mem h g
  | mul A B _ _ h g =>
    have h' := (poly S).mul_mem h g
    rw [← mul_assoc, ← mul_assoc, mul_assoc _ (op X.symm),
      cancel', mul_one, mul_assoc (op X) A] at h'
    exact h'

def Good (S W : E ≃ₗᵢ[ℂ] E) (D : ℕ) (A : E →L[ℂ] E) : Prop :=
  ∃ (ξ : ℂ) (B L : E →L[ℂ] E), IsRotationComponent (op S) D (op W) ξ B ∧
    L ∈ poly S ∧ L * B = A

theorem Good.mul {p : ℕ} {A : E →L[ℂ] E} (g : Good S W D (op X))
    (g' : Good S V p A) (hc : D.Coprime p)
    (hx : op X * op S = ω • (op S * op X)) :
    Good S (W * V) (D*p) (op X * A) := by
  obtain ⟨u, B, L, hb, hl, he⟩ := g
  obtain ⟨v, C, K, hc', hk, rfl⟩ := g'
  refine ⟨u*v, B*C, op X * K * op X.symm * L, hb.mul hc' hc,
    (poly S).mul_mem (transport hk hx) hl, ?_⟩
  rw [mul_assoc _ L, ← mul_assoc L, he, ← mul_assoc, mul_assoc _ (op X.symm),
    cancel', mul_one, mul_assoc]

theorem good_initial (S : E ≃ₗᵢ[ℂ] E) : Good S S 1 (op S) := by
  have h := (IsRotationComponent.one (op S)).mul_left (Commute.refl (op S))
  rw [mul_one] at h
  exact ⟨1, op S, 1, h, (poly S).one_mem, one_mul _⟩

theorem denominator [CompleteSpace E] {H : E →L[ℂ] E} (hm : H ∈ poly S) (hs : ‖t • H‖ < 1) :
    ∃ L ∈ poly S, L * (1 - t • H) = 1 ∧ (1 - t • H) * L = 1 := by
  let a := Units.oneSub _ hs
  refine ⟨(a⁻¹).val, ?_, a.inv_mul, a.mul_inv⟩
  have hc : IsClosed (poly S : Set (E →L[ℂ] E)) := Subalgebra.isClosed_topologicalClosure _
  apply hc.mem_of_tendsto (summable_geometric_of_norm_lt_one hs).hasSum
  exact Eventually.of_forall fun s =>
    (poly S).sum_mem fun i _ => (poly S).pow_mem ((poly S).smul_mem hm _) i

theorem strict (U : E ≃ₗᵢ[ℂ] E) (ht : ‖t‖ < 1) : ‖t • op U‖ < 1 := by
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg t) ?_) ht
  intro x
  change ‖t • U x‖ ≤ ‖t‖ * ‖x‖
  rw [norm_smul, U.norm_map]

theorem disk_left {M : E →L[ℂ] E}
    (hv : op V * (1 - t • op U) = t • (1 : E →L[ℂ] E) - op U)
    (h : M * (1 - t • op U) = 1) (h' : (1 - t • op U) * M = 1) :
    op V = M * (t • (1 : E →L[ℂ] E) - op U) := by
  have hc : Commute (1 - t • op U) (t • (1 : E →L[ℂ] E) - op U) :=
    (Commute.one_left _).sub_left (((Commute.one_right _).smul_right t).sub_right
      (Commute.refl (op U)) |>.smul_left t)
  calc
    op V = op V * ((1 - t • op U) * M) := by rw [h', mul_one]
    _ = M * ((1 - t • op U) * (t • (1 : E →L[ℂ] E) - op U)) * M := by
      rw [← mul_assoc, hv, ← mul_assoc M, h, one_mul]
    _ = _ := by rw [hc.eq, mul_assoc, mul_assoc, h', mul_one]

end Shifts.B3
