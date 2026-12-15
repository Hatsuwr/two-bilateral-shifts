import Shifts.A2ScalarAdjoin
import Shifts.A2NonUnitalEventuallyRestricted

noncomputable section
set_option maxHeartbeats 2500000
namespace Shifts.A2NonUnitalCarrierEndpoint
open Filter
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {k r : ℕ}

/-- No contractivity of a unitalized successor map is used. The finite
detectors extend in the nonunital family and the identity is added only
for the final ambient algebra. -/
theorem separation
    (K : ℕ → Submodule ℂ E) [∀ j, CompleteSpace (K j)]
    (hmono : Monotone K) (hdense : Dense ((⨆ j, K j : Submodule ℂ E) : Set E))
    (L : ∀ j, NonUnitalSubalgebra ℂ (K j →L[ℂ] K j))
    (S : ∀ j, L j → L (j+1))
    (hS : ∀ j (C : L j) (x : K j),
      ((S j C : K (j+1) →L[ℂ] K (j+1)) ⟨x.1,hmono (Nat.le_succ j) x.2⟩ : E) =
      ((C : K j →L[ℂ] K j) x : E))
    (hSn : ∀ j (C : L j), ‖(S j C : K (j+1) →L[ℂ] K (j+1))‖ ≤ ‖(C : K j →L[ℂ] K j)‖)
    (d e : ∀ j, Fin r → K j) (δ η : ℕ → ℝ)
    (hδ : Summable δ) (hη : Summable η)
    (hsmallD : (∑' j, δ j) < 1) (hsmallE : (∑' j, η j) < ‖a3StageTuple (e 0)‖)
    (horth : Orthonormal ℂ (fun i => (d 0 i : E)))
    (hstepD : ∀ j, dist (a3StageTuple (d j)) (a3StageTuple (d (j+1))) ≤ δ j)
    (hstepE : ∀ j, dist (a3StageTuple (e j)) (a3StageTuple (e (j+1))) ≤ η j)
    (horthPath : ∀ j, (∑ i, ⟪d j i,e j i⟫_ℂ) = 0)
    (hpair : ∀ j C, C ∈ L j → (∑ i, ⟪C (d j i),e j i⟫_ℂ) = 0)
    (htest : ∀ (m n : ℕ), m = k → ∀ (X : Fin m → E) (Y : Fin n → E),
      Orthonormal ℂ X → Orthonormal ℂ Y → ∀ w : Fin m × Fin n → ℂ,
      (∑ p, ‖w p‖^2) = 1 → ∃ μ : ℝ, 0 < μ ∧
        ∀ᶠ j in atTop, ∃ C ∈ L j, ‖C‖ ≤ 1 ∧
          μ ≤ (a3WeightedPair w C (fun i => (K j).orthogonalProjection (X i))
            (fun i => (K j).orthogonalProjection (Y i))).re) :
    ∃ W : Subalgebra ℂ (E →L[ℂ] E), wotClosure (W : Set (E →L[ℂ] E)) = W ∧
      TransitiveAt (W : Set (E →L[ℂ] E)) k ∧ ¬ TransitiveAt (W : Set (E →L[ℂ] E)) r := by
  let N := a2NonUnitalEventuallyRestricted K L
  let A := A2ScalarAdjoin.addScalars N
  refine a3_wot_closed_separation_from_finite_stage_paths A K hmono
    (fun x _ => hdense x) (fun j => L j) ?_
    (fun j => a3StageTuple (d j)) (fun j => a3StageTuple (e j))
    δ η hδ hη hsmallD hsmallE ?_ hstepD hstepE ?_ htest
  · intro j C hC hcn
    obtain ⟨B,hB,hBn,hBC⟩ := a2_nonUnitalEventuallyRestricted_lift_of_successors
      K L hmono hdense S hS hSn j C hC hcn
    exact ⟨B,A2ScalarAdjoin.sub_mem_addScalars N hB,hBn,hBC⟩
  · simpa only [a3StageTuple] using horth
  · intro B hB
    obtain ⟨c,C,hC,rfl⟩ := hB
    have hz := a3_eventual_pair_of_stage_restrictions K (fun j => L j) d e C
      ((a2_mem_nonUnitalEventuallyRestricted K L C).mp hC) hpair
    filter_upwards [hz] with j hj
    have h1 : ⟪a3StageTuple (d j),a3StageTuple (e j)⟫_ℂ = 0 := by
      rw [PiLp.inner_apply]
      simpa [a3StageTuple] using horthPath j
    have hadd : a3TupleAction (algebraMap ℂ (E →L[ℂ] E) c + C) (a3StageTuple (d j)) =
        c • a3StageTuple (d j) + a3TupleAction C (a3StageTuple (d j)) := by
      apply (WithLp.equiv 2 _).injective
      funext i
      simp [a3TupleAction]
    rw [hadd,inner_add_left,inner_smul_left,h1,hj,mul_zero,add_zero]

end Shifts.A2NonUnitalCarrierEndpoint

#print axioms Shifts.A2NonUnitalCarrierEndpoint.separation
