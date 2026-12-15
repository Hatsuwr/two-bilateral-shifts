import Shifts.Construction

/-! A single normalized tuple tests every nonempty positive word at once. -/
noncomputable section
namespace Shifts.B3
open Filter Set
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {S U V W X : E ≃ₗᵢ[ℂ] E} {e : E} {q d D : ℕ} {c t ω : ℂ}

open scoped InnerProductSpace
variable {T : E ≃ₗᵢ[ℂ] E} {n r : ℕ} {Z : ℕ → E ≃ₗᵢ[ℂ] E}

def words (S T : E ≃ₗᵢ[ℂ] E) : Subsemigroup (E ≃ₗᵢ[ℂ] E) :=
  Subsemigroup.closure {S, T}

theorem first_mem (S T : E ≃ₗᵢ[ℂ] E) : S ∈ words S T :=
  Subsemigroup.subset_closure (by simp)

theorem second_mem (S T : E ≃ₗᵢ[ℂ] E) : T ∈ words S T :=
  Subsemigroup.subset_closure (by simp)

theorem word_step (F : ShiftFiltration S Z r) (h : StrongLimit.StrongStar Z T)
    (U : E ≃ₗᵢ[ℂ] E) (hu : U ∈ words S T) :
    ∀ x ∈ F.D 0, ampShift U r x ∈ F.D 1 := by
  let G : Subsemigroup (E ≃ₗᵢ[ℂ] E) := {
    carrier := {V | ∀ x ∈ F.D 0, ampShift V r x ∈ F.D 1}
    mul_mem' := fun {V Y} hv hy x hx => hv (ampShift Y r x) (F.nested 0 (hy x hx)) }
  have hle : words S T ≤ G := by
    apply Subsemigroup.closure_le.mpr
    intro V hv
    rcases Set.mem_insert_iff.mp hv with rfl | hv'
    · exact F.shift 0
    · rw [Set.mem_singleton_iff.mp hv']
      exact F.limitStep h 0
  exact hle hu

theorem simultaneous_test (F : ShiftFiltration S Z r) (h : StrongLimit.StrongStar Z T) :
    ∃ x : Fin r → E, (∑ i, ‖x i‖^2) = 1 ∧
      ∀ U ∈ words S T, ∀ B ∈ pairAlg S T, ∑ i, ⟪B (x i), U.symm (x i)⟫_ℂ = 0 := by
  obtain ⟨y, hy, ho, hne⟩ := F.witness
  let w := (‖y‖ : ℂ)⁻¹ • y
  have hw : w ∈ F.D 0 := (F.D 0).smul_mem _ hy
  have hw' : w ∈ (F.D 1)ᗮ := (F.D 1)ᗮ.smul_mem _ ho
  have hn : ‖w‖ = 1 := by simp [w, norm_smul, hne]
  let J := PiLp.continuousLinearEquiv (p := 2) (𝕜 := ℂ) (β := fun _ : Fin r => E)
  let M := (F.D 0).comap J.symm.toLinearEquiv.toLinearMap
  have hs : Preserves M (op S) := fun x hx => F.nested 0 (F.shift 0 (J.symm x) hx)
  have ht : Preserves M (op T) := fun x hx => F.nested 0 (F.limitStep h 0 (J.symm x) hx)
  refine ⟨J w, ?_, ?_⟩
  · change (∑ i, ‖w i‖ ^ 2) = 1
    rw [← PiLp.norm_sq_eq_of_L2, hn, one_pow]
  · intro U hu B hb
    let v := J.symm (fun i => B (J w i))
    have hv : v ∈ F.D 0 := preserves_generated hs ht B hb (J w) hw
    change ⟪v, (ampShift U r).symm w⟫_ℂ = 0
    rw [← (ampShift U r).inner_map_map, LinearIsometryEquiv.apply_symm_apply]
    exact hw' _ (word_step F h U hu v hv)

def CommonWitness (S T : E ≃ₗᵢ[ℂ] E) (n : ℕ) : Prop :=
  let A := wotClosure (pairAlg S T : Set (E →L[ℂ] E))
  ∃ x : Fin (n+1) → E, LinearIndependent ℂ x ∧ (∑ i, ‖x i‖^2) = 1 ∧
    ∀ U ∈ words S T, Metric.infDist (op U.symm) A = 1 ∧
      ∀ B ∈ A, (∑ i, ‖B (x i) - U.symm (x i)‖ ^ 2) = 1 + ∑ i, ‖B (x i)‖ ^ 2

theorem common_witness (F : ShiftFiltration S Z (n+1)) (h : StrongLimit.StrongStar Z T)
    (ha : NoExceptional (pairAlg S T : Set (E →L[ℂ] E)) n) : CommonWitness S T n := by
  obtain ⟨x, hx, hh⟩ := simultaneous_test F h
  let A := (pairAlg S T : Set (E →L[ℂ] E))
  have hz : (0 : E →L[ℂ] E) ∈ wotClosure A := subset_wotClosure (pairAlg S T).zero_mem
  refine ⟨x, independent_of_excluded ha (op S.symm) ?_, hx, ?_⟩
  · exact target_notMem_closure_orbit (A := A) (x := x) (y := fun i => S.symm (x i))
      (by simpa only [S.symm.norm_map] using hx) (hh S (first_mem S T))
  · intro U hu
    refine ⟨?_, fun B hb => shift_error_identity U hx (A := A) (hh U hu) (wotClosure_weak hb)⟩
    apply le_antisymm
    · refine (Metric.infDist_le_dist_of_mem hz).trans ?_
      rw [dist_zero_right]
      exact (op U.symm).opNorm_le_bound zero_le_one fun z => by
        change ‖U.symm z‖ ≤ 1 * ‖z‖
        rw [U.symm.norm_map, one_mul]
    · apply (Metric.le_infDist ⟨0, hz⟩).2
      intro B hb
      rw [dist_comm, dist_eq_norm]
      exact shift_norm_lower U hx (A := A) (hh U hu) (wotClosure_weak hb)

end Shifts.B3
