import Shifts.Extraction
import Shifts.Recovery

/-! From finite character extraction and summably accurate prefixes to
recovery on a closed subspace. It suffices that the seminorm control
evaluation on each member of a dense family. -/

noncomputable section
namespace Shifts
open Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {n : ℕ}

/-- An input for which evaluation is bounded with respect to the chosen
seminorm. The bound can vary with the vector. -/
def ControlledInput (p : Seminorm ℂ (E →L[ℂ] E)) (x : E) : Prop :=
  ∃ R : ℝ, 0 ≤ R ∧ ∀ B : E →L[ℂ] E, ‖B x‖ ≤ R * p B

theorem isometry_pow_action (S : E ≃ₗᵢ[ℂ] E) (d : ℕ) (x : E) :
    (S.toContinuousLinearEquiv.toContinuousLinearMap ^ d) x = (S ^ d) x := by
  induction d with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ d ih =>
    rw [pow_succ', pow_succ', ContinuousLinearMap.mul_apply, ih]
    rfl

/-- Small seminorm errors suffice without an operator norm bound on the
approximants, including when the forward shift powers diverge. -/
theorem recoveredOn_of_seminorm (S T U : E ≃ₗᵢ[ℂ] E) (M : Submodule ℂ (Fin n → E))
    (p : Seminorm ℂ (E →L[ℂ] E))
    (hdense : (M : Set (Fin n → E)) ⊆
      closure {x : Fin n → E | x ∈ M ∧ ∀ i, ControlledInput p (x i)})
    (d : ℕ → ℕ) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (happ : ∀ k, ∃ V ∈ (generated S.toContinuousLinearEquiv.toContinuousLinearMap
      T.toContinuousLinearEquiv.toContinuousLinearMap).topologicalClosure,
      p (V - S.toContinuousLinearEquiv.toContinuousLinearMap ^ d k *
        U.toContinuousLinearEquiv.toContinuousLinearMap) ≤ ε k) :
    RecoveredOn S T U M := by
  choose V hV hbound using happ
  refine ⟨_, fun _ h => h.1, hdense, ?_⟩
  intro x hx
  refine ⟨d, V, hV, ?_⟩
  intro i
  obtain ⟨R, hR, hEval⟩ := hx.2 i
  have hlim := hε.const_mul R
  rw [mul_zero] at hlim
  apply squeeze_zero (fun _ => norm_nonneg _) _ hlim
  intro k
  have h := (hEval _).trans (mul_le_mul_of_nonneg_left (hbound k) hR)
  rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply,
    isometry_pow_action] at h
  exact h

/-- Apply forward extraction at every stage. The correction constants may
grow arbitrarily fast, provided the products with their tail bounds vanish.
The rotation component hypothesis can be obtained from
`IsRotationComponent.list_prod` followed by `IsRotationComponent.mul_left`. -/
theorem recoveredOn_of_components (S T U : E ≃ₗᵢ[ℂ] E) (M : Submodule ℂ (Fin n → E))
    (p : Seminorm ℂ (E →L[ℂ] E))
    (hdense : (M : Set (Fin n → E)) ⊆
      closure {x : Fin n → E | x ∈ M ∧ ∀ i, ControlledInput p (x i)})
    (D : ℕ → ℕ) (W L B : ℕ → E →L[ℂ] E) (ω : ℕ → ℂ)
    (C δ : ℕ → ℝ)
    (hL : ∀ A, p (S.toContinuousLinearEquiv.toContinuousLinearMap * A) = p A)
    (hR : ∀ A, p (A * S.toContinuousLinearEquiv.toContinuousLinearMap) = p A)
    (hW : ∀ k, IsRotationComponent S.toContinuousLinearEquiv.toContinuousLinearMap
      (D k) (W k) (ω k) (B k))
    (hm : ∀ k, L k ∈ (generated S.toContinuousLinearEquiv.toContinuousLinearMap
      T.toContinuousLinearEquiv.toContinuousLinearMap).topologicalClosure)
    (hc : ∀ k, Commute (L k) S.toContinuousLinearEquiv.toContinuousLinearMap)
    (hx : ∀ k, L k * B k = U.toContinuousLinearEquiv.toContinuousLinearMap)
    (hC : ∀ k, 0 ≤ C k) (hb : ∀ k A, p (L k * A) ≤ C k * p A)
    (ht : ∀ k, p (T.toContinuousLinearEquiv.toContinuousLinearMap - W k) ≤ δ k)
    (hlim : Tendsto (fun k => C k * δ k) atTop (𝓝 0)) :
    RecoveredOn S T U M := by
  apply recoveredOn_of_seminorm S T U M p hdense (fun k => D k - 1) _ hlim
  intro k
  obtain ⟨hD, κ, s, j, ξ, F, hj, hr, hs, hcov, _, hB, hT⟩ := hW k
  exact extract_with_error S.toContinuousLinearEquiv.toContinuousLinearMap
    T.toContinuousLinearEquiv.toContinuousLinearMap (L k)
    U.toContinuousLinearEquiv.toContinuousLinearMap p hD s j hj ξ F hr hs hcov hL hR
    (hm k) (hc k) (by rw [hB, hx]) (hC k) (hb k) (by rw [hT]; exact ht k)

end Shifts
