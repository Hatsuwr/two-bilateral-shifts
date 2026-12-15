import Shifts.Controlled
import Shifts.StrongLimit

/-! Finite prefix estimates independent of the eventual limiting unitary.
We index the j-th rotation from zero. The first applicable prefix for j
is k = j. All estimates here are in the scalar multiplier seminorm. -/
noncomputable section
namespace Shifts
open Filter Set Topology

/-- A tail budget. At stage m the inequalities with k+i=m are finite
in number and only involve allowances fixed by that stage. -/
def TailBudget (d δ : ℕ → ℝ) : Prop :=
  (∀ k, 0 ≤ d k) ∧ ∀ k i, d (k+i) ≤ (1/2 : ℝ)^i * (δ k/2)

theorem TailBudget.bound {d δ : ℕ → ℝ} (h : TailBudget d δ) (k : ℕ) :
    Summable (fun i => d (k+i)) ∧ (∑' i, d (k+i)) ≤ δ k := by
  have hu := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).mul_right (δ k/2)
  have hs := hu.summable.of_nonneg_of_le (fun i => h.1 _) (h.2 k)
  refine ⟨hs, (hs.tsum_le_tsum (h.2 k) hu.summable).trans ?_⟩
  rw [hu.tsum_eq]
  linarith

theorem TailBudget.summable {d δ : ℕ → ℝ} (h : TailBudget d δ) : Summable d := by
  simpa using (h.bound 0).1

/-- After any finite list of positive allowances, a positive next
increment bound can be chosen. No lower bound on future allowances is used. -/
theorem next_bound (δ : ℕ → ℝ) (m : ℕ) (h : ∀ k ≤ m, 0 < δ k) :
    ∃ b : ℝ, 0 < b ∧ ∀ k i : ℕ, k+i=m → b ≤ (1/2 : ℝ)^i * (δ k/2) := by
  let f := fun k => (1/2 : ℝ)^(m-k) * (δ k/2)
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image (Finset.range (m+1)) f
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  refine ⟨f a, mul_pos (pow_pos (by norm_num) _) (half_pos (h a
    (Nat.le_of_lt_succ (Finset.mem_range.mp ha)))), ?_⟩
  intro k i he
  have hk : k ∈ Finset.range (m+1) := Finset.mem_range.mpr (by omega)
  simpa only [f, show m-k = i by omega] using hmin k hk

theorem exists_tailBudget {δ : ℕ → ℝ} (h : ∀ k, 0 < δ k) :
    ∃ d : ℕ → ℝ, (∀ k, 0 < d k) ∧ TailBudget d δ := by
  choose d hd hstep using fun m => next_bound δ m (fun k _ => h k)
  exact ⟨d, hd, fun k => (hd k).le, fun k i => hstep _ k i rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {S T : E ≃ₗᵢ[ℂ] E} {W : ℕ → E ≃ₗᵢ[ℂ] E}
variable {R : Rotations S} {e : E} {δ ε : ℕ → ℝ} {D : ℕ → ℕ}

/-- Correctable finite frequency components. In particular L belongs to
the closed polynomial algebra of S alone. Neither a limiting unitary nor
an invariant subspace occurs in this predicate. -/
def PrefixTests (S : E ≃ₗᵢ[ℂ] E) (R : Rotations S)
    (W : ℕ → E ≃ₗᵢ[ℂ] E) (D : ℕ → ℕ) (δ ε : ℕ → ℝ) : Prop :=
  ∀ k j : ℕ, j ≤ k → ∃ (ω : ℂ) (B L : E →L[ℂ] E),
    IsRotationComponent (op S) (D k) (op (W k)) ω B ∧
    L ∈ (Algebra.adjoin ℂ ({op S} : Set (E →L[ℂ] E))).topologicalClosure ∧
    Commute L (op S) ∧ L * B = op (R.U j) ∧ ‖L‖ * δ k ≤ ε k

/-- Quantitative extraction from the limiting unitary. The shift power
is fixed in advance at each stage, for all rotations j ≤ k. -/
theorem PrefixTests.approx (h : PrefixTests S R W D δ ε)
    (hd : ∀ k, multiplierSeminorm S e (op T - op (W k)) ≤ δ k)
    (k j : ℕ) (hj : j ≤ k) :
    ∃ V ∈ (pairAlg S T).topologicalClosure,
      multiplierSeminorm S e (V - op S ^ (D k - 1) * op (R.U j)) ≤ ε k := by
  obtain ⟨ω, B, L, hcomp, hm, hc, hx, hb⟩ := h k j hj
  obtain ⟨hD, κ, s, i, ξ, F, hi, hr, hs, hcov, _, hB, hT⟩ := hcomp
  have hm' : L ∈ (pairAlg S T).topologicalClosure := by
    have inc : Algebra.adjoin ℂ ({op S} : Set (E →L[ℂ] E)) ≤ pairAlg S T :=
      Algebra.adjoin_mono (by simp)
    exact closure_mono (show (_ : Set (E →L[ℂ] E)) ⊆ _ from inc) hm
  obtain ⟨V, hV, ha⟩ := extract_with_error (op S) (op T) L (op (R.U j))
    (multiplierSeminorm S e) hD s i hi ξ F hr hs hcov
    (multiplier_left_isometry S e S) (multiplier_right_shift S e)
    hm' hc (by rw [hB, hx]) (norm_nonneg L) (multiplier_left_bound S e L)
    (δ := δ k) (by rw [hT]; exact hd k)
  exact ⟨V, hV, ha.trans hb⟩

theorem PrefixTests.recovery [CompleteSpace E] (h : PrefixTests S R W D δ ε)
    (he : FourierGenerator S e)
    (hd : ∀ k, multiplierSeminorm S e (op T - op (W k)) ≤ δ k)
    (hε : Tendsto ε atTop (𝓝 0)) (n : ℕ) : RecoveryAt S T R n := by
  intro M hc hs hb _ j
  choose V hV hv using fun a : ℕ => h.approx hd (a+j) j (Nat.le_add_left _ _)
  exact recoveredOn_of_seminorm S T (R.U j) M (multiplierSeminorm S e)
    (controlled_dense he M hc hs hb) (fun a => D (a+j) - 1) (fun a => ε (a+j))
    (hε.comp (tendsto_add_atTop_nat j)) (fun a => ⟨V a, hV a, hv a⟩)

end Shifts
