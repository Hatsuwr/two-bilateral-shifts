import Shifts.B3Levels

/-! Online choice of factors. Each new radius is capped by half its predecessor and
by all correction bounds for the new finite prefix, after the new factor is fixed. -/
noncomputable section
namespace Shifts.B3
open Filter Set
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {S U V W X : E ≃ₗᵢ[ℂ] E} {e : E} {q d D : ℕ} {c t ω : ℂ}

variable {r : ℕ} {R : Rotations S}

def degree (q : ℕ → ℕ) (k : ℕ) : ℕ := ∏ i ∈ Finset.range k, q i

def Test (S W : E ≃ₗᵢ[ℂ] E) (D : ℕ) (A : E →L[ℂ] E) (a b : ℝ) : Prop :=
  ∃ (ξ : ℂ) (B L : E →L[ℂ] E), IsRotationComponent (op S) D (op W) ξ B ∧
    L ∈ poly S ∧ L * B = A ∧ ‖L‖ * a ≤ b

theorem Test.good {A : E →L[ℂ] E} {a b : ℝ} (h : Test S W D A a b) : Good S W D A := by
  obtain ⟨u, B, L, g, hl, hx, _⟩ := h
  exact ⟨u, B, L, g, hl, hx⟩

theorem choose_radius {k : ℕ} {b cap : ℝ} (hb : 0 < b) (hc : 0 < cap)
    (g : ∀ j < k, Good S W D (op (R.U j))) :
    ∃ a : ℝ, 0 < a ∧ a ≤ cap ∧ ∀ j < k, Test S W D (op (R.U j)) a b := by
  induction k with
  | zero => exact ⟨cap, hc, le_rfl, by simp⟩
  | succ k ih =>
    obtain ⟨a, ha, hcap, hprev⟩ := ih fun j hj => g j (Nat.lt_succ_of_lt hj)
    obtain ⟨u, B, L, hB, hl, he⟩ := g k (Nat.lt_succ_self k)
    let z := min a (b / (‖L‖+1))
    have hz : 0 < z := lt_min ha (by positivity)
    have hza : z ≤ a := min_le_left _ _
    refine ⟨z, hz, hza.trans hcap, ?_⟩
    intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hj'
    · refine ⟨_, _, _, hB, hl, he, ?_⟩
      have hu := (le_div_iff₀ (by positivity : 0 < ‖L‖+1)).mp
        (show z ≤ b / (‖L‖+1) from min_le_right _ _)
      linarith
    · obtain ⟨v, C, K, hC, hk, hf, hbound⟩ := hprev j hj'
      exact ⟨v, C, K, hC, hk, hf, (mul_le_mul_of_nonneg_left hza (norm_nonneg _)).trans hbound⟩

variable (P : Model S R r) (ε : ℕ → ℝ)

structure State (k : ℕ) where
  W : E ≃ₗᵢ[ℂ] E
  a : ℝ
  pos : 0 < a
  zero : Good S W (degree P.q k) (op S)
  tests : ∀ j < k, Test S W (degree P.q k) (op (R.U j)) a (ε (k-1))
  advances : Advances P W

def initial : State P ε 0 where
  W := S
  a := 1
  pos := zero_lt_one
  zero := by simpa [degree] using good_initial S
  tests := by simp
  advances := P.shift

def Step (e : E) {k : ℕ} (x : State P ε k) (y : State P ε (k+1)) : Prop :=
  y.a ≤ x.a / 2 ∧
  multiplierSeminorm S e (op y.W - op x.W) ≤ x.a / 2 ∧
  multiplierSeminorm S e (op y.W.symm - op x.W.symm) ≤ x.a / 2 ∧
  ∃ t : ℂ, ‖t‖ < 1 ∧ ∃ V : E ≃ₗᵢ[ℂ] E,
    op V * (1 - t • op (P.raw k)) = t • (1 : E →L[ℂ] E) - op (P.raw k) ∧ y.W = x.W * V

variable [CompleteSpace E]

theorem step_exists (he : FourierGenerator S e) (hu : ‖e‖ = 1)
    (hε : ∀ k, 0 < ε k) (k : ℕ) (x : State P ε k) :
    ∃ y : State P ε (k+1), Step P ε e x y := by
  obtain ⟨_, _, _, hcomp, _, _⟩ := x.zero
  obtain ⟨d, c, hd, hp⟩ := P.period k
  obtain ⟨w, ho, hc⟩ := P.rotation k
  obtain ⟨u, hu0, hu1, V, hv, hf, hg⟩ :=
    small_step he hu hp hd (component_commutes hcomp) hcomp.1 (half_pos x.pos)
  have ht : ‖(u : ℂ)‖ < 1 := by
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0]
  have ht0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
  obtain ⟨h0, h1⟩ := corrected_factor (P.large k) ho hc hp ht ht0 hv
  have hco : (degree P.q k).Coprime (P.q k) := by
    apply Nat.coprime_prod_left_iff.mpr
    exact fun i hi => P.coprime (Finset.mem_range.mp hi).ne
  have hS : op S * op S = (1 : ℂ) • (op S * op S) := (one_smul _ _).symm
  have hdeg : degree P.q (k+1) = degree P.q k * P.q k := Finset.prod_range_succ _ _
  have hz : Good S (x.W*V) (degree P.q (k+1)) (op S) := by
    rw [hdeg]
    simpa only [mul_one] using x.zero.mul h0 hco hS
  have gj : ∀ j < k+1, Good S (x.W*V) (degree P.q (k+1)) (op (R.U j)) := by
    intro j hj
    rw [hdeg]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hj'
    · rw [P.target, op_mul]
      exact x.zero.mul h1 hco hS
    · have hx : op (R.U j) * op S = R.a j 1 • (op S * op (R.U j)) := by
        ext z
        simpa only [zpow_one] using R.covariance j 1 z
      simpa only [mul_one] using (x.tests j hj').good.mul h0 hco hx
  obtain ⟨a, ha, hcap, g⟩ := choose_radius (hε k) (half_pos x.pos) gj
  exact ⟨⟨x.W*V, a, ha, hz, g, advance_mul P x.advances ht hv⟩,
    hcap, hf.le, hg.le, u, ht, V, hv, rfl⟩

theorem sequence (he : FourierGenerator S e) (hu : ‖e‖ = 1) (hε : ∀ k, 0 < ε k) :
    ∃ z : ∀ k, State P ε k, z 0 = initial P ε ∧ ∀ k, Step P ε e (z k) (z (k+1)) := by
  let f := step_exists P ε he hu hε
  let z : ∀ k, State P ε k := Nat.rec (motive := State P ε) (initial P ε)
    (fun k x => (f k x).choose)
  exact ⟨z, rfl, fun k => (f k (z k)).choose_spec⟩

end Shifts.B3
