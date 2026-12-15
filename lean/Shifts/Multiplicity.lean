import Shifts.Cyclic
import Shifts.Wandering
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-! An elementary multiplicity bound for a simple bilateral shift. The
argument uses Bessel at each coordinate and Fourier reconstruction on each
entry of the wandering columns. No pointwise direct integral is needed. -/

noncomputable section
namespace Shifts
open scoped InnerProductSpace
open Finset
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {n s : ℕ}

/-- Parseval follows by testing Fourier reconstruction against the input. -/
theorem FourierGenerator.parseval {S : E ≃ₗᵢ[ℂ] E} {e : E}
    (he : FourierGenerator S e) (x : E) :
    HasSum (fun k : ℤ => ‖⟪(S ^ k) e, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  have h := RCLike.hasSum_re ℂ ((innerSL ℂ x).hasSum (he x))
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) x]
  refine h.congr_fun ?_
  intro k
  symm
  change RCLike.re ⟪x, ⟪(S ^ k) e, x⟫_ℂ • (S ^ k) e⟫_ℂ = _
  rw [inner_smul_right, ← inner_conj_symm x ((S ^ k) e), RCLike.mul_conj]
  change ((‖⟪(S ^ k) e, x⟫_ℂ‖ : ℂ) ^ 2).re = _
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

theorem FourierGenerator.reverse_parseval {S : E ≃ₗᵢ[ℂ] E} {e : E}
    (he : FourierGenerator S e) (x : E) :
    HasSum (fun k : ℤ => ‖⟪(S ^ k) x, e⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  refine ((Equiv.neg ℤ).hasSum_iff.mpr (he.parseval x)).congr_fun ?_
  intro k
  symm
  change ‖⟪(S ^ (-k)) e, x⟫_ℂ‖ ^ 2 = ‖⟪(S ^ k) x, e⟫_ℂ‖ ^ 2
  rw [LinearIsometryEquiv.inner_map_eq_flip (S ^ k), norm_inner_symm, zpow_neg]
  rfl

/-- The standard diagonal amplification with its Hilbert norm. -/
def ampShift (S : E ≃ₗᵢ[ℂ] E) (n : ℕ) :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun _ : Fin n => S)

theorem ampShift_zpow_apply (S : E ≃ₗᵢ[ℂ] E) (k : ℤ)
    (v : PiLp 2 (fun _ : Fin n => E)) (i : Fin n) :
    ((ampShift S n ^ k) v) i = (S ^ k) (v i) := by
  induction k using Int.induction_on with
  | hz => simp
  | hp k ih =>
    rw [add_comm, zpow_add, zpow_add, zpow_one, zpow_one]
    change S (((ampShift S n ^ (k : ℤ)) v) i) = S ((S ^ (k : ℤ)) (v i))
    rw [ih]
  | hn k ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_add, zpow_neg _ 1, zpow_neg S 1,
      zpow_one, zpow_one]
    change S.symm (((ampShift S n ^ (-(k : ℤ))) v) i) = S.symm ((S ^ (-(k : ℤ))) (v i))
    rw [ih]

/-- Each coordinate of the wandering vectors has total squared mass at most one. -/
theorem wandering_coordinate_bound {S : E ≃ₗᵢ[ℂ] E} {e : E}
    (he : FourierGenerator S e) (hne : ‖e‖ = 1)
    (w : Fin s → PiLp 2 (fun _ : Fin n => E))
    (hw : Orthonormal ℂ (fun t : ℤ × Fin s => (ampShift S n ^ t.1) (w t.2)))
    (i : Fin n) : (∑ j, ‖w j i‖ ^ 2) ≤ 1 := by
  let a : PiLp 2 (fun _ : Fin n => E) := (WithLp.equiv 2 _).symm (Pi.single i e)
  have ha (l : Fin n) : a l = (Pi.single i e : Fin n → E) l := rfl
  have han : ‖a‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single i]
    · simp [ha, hne]
    · intro l _ hli
      simp [ha, hli]
    · simp
  have hinner (v : PiLp 2 (fun _ : Fin n => E)) :
      ⟪v, a⟫_ℂ = ⟪v i, e⟫_ℂ := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · simp [ha]
    · intro l _ hli
      simp [ha, hli]
    · simp
  have hs : HasSum (fun k : ℤ => ∑ j, ‖⟪(S ^ k) (w j i), e⟫_ℂ‖ ^ 2)
      (∑ j, ‖w j i‖ ^ 2) := by
    exact hasSum_sum (f := fun j k => ‖⟪(S ^ k) (w j i), e⟫_ℂ‖ ^ 2)
      (fun j _ => he.reverse_parseval (w j i))
  apply le_of_tendsto' hs
  intro t
  have h := hw.sum_inner_products_le (s := t ×ˢ univ) a
  rw [Finset.sum_product, han] at h
  simpa only [hinner, ampShift_zpow_apply] using h

/-- At most n orthonormal wandering columns can occur in an n-fold
amplification of a shift with a unit Fourier generator. -/
theorem multiplicity_le {S : E ≃ₗᵢ[ℂ] E} {e : E}
    (he : FourierGenerator S e) (hne : ‖e‖ = 1)
    (w : Fin s → PiLp 2 (fun _ : Fin n => E))
    (hw : Orthonormal ℂ (fun t : ℤ × Fin s => (ampShift S n ^ t.1) (w t.2))) :
    s ≤ n := by
  have hnorm (j : Fin s) : ‖w j‖ = 1 := by
    simpa using hw.norm_eq_one (0, j)
  have h : (s : ℝ) ≤ (n : ℝ) := by
    calc
      (s : ℝ) = ∑ j, ‖w j‖ ^ 2 := by simp [hnorm]
      _ = ∑ j, ∑ i, ‖w j i‖ ^ 2 := by simp only [PiLp.norm_sq_eq_of_L2]
      _ = ∑ i, ∑ j, ‖w j i‖ ^ 2 := Finset.sum_comm
      _ ≤ ∑ _i : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => wandering_coordinate_bound he hne w hw i
      _ = (n : ℝ) := by simp
  exact_mod_cast h

/-- Translate an orthonormal family within a wandering space by all
integer powers. The new family is still orthonormal. -/
theorem orthonormal_wandering_translates (Y : E ≃ₗᵢ[ℂ] E) (M : Submodule ℂ E)
    (hi : ∀ x ∈ M, Y x ∈ M) {w : Fin s → Wold.wander Y M} (hw : Orthonormal ℂ w) :
    Orthonormal ℂ (fun t : ℤ × Fin s => (Y ^ t.1) (w t.2)) := by
  constructor
  · intro t
    rw [LinearIsometryEquiv.norm_map]
    exact hw.norm_eq_one t.2
  · rintro ⟨i, j⟩ ⟨k, l⟩ h
    change ⟪(Y ^ i) (w j), (Y ^ k) (w l)⟫_ℂ = 0
    by_cases hik : i = k
    · subst k
      rw [LinearIsometryEquiv.inner_map_map]
      exact hw.inner_eq_zero (show j ≠ l from fun hjl => h (Prod.ext rfl hjl))
    · exact Wold.inner_translate_zero Y M hi (w j).property (w l).property hik

/-- In an n-fold amplification of a shift with a unit Fourier generator
every wandering space is finite dimensional of dimension at most n. -/
theorem wander_finrank_le {S : E ≃ₗᵢ[ℂ] E} {e : E}
    (he : FourierGenerator S e) (hne : ‖e‖ = 1)
    (M : Submodule ℂ (PiLp 2 (fun _ : Fin n => E)))
    (hi : ∀ x ∈ M, ampShift S n x ∈ M) :
    FiniteDimensional ℂ (Wold.wander (ampShift S n) M) ∧
      Module.finrank ℂ (Wold.wander (ampShift S n) M) ≤ n := by
  let K := Wold.wander (ampShift S n) M
  have hsmall : Module.rank ℂ K < ↑(n + 1) := by
    apply lt_of_not_ge
    intro hge
    obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank hge
    let w := gramSchmidtNormed ℂ v
    have hw : Orthonormal ℂ w := gramSchmidt_orthonormal hv
    have h := multiplicity_le he hne (fun j => (w j).val)
      (orthonormal_wandering_translates (ampShift S n) M hi hw)
    exact Nat.not_succ_le_self n h
  haveI hfin : FiniteDimensional ℂ K :=
    Module.rank_lt_aleph0_iff.mp (hsmall.trans (Cardinal.nat_lt_aleph0 (n+1)))
  refine ⟨hfin, ?_⟩
  rw [← Module.finrank_eq_rank] at hsmall
  exact Nat.le_of_lt_succ (Nat.cast_lt.mp hsmall)

end Shifts
