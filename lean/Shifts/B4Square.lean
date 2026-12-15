import Shifts.Multiplicity
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! A full bilateral family has exactly as many columns as the fixed fibre.
The proof tests the constant coordinate vectors by Parseval in both orders. -/
noncomputable section
namespace Shifts.B4
open Set Filter Topology
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {S U : E ≃ₗᵢ[ℂ] E} {n : ℕ} {M : Submodule ℂ (Fin n → E)} {e : E}

variable {s : ℕ}

theorem full_coordinate [CompleteSpace E] (he : FourierGenerator S e) (hu : ‖e‖ = 1)
    (w : Fin s → PiLp 2 (fun _ : Fin n => E))
    (hw : Orthonormal ℂ (fun t : ℤ × Fin s => (ampShift S n ^ t.1) (w t.2)))
    (hd : ⊤ ≤ (Submodule.span ℂ (range (fun t : ℤ × Fin s =>
      (ampShift S n ^ t.1) (w t.2)))).topologicalClosure)
    (i : Fin n) : (∑ j, ‖w j i‖ ^ 2) = 1 := by
  letI : CompleteSpace (PiLp 2 (fun _ : Fin n => E)) :=
    inferInstanceAs (CompleteSpace (Fin n → E))
  let a : PiLp 2 (fun _ : Fin n => E) := (WithLp.equiv 2 _).symm (Pi.single i e)
  have ha (l : Fin n) : a l = (Pi.single i e : Fin n → E) l := rfl
  have han : ‖a‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single i]
    · simp [ha, hu]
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
  have h := RCLike.hasSum_re ℂ ((HilbertBasis.mk hw hd).hasSum_inner_mul_inner a a)
  rw [inner_self_eq_norm_sq (𝕜 := ℂ), han] at h
  have htot : HasSum (fun t : ℤ × Fin s => ‖⟪(S ^ t.1) (w t.2 i), e⟫_ℂ‖ ^ 2) 1 := by
    refine h.congr_fun fun t => ?_
    symm
    rw [HilbertBasis.coe_mk, ← inner_conj_symm a _, RCLike.conj_mul, hinner, ampShift_zpow_apply]
    change ((‖⟪(S ^ t.1) (w t.2 i), e⟫_ℂ‖ : ℂ) ^ 2).re = _
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hs : HasSum (fun k : ℤ => ∑ j, ‖⟪(S ^ k) (w j i), e⟫_ℂ‖ ^ 2)
      (∑ j, ‖w j i‖ ^ 2) :=
    hasSum_sum (f := fun j k => ‖⟪(S ^ k) (w j i), e⟫_ℂ‖ ^ 2)
      (fun j _ => he.reverse_parseval (w j i))
  exact hs.unique (htot.prod_fiberwise fun k => hasSum_fintype _)

theorem full_multiplicity [CompleteSpace E] (he : FourierGenerator S e) (hu : ‖e‖ = 1)
    (w : Fin s → PiLp 2 (fun _ : Fin n => E))
    (hw : Orthonormal ℂ (fun t : ℤ × Fin s => (ampShift S n ^ t.1) (w t.2)))
    (hd : ⊤ ≤ (Submodule.span ℂ (range (fun t : ℤ × Fin s =>
      (ampShift S n ^ t.1) (w t.2)))).topologicalClosure) : s = n := by
  have hnorm (j : Fin s) : ‖w j‖ = 1 := by simpa using hw.norm_eq_one (0, j)
  have h : (s : ℝ) = (n : ℝ) := by
    calc
      (s : ℝ) = ∑ j, ‖w j‖ ^ 2 := by simp [hnorm]
      _ = ∑ j, ∑ i, ‖w j i‖ ^ 2 := by simp only [PiLp.norm_sq_eq_of_L2]
      _ = ∑ i, ∑ j, ‖w j i‖ ^ 2 := Finset.sum_comm
      _ = ∑ _i : Fin n, (1 : ℝ) :=
        Finset.sum_congr rfl fun i _ => full_coordinate he hu w hw hd i
      _ = (n : ℝ) := by simp
  exact_mod_cast h

end Shifts.B4
