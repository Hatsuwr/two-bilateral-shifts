import Shifts.PhaseProductError
import Mathlib.Analysis.Complex.Circle

noncomputable section

open Matrix
open scoped Matrix ComplexConjugate

namespace Shifts

variable {ι : Type*} [DecidableEq ι]

def phaseStarEquiv (i : ι) : Fin 2 ⊕ {j : ι // j ≠ i} ≃ Option ι :=
  Equiv.ofBijective
    (fun t => match t with
      | Sum.inl a => if a = 0 then some i else none
      | Sum.inr j => some j.val)
    ⟨by
      intro a b h
      rcases a with a | a <;> rcases b with b | b
      · fin_cases a <;> fin_cases b <;> simp_all
      · fin_cases a <;> simp_all
        exact (b.property h.symm).elim
      · fin_cases b <;> simp_all
        exact (a.property h).elim
      · simp only [Option.some.injEq] at h
        exact congrArg Sum.inr (Subtype.ext h),
    by
      intro y
      cases y with
      | none => exact ⟨Sum.inl 1, by simp⟩
      | some j =>
        by_cases h : j = i
        · exact ⟨Sum.inl 0, by simp [h]⟩
        · exact ⟨Sum.inr ⟨j, h⟩, rfl⟩⟩

@[simp] theorem phaseStarEquiv_zero (i : ι) : phaseStarEquiv i (Sum.inl 0) = some i := by
  simp [phaseStarEquiv]
@[simp] theorem phaseStarEquiv_one (i : ι) : phaseStarEquiv i (Sum.inl 1) = none := by
  simp [phaseStarEquiv]
@[simp] theorem phaseStarEquiv_other (i : ι) (j : {j : ι // j ≠ i}) :
    phaseStarEquiv i (Sum.inr j) = some j.val := rfl

variable [Fintype ι]

def phaseStarDiagonal (i : ι) (z : ℂ) (j : Option ι) : ℂ :=
  if j = some i then z else if j = none then conj z else 1

omit [Fintype ι] in theorem phaseStarEmbed_diag (i : ι) (z : ℂ) :
    phasePairEmbed (phaseStarEquiv i) (phaseTwoByTwo z 0) = diagonal (phaseStarDiagonal i z) := by
  ext x y
  obtain ⟨a, rfl⟩ := (phaseStarEquiv i).surjective x
  obtain ⟨b, rfl⟩ := (phaseStarEquiv i).surjective y
  simp only [phasePairEmbed, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply]
  rcases a with a | a <;> rcases b with b | b
  · fin_cases a <;> fin_cases b <;> simp [phaseStarDiagonal, phaseTwoByTwo]
  · fin_cases a <;> simp [phaseStarDiagonal, b.property, Ne.symm b.property]
  · fin_cases b <;> simp [phaseStarDiagonal, a.property, Ne.symm a.property]
  · simp [phaseStarDiagonal, a.property, Matrix.one_apply, Matrix.diagonal_apply, Subtype.ext_iff]


theorem phaseStar_ref_prod (z : ℂ) (l : List ι) :
    (l.map (fun i => phasePairEmbed (phaseStarEquiv i) (phaseTwoByTwo z 0))).prod =
      diagonal (fun j => (l.map (fun i => phaseStarDiagonal i z j)).prod) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [ih, phaseStarEmbed_diag, diagonal_mul_diagonal]

/-- At dimension r = card ι + 1 the reserved last coordinate contributes
the conjugate power r−1, which equals z when z^r=1. -/
theorem phaseStar_reference_scalar (z : Circle) (hz : z ^ (Fintype.card ι + 1) = 1) :
    (((Finset.univ : Finset ι).toList.map
      (fun i => phasePairEmbed (phaseStarEquiv i) (phaseTwoByTwo (z : ℂ) 0))).prod) =
      (z : ℂ) • (1 : Matrix (Option ι) (Option ι) ℂ) := by
  rw [phaseStar_ref_prod, ← Matrix.diagonal_one, ← Matrix.diagonal_smul]
  apply congrArg Matrix.diagonal
  funext j
  rw [← List.prod_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]
  cases j with
  | none =>
    have hh : (z ^ Fintype.card ι)⁻¹ = z := by
      apply inv_eq_of_mul_eq_one_right
      simpa only [pow_succ] using hz
    have hcoe := congrArg (fun x : Circle => (x : ℂ)) hh
    have hc : ((z⁻¹ : Circle) : ℂ) = conj (z : ℂ) := Circle.coe_inv_eq_conj z
    have he : conj (z : ℂ) ^ Fintype.card ι = (z : ℂ) := by
      calc
        _ = ((z⁻¹ : Circle) : ℂ) ^ Fintype.card ι := by rw [hc]
        _ = (((z⁻¹ : Circle) ^ Fintype.card ι : Circle) : ℂ) := (map_pow Circle.coeHom (z⁻¹) (Fintype.card ι)).symm
        _ = (z : ℂ) := by rw [inv_pow]; exact hcoe
    simpa [phaseStarDiagonal, Finset.prod_const, Pi.smul_apply] using he
  | some v =>
    rw [Finset.prod_eq_single v]
    · simp [phaseStarDiagonal, Pi.smul_apply]
    · intro i hi hiv
      simp [phaseStarDiagonal, Ne.symm hiv]
    · simp


/-- Compose the same two-by-two factor in every spoke (i,last). -/
def phaseStarProduct (p q : ℂ) : Matrix (Option ι) (Option ι) ℂ :=
  ((Finset.univ : Finset ι).toList.map
    (fun i => phasePairEmbed (phaseStarEquiv i) (phaseTwoByTwo p q))).prod

theorem phaseStarProduct_unitary (p q : ℂ) (h : p * conj p + q * conj q = 1) :
    PhaseDetOneUnitary (phaseStarProduct (ι := ι) p q) := by
  apply phaseUnitary_prod
  intro A hA
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hA
  exact phasePairEmbed_unitary (phaseStarEquiv i) p q h

theorem phaseStarProduct_HS_bound (z : Circle) (hz : z ^ (Fintype.card ι + 1) = 1)
    (p q : ℂ) (h : p * conj p + q * conj q = 1) :
    phaseHSNorm (phaseStarProduct (ι := ι) p q - (z : ℂ) • 1) ≤
      (Fintype.card ι : ℝ) * Real.sqrt (2 * (‖p - (z : ℂ)‖ ^ 2 + ‖q‖ ^ 2)) := by
  classical
  let u := (Finset.univ : Finset ι).toList
  let A := fun i : ι => phasePairEmbed (phaseStarEquiv i) (phaseTwoByTwo p q)
  let B := fun i : ι => phasePairEmbed (phaseStarEquiv i) (phaseTwoByTwo (z : ℂ) 0)
  let L := u.map (fun i => (A i, B i))
  have hzsum : (z : ℂ) * conj (z : ℂ) + (0 : ℂ) * conj 0 = 1 := by
    simp [Complex.mul_conj', Circle.norm_coe]
  have hu (x) (hx : x ∈ L) : PhaseDetOneUnitary x.1 ∧ PhaseDetOneUnitary x.2 := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact ⟨phasePairEmbed_unitary _ p q h, phasePairEmbed_unitary _ z 0 hzsum⟩
  have herr := phaseUnitary_product_error L hu
  have hE (i : ι) : phaseHSNorm (A i - B i) = Real.sqrt (2 * (‖p - (z : ℂ)‖^2 + ‖q‖^2)) := by
    rw [phaseHSNorm, phasePairEmbed_HS2_difference]
    exact congrArg Real.sqrt (phaseTwoByTwo_error p q z)
  have hf : (L.map Prod.fst).prod = phaseStarProduct (ι := ι) p q := by
    simp [L, u, A, phaseStarProduct, Function.comp_def]
  have hs : (L.map Prod.snd).prod = (z : ℂ) • 1 := by
    simpa [L, u, B, Function.comp_def] using (phaseStar_reference_scalar (ι := ι) z hz)
  rw [hf, hs] at herr
  convert herr using 1
  simp [L, Function.comp_def, hE, u, nsmul_eq_mul]


/-- Pointwise squared error expressed only in the scalar approximant error.
This is the inequality to integrate for a probability-space L2 bound. -/
theorem phaseStarProduct_HS2_bound_in_p (z : Circle) (hz : z ^ (Fintype.card ι + 1) = 1)
    (p q : ℂ) (h : p * conj p + q * conj q = 1) :
    phaseHS2 (phaseStarProduct (ι := ι) p q - (z : ℂ) • 1) ≤
      2 * (Fintype.card ι : ℝ)^2 * (‖p - (z : ℂ)‖^2 + 2 * ‖p - (z : ℂ)‖) := by
  have hnorm : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
  have hq := phaseTwoByTwo_defect_norm p q h
  have hp : ‖p‖ ≤ 1 := by nlinarith [norm_nonneg p, sq_nonneg ‖q‖]
  have hrev : 1 - ‖p‖ ≤ ‖p - (z : ℂ)‖ := by
    rw [← hnorm, norm_sub_rev]
    exact norm_sub_norm_le _ _
  have hd : ‖q‖^2 ≤ 2 * ‖p - (z : ℂ)‖ := by
    nlinarith [sq_nonneg (‖p‖ - 1)]
  have hs := phaseStarProduct_HS_bound (ι := ι) z hz p q h
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
  have hnon : 0 ≤ phaseHS2 (phaseStarProduct (ι := ι) p q - (z : ℂ) • 1) :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  rw [Real.sq_sqrt hnon, mul_pow,
    Real.sq_sqrt (by positivity)] at hsq
  refine hsq.trans ?_
  calc
    _ = 2 * (Fintype.card ι : ℝ)^2 * (‖p - (z : ℂ)‖^2 + ‖q‖^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_left hd _) (by positivity)

end Shifts
