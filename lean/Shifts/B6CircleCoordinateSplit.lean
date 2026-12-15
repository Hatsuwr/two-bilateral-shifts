import Shifts.B6CircleOrbitModel

noncomputable section
namespace Shifts
open MeasureTheory
open scoped InnerProductSpace

abbrev B6Amp (r : ℕ) := PhaseHilbertFamily (Fin r)

/-- The projection of the amplified space onto one original copy. -/
def b6_coordProjection {r : ℕ} (a : Fin r) : B6Amp r →L[ℂ] B6Amp r :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin r => PhaseL2)).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.pi (fun i : Fin r =>
      if i = a then PiLp.proj (p := 2) (β := fun _ : Fin r => PhaseL2) a else 0)))

@[simp] theorem b6_coordProjection_apply {r : ℕ} (a i : Fin r) (x : B6Amp r) :
    b6_coordProjection a x i = if i = a then x a else 0 := by
  by_cases h : i = a <;> simp [b6_coordProjection, h, PiLp.proj]

theorem b6_coordProjection_partition {r : ℕ} (x : B6Amp r) :
    ∑ a : Fin r, b6_coordProjection a x = x := by
  apply (WithLp.equiv 2 (Fin r → PhaseL2)).injective
  funext i
  change (∑ a : Fin r, b6_coordProjection a x) i = x i
  have hsum := map_sum (PiLp.proj 2 (fun _ : Fin r => PhaseL2) i : B6Amp r →L[ℂ] PhaseL2)
    (fun a : Fin r => b6_coordProjection a x) Finset.univ
  change (∑ a : Fin r, b6_coordProjection a x) i = ∑ a : Fin r, b6_coordProjection a x i at hsum
  rw [hsum]
  simp only [b6_coordProjection_apply]
  exact Finset.sum_eq_single i (fun a _ ha => if_neg (Ne.symm ha))
    (fun hi => False.elim (hi (Finset.mem_univ i))) |>.trans (if_pos rfl)

theorem b6_coordProjection_idem {r : ℕ} (a : Fin r) (x : B6Amp r) :
    b6_coordProjection a (b6_coordProjection a x) = b6_coordProjection a x := by
  apply (WithLp.equiv 2 (Fin r → PhaseL2)).injective
  funext i
  change b6_coordProjection a (b6_coordProjection a x) i = b6_coordProjection a x i
  simp only [b6_coordProjection_apply, if_pos rfl, if_true]

theorem b6_coordProjection_symmetric {r : ℕ} (a : Fin r) (x y : B6Amp r) :
    ⟪b6_coordProjection a x, y⟫_ℂ = ⟪x, b6_coordProjection a y⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i = a
  · subst i
    simp
  · simp [h]

theorem b6_coordProjection_amp {r : ℕ} (a : Fin r) (T : PhaseL2 ≃ₗᵢ[ℂ] PhaseL2) (x : B6Amp r) :
    b6_coordProjection a (ampShift T r x) = ampShift T r (b6_coordProjection a x) := by
  apply (WithLp.equiv 2 (Fin r → PhaseL2)).injective
  funext i
  change b6_coordProjection a (ampShift T r x) i = T (b6_coordProjection a x i)
  simp only [b6_coordProjection_apply]
  by_cases h : i = a <;> simp [h] <;> rfl

/-- Swap two original copies; the convention places coordinate a at b. -/
def b6_coordSwap {r : ℕ} (a b : Fin r) : B6Amp r ≃ₗᵢ[ℂ] B6Amp r :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ PhaseL2 (Equiv.swap a b)

@[simp] theorem b6_coordSwap_apply {r : ℕ} (a b i : Fin r) (x : B6Amp r) :
    b6_coordSwap a b x i = x ((Equiv.swap a b) i) := by
  change x ((Equiv.swap a b).symm i) = x ((Equiv.swap a b) i)
  rw [Equiv.symm_swap]

theorem b6_coordSwap_amp {r : ℕ} (a b : Fin r) (T : PhaseL2 ≃ₗᵢ[ℂ] PhaseL2) (x : B6Amp r) :
    b6_coordSwap a b (ampShift T r x) = ampShift T r (b6_coordSwap a b x) := by
  apply (WithLp.equiv 2 (Fin r → PhaseL2)).injective
  funext i
  change b6_coordSwap a b (ampShift T r x) i = T (b6_coordSwap a b x i)
  rw [b6_coordSwap_apply, b6_coordSwap_apply]
  rfl

theorem b6_coordProjection_swap {r : ℕ} (a b : Fin r) (x : B6Amp r) :
    b6_coordProjection b (b6_coordSwap a b x) = b6_coordSwap a b (b6_coordProjection a x) := by
  apply (WithLp.equiv 2 (Fin r → PhaseL2)).injective
  funext i
  change b6_coordProjection b (b6_coordSwap a b x) i = b6_coordSwap a b (b6_coordProjection a x) i
  simp only [b6_coordProjection_apply, b6_coordSwap_apply]
  have hh : (Equiv.swap a b) i = a ↔ i = b := by
    constructor
    · intro h
      apply (Equiv.swap a b).injective
      simpa only [Equiv.swap_apply_right] using h
    · rintro rfl
      exact Equiv.swap_apply_right _ _
  have hswap : (Equiv.swap a b) b = a := Equiv.swap_apply_right a b
  by_cases h : i = b
  · rw [if_pos h, if_pos (hh.mpr h), hswap]
  · rw [if_neg h, if_neg (fun z => h (hh.mp z))]

end Shifts
