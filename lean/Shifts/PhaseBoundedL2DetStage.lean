import Shifts.PhaseBoundedL2FourierRules
import Shifts.PhaseBoundedL2Products
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

noncomputable section
namespace Shifts.PhaseBoundedL2
open MeasureTheory Matrix
open scoped Matrix BigOperators

def permCode (s : ℕ) (σ : Equiv.Perm (Fin s)) : ℕ := (Fintype.equivFin _ σ).val

def permDecode (s i : ℕ) : Equiv.Perm (Fin s) :=
  if h : i < Fintype.card (Equiv.Perm (Fin s)) then (Fintype.equivFin _).symm ⟨i,h⟩ else 1

theorem permCode_injective (s : ℕ) : Function.Injective (permCode s) :=
  fun _ _ h => (Fintype.equivFin _).injective (Fin.ext h)

@[simp] theorem permDecode_code (s : ℕ) (σ : Equiv.Perm (Fin s)) :
    permDecode s (permCode s σ) = σ := by
  unfold permDecode permCode
  rw [dif_pos (Fin.isLt _)]
  exact (Fintype.equivFin (Equiv.Perm (Fin s))).symm_apply_apply σ

def permIndices (s : ℕ) : Finset ℕ :=
  Finset.univ.image (permCode s)

def columnIndices (s : ℕ) : Finset ℕ :=
  (Finset.univ : Finset (Fin s)).image Fin.val

def signCoeff (s i : ℕ) : ℂ := ((Equiv.Perm.sign (permDecode s i) : ℤˣ) : ℤ)

theorem signCoeff_norm (s i : ℕ) : ‖signCoeff s i‖ = 1 := by
  unfold signCoeff
  rcases Int.units_eq_one_or (Equiv.Perm.sign (permDecode s i)) with h | h <;> simp [h]

def encodedEntry {s : ℕ} (M : Matrix (Fin s) (Fin s) PhaseBoundedL2) (i j : ℕ) :
    PhaseBoundedL2 :=
  if h : j < s then M (permDecode s i ⟨j,h⟩) ⟨j,h⟩ else 0

def boundedDet {s : ℕ} (M : Matrix (Fin s) (Fin s) PhaseBoundedL2) : PhaseBoundedL2 :=
  FourierRules.signedProducts (permIndices s) (columnIndices s) (signCoeff s) (encodedEntry M)

theorem boundedDet_ae {s : ℕ} (M : Matrix (Fin s) (Fin s) PhaseBoundedL2) :
    (boundedDet M).1 =ᵐ[circleHaar]
      fun x => (Matrix.of fun i j => (M i j).1 x).det := by
  filter_upwards [signedProducts_ae (permIndices s) (columnIndices s) (signCoeff s) (encodedEntry M)]
    with x hx
  rw [boundedDet, hx]
  change (∑ i ∈ permIndices s, signCoeff s i * ∏ j ∈ columnIndices s, (encodedEntry M i j).1 x) =
    (Matrix.of fun i j => (M i j).1 x).det
  rw [Matrix.det_apply']
  unfold permIndices columnIndices
  rw [Finset.sum_image (fun _ _ _ _ h => permCode_injective s h)]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [signCoeff, permDecode_code, Matrix.of_apply]
  congr 1
  rw [Finset.prod_image (fun _ _ _ _ h => Fin.ext h)]
  apply Finset.prod_congr rfl
  intro j _
  simp [encodedEntry, j.isLt]

def determinantStage (s q d : ℕ) (a : UnitAddCircle) (ρ : ℝ)
    (hq : 0 < q) (hρ : 0 < ρ) : Stage PhaseBoundedL2 where
  model := circleModel a
  rules := circleFourierRules a
  q := q
  hq := hq
  d := d
  I := permIndices s
  J := columnIndices s
  c := signCoeff s
  hc i _ := signCoeff_norm s i
  ρ := ρ
  hρ := hρ

theorem determinantStage_scalar {s q d : ℕ} {a : UnitAddCircle} {ρ : ℝ}
    {hq : 0 < q} {hρ : 0 < ρ} :
    ScalarBoundedApprox (determinantStage s q d a ρ hq hρ).model :=
  scalarBoundedApprox a

end Shifts.PhaseBoundedL2
