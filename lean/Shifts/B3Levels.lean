import Shifts.B3Factor
import Shifts.Filtration

/-! Level data for the raw rotations. The product step follows from the disk equation. -/
noncomputable section
namespace Shifts.B3
open Filter Set
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {S U V W X : E ≃ₗᵢ[ℂ] E} {e : E} {q d D : ℕ} {c t ω : ℂ}

open scoped InnerProductSpace
variable {r : ℕ} {R : Rotations S}

/-- The data to be provided by the circle model before choosing any disk parameters. -/
structure Model (S : E ≃ₗᵢ[ℂ] E) (R : Rotations S) (r : ℕ) where
  raw : ℕ → E ≃ₗᵢ[ℂ] E
  target : ∀ j, R.U j = S * raw j
  q : ℕ → ℕ
  large : ∀ j, 3 ≤ q j
  coprime : Pairwise fun i j => (q i).Coprime (q j)
  rotation : ∀ j, ∃ ω : ℂ, orderOf ω = q j ∧ op (raw j) * op S = ω • (op S * op (raw j))
  period : ∀ j, ∃ (d : ℕ) (c : ℂ), 0 < d ∧ ∀ x, (raw j ^ q j) x = c • (S ^ d) x
  D : ℤ → Submodule ℂ (PiLp 2 (fun _ : Fin r => E))
  closed : ∀ i, IsClosed (D i : Set (PiLp 2 (fun _ : Fin r => E)))
  nested : ∀ i, D (i+1) ≤ D i
  separated : ∀ x : PiLp 2 (fun _ : Fin r => E), (∀ n : ℕ, x ∈ D n) → x = 0
  dense : Dense {x : PiLp 2 (fun _ : Fin r => E) | ∃ n : ℕ, x ∈ D (-(n : ℤ))}
  witness : ∃ w ∈ D 0, w ∈ (D 1)ᗮ ∧ w ≠ 0
  shift : ∀ i, ∀ x ∈ D i, ampShift S r x ∈ D (i+1)
  raise : ∀ j i, ∀ x ∈ D i, ampShift (raw j) r x ∈ D (i+1)

theorem disk_preimage [CompleteSpace E]
    (M : Submodule ℂ (PiLp 2 (fun _ : Fin r => E))) (hc : IsClosed (M : Set (PiLp 2 (fun _ : Fin r => E))))
    (hu : ∀ x ∈ M, ampShift U r x ∈ M) (ht : ‖t‖ < 1)
    (hv : op V * (1 - t • op U) = t • (1 : E →L[ℂ] E) - op U)
    (v) (h : v ∈ M) :
    ∃ u ∈ M, ampShift V r v = t • u - ampShift U r u := by
  obtain ⟨L, hl, _, hL⟩ := denominator (generator U) (strict U ht)
  let J := PiLp.continuousLinearEquiv (p := 2) (𝕜 := ℂ) (β := fun _ : Fin r => E)
  let N := M.comap J.symm.toLinearEquiv.toLinearMap
  have hp : Preserves N (op U) := fun x hx => hu (J.symm x) hx
  have hl' : L ∈ closure (generated (op U) (op U) : Set (E →L[ℂ] E)) := by
    change L ∈ closure (Algebra.adjoin ℂ ({op U, op U} : Set (E →L[ℂ] E)) : Set (E →L[ℂ] E))
    rw [Set.insert_eq_of_mem (Set.mem_singleton _)]
    exact hl
  have hpres := invariant_norm_closure (M := N) (hc.preimage J.symm.continuous)
    (preserves_generated hp hp) L hl'
  refine ⟨J.symm (fun i => L (v i)), hpres (J v) (by change J.symm (J v) ∈ M; simpa using h), ?_⟩
  have heq : op V = (t • (1 : E →L[ℂ] E) - op U) * L := by
    rw [← hv, mul_assoc, hL, mul_one]
  ext i
  exact congrArg (fun A : E →L[ℂ] E => A (v i)) heq

variable (P : Model S R r)

def Advances (W : E ≃ₗᵢ[ℂ] E) : Prop := ∀ i, ∀ x ∈ P.D i, ampShift W r x ∈ P.D (i+1)

theorem advance_mul [CompleteSpace E] {j : ℕ} (hw : Advances P W) (ht : ‖t‖ < 1)
    (hv : op V * (1 - t • op (P.raw j)) = t • (1 : E →L[ℂ] E) - op (P.raw j)) :
    Advances P (W * V) := by
  intro i x hx
  have hu := fun y hy => P.nested i (P.raise j i y hy)
  obtain ⟨u, hm, he⟩ := disk_preimage (P.D i) (P.closed i) hu ht hv x hx
  apply hw i (ampShift V r x)
  rw [he]
  exact (P.D i).sub_mem ((P.D i).smul_mem _ hm) (hu _ hm)

end Shifts.B3
