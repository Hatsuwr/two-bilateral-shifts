import Shifts.UnitaryDescent
import Shifts.B6CountableHilbertBasis

/-! Reduction of finite-amplification descent on any separable Hilbert space
to the same assertion on a single separable infinite-dimensional model. -/

noncomputable section
namespace Shifts.Transport

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable [CompleteSpace E] [CompleteSpace F]
variable [TopologicalSpace.SeparableSpace E] [TopologicalSpace.SeparableSpace F]

theorem coordinates (he : ¬ FiniteDimensional ℂ E) :
    Nonempty (E ≃ₗᵢ[ℂ] lp (fun _ : ℕ => ℂ) 2) := by
  let K : Submodule ℂ E := ⊤
  have hi : ¬ FiniteDimensional ℂ K := by
    intro h
    exact he (Module.Finite.equiv (Submodule.topEquiv (R := ℂ) (M := E)))
  obtain ⟨b⟩ := b6_nat_hilbertBasis_of_closed K (by simp [K]) hi
  have hs : Function.Surjective K.subtypeₗᵢ := fun x => ⟨⟨x, Submodule.mem_top⟩, rfl⟩
  let e := LinearIsometryEquiv.ofSurjective K.subtypeₗᵢ hs
  exact ⟨e.symm.trans b.repr⟩

theorem descent {r : ℕ} (hf : ¬ FiniteDimensional ℂ F)
    (h : ∀ V : F ≃ₗᵢ[ℂ] F, InfiniteShift (ampShift V r) → InfiniteShift V)
    (U : E ≃ₗᵢ[ℂ] E) (ha : InfiniteShift (ampShift U r)) : InfiniteShift U := by
  have he : ¬ FiniteDimensional ℂ E := by
    intro hfin
    let e := PiLp.continuousLinearEquiv (p := 2) (𝕜 := ℂ) (β := fun _ : Fin r => E)
    letI : FiniteDimensional ℂ (PiLp 2 (fun _ : Fin r => E)) :=
      Module.Finite.equiv e.symm.toLinearEquiv
    obtain ⟨K, _, hk⟩ := ha
    exact hk inferInstance
  obtain ⟨a⟩ := coordinates he
  obtain ⟨b⟩ := coordinates hf
  let J := a.trans b.symm
  have hj := intertwines J U
  exact infinite (reverse hj) (h (move J U) (amplified hj r ha))

end Shifts.Transport
