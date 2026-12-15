import Shifts.B5CirclePowers

noncomputable section
namespace Shifts
open MeasureTheory
open scoped InnerProductSpace

def b5_fibreBasis : HilbertBasis ℕ ℂ B6CountableFibre :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)

def b5_constBasis (j : ℕ) : B6CircleL2 := Lp.const 2 circleHaar (b5_fibreBasis j)

theorem b5_constBasis_ae (j : ℕ) :
    b5_constBasis j =ᵐ[circleHaar] fun _ => b5_fibreBasis j := Lp.coeFn_const 2 circleHaar (b5_fibreBasis j)

theorem b5_projection_adjoint {r : ℕ} {a₀ : Fin r} (M : B6CircleSplit r a₀) (a : Fin r) :
    ContinuousLinearMap.adjoint (M.P a) = M.P a := by
  ext1 f
  apply ext_inner_left ℂ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact M.p_symmetric a g f

/-- The projected fibre columns already obey the projection Gram identity
simultaneously on one conull set. This does not use a rational-dense field
extension or measurable Gram–Schmidt. -/
theorem b5_projected_columns_gram {r : ℕ} {a₀ : Fin r} (M : B6CircleSplit r a₀) :
    ∀ᵐ y ∂circleHaar, ∀ (a : Fin r) (i j : ℕ),
      ⟪M.P a (b5_constBasis i) y, M.P a (b5_constBasis j) y⟫_ℂ =
        ⟪b5_fibreBasis i, M.P a (b5_constBasis j) y⟫_ℂ := by
  have h (a : Fin r) (i j : ℕ) : ∀ᵐ y ∂circleHaar,
      ⟪M.P a (b5_constBasis i) y, M.P a (b5_constBasis j) y⟫_ℂ =
        ⟪b5_fibreBasis i, M.P a (b5_constBasis j) y⟫_ℂ := by
    have hp := b5_ae_adjoint_pairing_of_circle_commute M.Z M.z_apply (M.P a)
      (M.p_commute a) (b5_constBasis i) (M.P a (b5_constBasis j))
    rw [M.p_idem, b5_projection_adjoint] at hp
    filter_upwards [hp, b5_constBasis_ae i] with y hy hc
    exact hy.symm.trans (congrArg (fun u : B6CountableFibre => ⟪u,M.P a (b5_constBasis j) y⟫_ℂ) hc)
  exact ae_all_iff.mpr (fun a => ae_all_iff.mpr (fun i => ae_all_iff.mpr (h a i)))

end Shifts
