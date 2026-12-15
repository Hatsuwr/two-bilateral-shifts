import Shifts.B5MeasurableChoiceReduction

noncomputable section
namespace Shifts
open Filter MeasureTheory
open scoped InnerProductSpace

/-- A measurable Gram–Schmidt implementation can return pointwise
columns, without itself building L² elements or interacting with the
unamplified unitary. -/
structure B5PointwiseMeasurableBasis {r : ℕ} {a₀ : Fin r} {M : B6CircleSplit r a₀}
    (F : B5FieldSplit M) where
  v : ℕ → UnitAddCircle → B6CountableFibre
  measurable : ∀ j, AEStronglyMeasurable (v j) circleHaar
  gram : ∀ᵐ y ∂circleHaar, Orthonormal ℂ (fun j => v j y)
  fixed : ∀ᵐ y ∂circleHaar, ∀ j, F.P a₀ y (v j y) = v j y
  total : ∀ᵐ y ∂circleHaar, ∀ x : B6CountableFibre,
    F.P a₀ y x = x → (∀ j, ⟪v j y,x⟫_ℂ = 0) → x = 0

def B5PointwiseMeasurableBasis.toFrame {r : ℕ} {a₀ : Fin r} {M : B6CircleSplit r a₀}
    {F : B5FieldSplit M} (B : B5PointwiseMeasurableBasis F) : B5MeasurableFrame F := by
  have hm (j : ℕ) : MemLp (B.v j) 2 circleHaar := by
    apply (memLp_const (1 : ℝ) : MemLp (fun _ : UnitAddCircle => (1 : ℝ)) 2 circleHaar).of_le
      (B.measurable j)
    filter_upwards [B.gram] with y hy
    rw [hy.norm_eq_one j,norm_one]
  let w (j : ℕ) := (hm j).toLp (B.v j)
  have hw (j : ℕ) : w j =ᵐ[circleHaar] B.v j := MemLp.coeFn_toLp _
  have hw_all := ae_all_iff.mpr hw
  refine ⟨w,?_,?_,?_⟩
  · filter_upwards [B.gram,hw_all] with y hy hw'
    have he : (fun j => w j y) = fun j => B.v j y := funext hw'
    rwa [he]
  · intro j
    apply Lp.ext
    filter_upwards [F.p_apply a₀ (w j),hw j,B.fixed] with y ha hb hc
    rw [ha,hb,hc j]
  · filter_upwards [B.total,hw_all] with y htot hy
    intro x hfix horth
    apply htot x hfix
    intro j
    rw [← hy j]
    exact horth j

theorem b5_measurableChoice_of_pointwiseBasis
    (h : ∀ {r : ℕ} (hr : 0 < r) {M : B6CircleSplit r ⟨0,hr⟩} (F : B5FieldSplit M),
      Nonempty (B5PointwiseMeasurableBasis F)) : B5MeasurableFrameChoice := by
  intro r hr M F
  obtain ⟨W⟩ := h hr F
  exact ⟨W.toFrame⟩

end Shifts
