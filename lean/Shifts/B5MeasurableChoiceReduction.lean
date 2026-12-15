import Shifts.B5UnamplifiedPullback

namespace Shifts

/-- The outstanding measurable basis statement. The inputs already provide
measurable evaluations of the orthogonal projections, a common conull set
of infinite fibre ranks, and a fixed countable total projected sequence. -/
def B5MeasurableFrameChoice : Prop :=
  ∀ {r : ℕ} (hr : 0 < r) {M : B6CircleSplit r ⟨0,hr⟩} (F : B5FieldSplit M),
    Nonempty (B5MeasurableFrame F)

/-- No measurable basis assumption remains hidden in an operator-model
conversion or in finite-amplification descent. -/
theorem phaseB5_descent_of_measurableChoice (hW : B5MeasurableFrameChoice) (n : ℕ) :
    PhaseB5Descent n := by
  intro T hT
  have hr : 0 < n+1 := Nat.succ_pos n
  obtain ⟨U,hU⟩ := phaseB5_amp_circle_model hT
  let M := b6_circleSplit_of_model ⟨0,hr⟩ U hU
  obtain ⟨F⟩ := b5_field_split hr M
  obtain ⟨W⟩ := hW hr F
  exact b5_unamplified_of_frame ⟨0,hr⟩ T U hU W

end Shifts
