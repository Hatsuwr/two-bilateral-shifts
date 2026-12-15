import Shifts.PhaseBoundedL2MultBound
import Shifts.PhaseBoundedL2Rotation

noncomputable section
namespace Shifts.PhaseBoundedL2
open MeasureTheory Filter
open scoped ENNReal InnerProductSpace ComplexConjugate

private theorem phaseMemLp_conj {f : UnitAddCircle → ℂ} {p : ℝ≥0∞}
    (hf : MemLp f p circleHaar) : MemLp (fun x => conj (f x)) p circleHaar := by
  apply hf.congr_norm (g := fun x => conj (f x))
    (Complex.continuous_conj.comp_aestronglyMeasurable hf.1)
  exact Eventually.of_forall fun x => (Complex.norm_conj (f x)).symm

private theorem conj_memLp (f : PhaseBoundedL2) :
    MemLp (fun x => conj (f.1 x)) 2 circleHaar := phaseMemLp_conj (Lp.memLp f.1)

def conjugate (f : PhaseBoundedL2) : PhaseBoundedL2 :=
  ⟨(conj_memLp f).toLp _, (phaseMemLp_conj f.bounded).ae_eq (conj_memLp f).coeFn_toLp.symm⟩

theorem conjugate_ae (f : PhaseBoundedL2) : (conjugate f).1 =ᵐ[circleHaar] fun x => conj (f.1 x) :=
  (conj_memLp f).coeFn_toLp

private theorem lp_norm_eq_of_ae_norm_eq (f g : PhaseL2)
    (h : ∀ᵐ x ∂circleHaar, ‖f x‖ = ‖g x‖) : ‖f‖ = ‖g‖ :=
  le_antisymm (Lp.norm_le_norm_of_ae_le (h.mono fun _ hx => hx.le))
    (Lp.norm_le_norm_of_ae_le (h.mono fun _ hx => hx.ge))

theorem conjugate_isometry : Isometry conjugate := by
  rw [isometry_iff_dist_eq]
  intro f g
  rw [dist_eq_norm, dist_eq_norm]
  change ‖(conjugate f).1 - (conjugate g).1‖ = ‖f.1 - g.1‖
  apply lp_norm_eq_of_ae_norm_eq
  filter_upwards [conjugate_ae f, conjugate_ae g, Lp.coeFn_sub (conjugate f).1 (conjugate g).1,
    Lp.coeFn_sub f.1 g.1] with x hf hg hfg hc
  rw [hfg, hc, Pi.sub_apply, Pi.sub_apply, hf, hg, ← map_sub, Complex.norm_conj]

theorem mul_adjoint_bounded (f g h : PhaseBoundedL2) :
    ⟪f*g, h⟫_ℂ = ⟪f, conjugate g * h⟫_ℂ := by
  change ⟪(f*g).1, h.1⟫_ℂ = ⟪f.1, (conjugate g*h).1⟫_ℂ
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mul_ae f g, mul_ae (conjugate g) h, conjugate_ae g] with x hl hr hg
  change ⟪(f*g).1 x, h.1 x⟫_ℂ = ⟪f.1 x, (conjugate g*h).1 x⟫_ℂ
  rw [hl, hr, hg, RCLike.inner_apply', RCLike.inner_apply', map_mul]
  ring

theorem mul_isometry_of_ae_norm_one (f : PhaseBoundedL2)
    (hf : ∀ᵐ x ∂circleHaar, ‖f.1 x‖ = 1) : Isometry (fun u : PhaseBoundedL2 => f*u) := by
  rw [isometry_iff_dist_eq]
  intro u v
  rw [dist_eq_norm, dist_eq_norm, ← mul_sub_eq]
  change ‖(f*(u-v)).1‖ = ‖(u-v).1‖
  apply lp_norm_eq_of_ae_norm_eq
  filter_upwards [mul_ae f (u-v), hf] with x hx hn
  rw [hx, norm_mul, hn, one_mul]

theorem ae_norm_one_of_mul_isometry (f : PhaseBoundedL2)
    (hf : Isometry (fun u : PhaseBoundedL2 => f*u)) : ∀ᵐ x ∂circleHaar, ‖f.1 x‖ = 1 := by
  have hb : FourierRules.MultBound f 1 := fun u v => by simp [hf.dist_eq u v]
  have hle := ae_le_one_of_multBound f hb
  have hnorm : ‖f.1‖ = 1 := by
    have hd := hf.dist_eq 1 0
    have hzero : f * 0 = 0 := by
      apply Subtype.ext
      apply Lp.ext
      filter_upwards [mul_ae f 0, Lp.coeFn_zero ℂ 2 circleHaar] with x hm h0
      change (f*0).1 x = (0 : PhaseL2) x
      change (f*0).1 x = f.1 x * (0 : PhaseL2) x at hm
      rw [hm, h0, Pi.zero_apply, mul_zero]
    rw [mul_one, hzero, dist_zero_right, dist_zero_right] at hd
    have ho : ‖(1 : PhaseBoundedL2)‖ = 1 := by
      simpa only [pow_zero, evalBounded_one] using evalBounded_pow_norm 0
    exact hd.trans ho
  have hsq := phaseL2_norm_sq_integral f.1
  rw [hnorm, one_pow] at hsq
  have hi : Integrable (fun x => ‖f.1 x‖^2) circleHaar :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp f.1).1).1 (Lp.memLp f.1)
  have hc : Integrable (fun _ : UnitAddCircle => (1 : ℝ)) circleHaar := integrable_const _
  have hab : (fun x => ‖f.1 x‖^2) ≤ᵐ[circleHaar] fun _ => (1 : ℝ) := hle.mono fun x hx => by
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hx 2
  have h : (fun x => ‖f.1 x‖^2) =ᵐ[circleHaar] fun _ => (1 : ℝ) :=
    (integral_eq_iff_of_ae_le hi hc hab).1 (by simpa using hsq.symm)
  exact h.mono fun x hx => by
    change ‖f.1 x‖^2 = 1 at hx
    nlinarith [norm_nonneg (f.1 x)]

theorem conjugate_inverse (f : PhaseBoundedL2)
    (hf : Isometry (fun u : PhaseBoundedL2 => f*u)) : conjugate f * f = 1 := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [mul_ae (conjugate f) f, conjugate_ae f, one_ae, ae_norm_one_of_mul_isometry f hf]
    with x hx hc ho hn
  rw [hx, hc, ho, Complex.conj_mul', hn]
  norm_num

end Shifts.PhaseBoundedL2
