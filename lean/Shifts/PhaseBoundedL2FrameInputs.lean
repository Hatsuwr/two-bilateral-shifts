import Shifts.PhaseBoundedL2DetStage

noncomputable section
namespace Shifts.PhaseBoundedL2
open MeasureTheory Filter Polynomial
open scoped ENNReal Matrix

def ofBoundedFunction (f : UnitAddCircle → ℂ) (hfm : AEStronglyMeasurable f circleHaar)
    (C : ℝ) (hC : ∀ᵐ x ∂circleHaar, ‖f x‖ ≤ C) : PhaseBoundedL2 :=
  ⟨(MemLp.of_bound hfm C hC : MemLp f 2 circleHaar).toLp f,
    (memLp_top_of_bound hfm C hC).ae_eq (MemLp.of_bound hfm C hC : MemLp f 2 circleHaar).coeFn_toLp.symm⟩

theorem ofBoundedFunction_ae (f : UnitAddCircle → ℂ)
    (hfm : AEStronglyMeasurable f circleHaar) (C : ℝ) (hC : ∀ᵐ x ∂circleHaar, ‖f x‖ ≤ C) :
    (ofBoundedFunction f hfm C hC).1 =ᵐ[circleHaar] f :=
  (MemLp.of_bound hfm C hC : MemLp f 2 circleHaar).coeFn_toLp

theorem eLpNorm_sub_eq_ofReal_dist (f g : PhaseBoundedL2) :
    eLpNorm (fun x => f.1 x - g.1 x) 2 circleHaar = ENNReal.ofReal (dist f g) := by
  change _ = ENNReal.ofReal (dist f.1 g.1)
  rw [dist_eq_norm, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  exact eLpNorm_congr_ae (Lp.coeFn_sub f.1 g.1).symm

theorem boundedDet_metric {s : ℕ} (M : Matrix (Fin s) (Fin s) PhaseBoundedL2)
    (d : ℕ) (z : ℂ) :
    eLpNorm (fun x => (Matrix.of fun i j => (M i j).1 x).det - circleCoord x ^ d * z) 2 circleHaar =
      ENNReal.ofReal (dist (boundedDet M) (z • evalBounded ((X : ℂ[X])^d))) := by
  rw [← eLpNorm_sub_eq_ofReal_dist]
  apply eLpNorm_congr_ae
  filter_upwards [boundedDet_ae M, evalBounded_ae ((X : ℂ[X])^d),
    Lp.coeFn_smul z (evalBounded ((X : ℂ[X])^d)).1] with x hdet he hs
  change _ = (boundedDet M).1 x - (z • (evalBounded ((X : ℂ[X])^d)).1) x
  rw [hdet, hs, Pi.smul_apply, he, eval_pow, eval_X, smul_eq_mul, mul_comm z]

theorem determinantStage_entries {s q d : ℕ} {a : UnitAddCircle} {ρ : ℝ}
    (hq : 0 < q) (hρ : 0 < ρ) {f : PhaseBoundedL2}
    (ho : (circleModel a).OrbitData q d f)
    (M : ℕ → Matrix (Fin s) (Fin s) PhaseBoundedL2)
    (hdet : ∀ r < q, rotate (r • a) f = boundedDet (M r))
    (hb : ∀ r < q, ∀ i j, ∀ᵐ x ∂circleHaar, ‖(M r i j).1 x‖ ≤ 1)
    (ha : ∀ r < q, ∀ i j, ∃ P : ℂ[X],
      dist (M r i j) (evalBounded P) ≤
        2 * b2Tolerance (determinantStage s q d a ρ hq hρ).tolerance) :
    (determinantStage s q d a ρ hq hρ).Entries f := by
  apply Stage.entries_of_scalar_approx _ determinantStage_scalar ho (fun r => encodedEntry (M r))
  · exact hdet
  · intro r hr i hi j hj
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 hj
    unfold encodedEntry
    rw [dif_pos v.isLt]
    exact multBound_of_ae_le _ (by norm_num) (hb r hr _ _)
  · intro r hr i hi j hj
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 hj
    unfold encodedEntry
    rw [dif_pos v.isLt]
    exact ha r hr _ _


theorem norm_eq_one_of_ae_norm_one (f : PhaseBoundedL2)
    (hf : ∀ᵐ x ∂circleHaar, ‖f.1 x‖ = 1) : ‖f‖ = 1 := by
  have h := phaseL2_norm_sq_integral f.1
  have hi : (∫ x, ‖f.1 x‖^2 ∂circleHaar) = 1 := by
    calc
      _ = ∫ _x : UnitAddCircle, (1 : ℝ) ∂circleHaar := by
        apply integral_congr_ae
        exact hf.mono fun x hx => by simp [hx]
      _ = 1 := by simp
  rw [hi] at h
  change ‖f.1‖ = 1
  nlinarith [norm_nonneg f.1]

theorem orbitData_of_ae {a : UnitAddCircle} {q d : ℕ} (f : PhaseBoundedL2)
    (hf : ∀ᵐ x ∂circleHaar, ‖f.1 x‖ = 1)
    (β : ℂ) (hβ : ‖β‖ = 1)
    (hprod : ∀ᵐ x ∂circleHaar,
      (∏ r ∈ Finset.range q, f.1 (haarRotate (r • a) x)) = β * circleCoord x^(d*q)) :
    (circleModel a).OrbitData q d f := by
  refine ⟨norm_eq_one_of_ae_norm_one f hf, ?_, ⟨β, hβ, ?_⟩⟩
  · intro i hi
    change Isometry (fun u : PhaseBoundedL2 => rotate (i • a) f * u)
    apply mul_isometry_of_ae_norm_one
    filter_upwards [rotate_ae (i • a) f,
      (haarRotate_preserves (i • a)).quasiMeasurePreserving.tendsto_ae hf] with x hx hfx
    rw [hx]
    exact hfx
  · change (∏ i ∈ Finset.range q, rotate (i • a) f) = β • evalBounded ((X : ℂ[X])^(d*q))
    apply Subtype.ext
    apply Lp.ext
    have he : ∀ᵐ x ∂circleHaar, ∀ i ∈ Finset.range q,
        (rotate (i • a) f).1 x = f.1 (haarRotate (i • a) x) := by
      have e := Filter.eventually_all.2 fun i : {i // i ∈ Finset.range q} => rotate_ae (i.1 • a) f
      exact e.mono fun _ hx i hi => hx ⟨i,hi⟩
    filter_upwards [prod_ae (Finset.range q) (fun i => rotate (i • a) f), he, hprod,
      evalBounded_ae ((X : ℂ[X])^(d*q)), Lp.coeFn_smul β (evalBounded ((X : ℂ[X])^(d*q))).1]
      with x hL hrot hR hP hS
    change (∏ i ∈ Finset.range q, rotate (i • a) f).1 x = (β • (evalBounded ((X : ℂ[X])^(d*q))).1) x
    rw [hL, hS, Pi.smul_apply, hP]
    change (∏ r ∈ Finset.range q, (rotate (r • a) f).1 x) = β * ((X : ℂ[X])^(d*q)).eval (circleCoord x)
    rw [eval_pow, eval_X, ← hR]
    exact Finset.prod_congr rfl hrot

end Shifts.PhaseBoundedL2
