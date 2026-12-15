import Shifts.B4Core

/-! A wandering column is the image of the Fourier generator under a shift
intertwining isometry. Each coordinate is therefore a contractive multiplier. -/
noncomputable section
namespace Shifts.B4
open Set Filter Topology
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {S U : E ≃ₗᵢ[ℂ] E} {n : ℕ} {M : Submodule ℂ (Fin n → E)} {e : E}

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem column_map [CompleteSpace E] [CompleteSpace F] (he : FourierGenerator S e)
    (hu : ‖e‖ = 1) (w : ℤ → F) (hw : Orthonormal ℂ w) :
    ∃ B : E →ₗᵢ[ℂ] F, ∀ k : ℤ, B ((S ^ k) e) = w k := by
  let f := fun k : ℤ => ((S ^ k) e, w k)
  let L := Submodule.span ℂ (range f)
  have hpair (x : E × F) (hx : x ∈ L) (y : E × F) (hy : y ∈ L) :
      ⟪x.1, y.1⟫_ℂ = ⟪x.2, y.2⟫_ℂ := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j, rfl⟩ := hy
        change ⟪(S ^ i) e, (S ^ j) e⟫_ℂ = ⟪w i, w j⟫_ℂ
        by_cases h : i = j
        · subst j
          rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
            LinearIsometryEquiv.norm_map, hu, hw.1]
        · exact ((he.orthonormal hu).inner_eq_zero h).trans (hw.inner_eq_zero h).symm
      | zero => simp
      | add _ _ _ _ h g => simp only [Prod.fst_add, Prod.snd_add, inner_add_right, h, g]
      | smul _ _ _ h => simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_right, h]
    | zero => simp
    | add _ _ _ _ h g => simp only [Prod.fst_add, Prod.snd_add, inner_add_left, h, g]
    | smul _ _ _ h => simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_left, h]
  let G := L.topologicalClosure
  have hn (z : G) : ‖z.val.1‖ = ‖z.val.2‖ := by
    have hc : IsClosed {x : E × F | ‖x.1‖ = ‖x.2‖} :=
      isClosed_eq continuous_fst.norm continuous_snd.norm
    refine closure_minimal (s := (L : Set (E × F))) ?_ hc z.property
    intro x hx
    exact (sq_eq_sq₀ (norm_nonneg x.1) (norm_nonneg x.2)).mp (by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), hpair x hx x hx])
  let A : G →ₗᵢ[ℂ] E := ⟨(LinearMap.fst ℂ E F).comp G.subtype, fun z => by
    change ‖z.val.1‖ = ‖z.val‖
    rw [Prod.norm_def, hn, max_self]⟩
  let B : G →ₗᵢ[ℂ] F := ⟨(LinearMap.snd ℂ E F).comp G.subtype, fun z => by
    change ‖z.val.2‖ = ‖z.val‖
    rw [Prod.norm_def, hn, max_self]⟩
  let g (k : ℤ) : G := ⟨f k, L.le_topologicalClosure (Submodule.subset_span (mem_range_self k))⟩
  have ha : Function.Surjective A := by
    intro x
    apply A.isometry.isClosedEmbedding.isClosed_range.mem_of_tendsto (he x)
    refine Eventually.of_forall fun t => ⟨∑ k ∈ t, ⟪(S ^ k) e, x⟫_ℂ • g k, ?_⟩
    simp only [map_sum, map_smul]
    rfl
  let J := LinearIsometryEquiv.ofSurjective A ha
  refine ⟨B.comp J.symm.toLinearIsometry, fun k => ?_⟩
  change B (J.symm (J (g k))) = w k
  rw [J.symm_apply_apply]
  rfl


variable [CompleteSpace E]

/-- Contractive multiplier for an individual coordinate of a normalized column. -/
theorem unit_multiplier (he : FourierGenerator S e) (hu : ‖e‖ = 1)
    {w : PiLp 2 (fun _ : Fin n => E)}
    (hw : Orthonormal ℂ (fun k : ℤ => (ampShift S n ^ k) w)) (i : Fin n) :
    ∃ B : shiftCommutant S, ‖B‖ ≤ 1 ∧ B.val e = w i := by
  letI : CompleteSpace (PiLp 2 (fun _ : Fin n => E)) :=
    inferInstanceAs (CompleteSpace (Fin n → E))
  obtain ⟨L, hl⟩ := column_map he hu _ hw
  let B : E →L[ℂ] E :=
    (PiLp.proj 2 (fun _ : Fin n => E) i).comp L.toContinuousLinearMap
  have heq (k : ℤ) : B ((S ^ k) e) = (S ^ k) (w i) := by
    change L ((S ^ k) e) i = _
    rw [hl, ampShift_zpow_apply]
  have hc : B ∈ shiftCommutant S := by
    intro z
    have h1 := (B.comp (op S)).hasSum (he z)
    have h2 := ((op S).comp B).hasSum (he z)
    refine HasSum.unique (h1.congr_fun ?_) h2
    intro k
    simp only [map_smul, ContinuousLinearMap.comp_apply, heq]
    have step (x : E) : op S ((S ^ k) x) = (S ^ (1+k : ℤ)) x := by
      rw [zpow_add, zpow_one]; rfl
    rw [step, step, heq]
  refine ⟨⟨B,hc⟩, B.opNorm_le_bound zero_le_one ?_, ?_⟩
  · intro z
    change ‖L z i‖ ≤ 1 * ‖z‖
    exact (PiLp.norm_apply_le (L z) i).trans_eq (by rw [L.norm_map, one_mul])
  · simpa using heq 0

theorem wandering_bound (he : FourierGenerator S e) (hu : ‖e‖ = 1)
    (hs : Preserves M (op S)) {w : PiLp 2 (fun _ : Fin n => E)}
    (hw : w ∈ Wold.wander (ampShift S n) (hilbertCopy M))
    (i : Fin n) (A : E →L[ℂ] E) :
    ‖A (w i)‖ ≤ ‖w‖ * multiplierSeminorm S e A := by
  by_cases h : w = 0
  · subst w
    change ‖A 0‖ ≤ _
    simp
  let v := (‖w‖ : ℂ)⁻¹ • w
  have hv : v ∈ Wold.wander (ampShift S n) (hilbertCopy M) :=
    (Wold.wander _ _).smul_mem _ hw
  have hn : ‖v‖ = 1 := by simp [v, norm_smul, h]
  have ho : Orthonormal ℂ (fun k : ℤ => (ampShift S n ^ k) v) := by
    refine ⟨fun k => ((ampShift S n ^ k).norm_map _).trans hn, ?_⟩
    intro a b hab
    exact Wold.inner_translate_zero _ _ (fun x hx => hs _ hx) hv hv hab
  obtain ⟨B, hb, heq⟩ := unit_multiplier he hu ho i
  have hle := (multiplier_bound S e A B).trans
    (mul_le_mul_of_nonneg_left hb (apply_nonneg _ _))
  rw [heq, mul_one] at hle
  have heq' : w i = (‖w‖:ℂ) • v i := by
    have hc : (‖w‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
    exact congrArg (fun z : PiLp 2 (fun _ : Fin n => E) => z i)
      (smul_inv_smul₀ hc w).symm
  rw [heq', map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)

end Shifts.B4
