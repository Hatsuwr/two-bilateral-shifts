import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
namespace Shifts.A2HilbertTowerCarrier
open Filter Topology
open scoped InnerProductSpace BigOperators

variable (V : ℕ → Type*)
variable [∀ m, NormedAddCommGroup (V m)] [∀ m, InnerProductSpace ℂ (V m)]
variable [∀ m, CompleteSpace (V m)]

/-- Concrete Hilbert carrier built as the ℓ² direct sum of stage increments `V m`. -/
abbrev TowerH := lp V 2

/-- Stage `m` realized as the finite ℓ² sum of increments `0 .. m`. -/
abbrev StageK (m : ℕ) := PiLp 2 (fun i : Fin (m + 1) => V i.1)

private theorem memℓp_of_support_range (m : ℕ) (f : ∀ n, V n)
    (hf : ∀ n, ¬ n < m + 1 → f n = 0) : Memℓp f 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  refine summable_of_ne_finset_zero (s := Finset.range (m + 1)) fun n hn => ?_
  have hlt : ¬ n < m + 1 := by simpa [Finset.mem_range] using hn
  simp [hf n hlt]

private def stageEmbedFun (m : ℕ) (v : StageK V m) : TowerH V :=
  ⟨fun n => if h : n < m + 1 then v ⟨n, h⟩ else 0,
   memℓp_of_support_range V m _ fun n h => by simp [h]⟩

private theorem norm_sq_stageEmbedFun (m : ℕ) (v : StageK V m) :
    ‖stageEmbedFun V m v‖ ^ 2 = ‖v‖ ^ 2 := by
  have htsum : ‖stageEmbedFun V m v‖ ^ 2 = ∑' n, ‖stageEmbedFun V m v n‖ ^ 2 := by
    simpa [Real.rpow_two] using lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
      (stageEmbedFun V m v)
  rw [htsum, tsum_eq_sum (s := Finset.range (m + 1))]
  · rw [PiLp.norm_sq_eq_of_L2]
    symm
    refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
    · exact fun i _ => Finset.mem_range.mpr i.isLt
    · exact fun i _ j _ h => Fin.ext h
    · intro n hn
      exact ⟨⟨n, Finset.mem_range.mp hn⟩, Finset.mem_univ _, rfl⟩
    · intro i _
      simp [stageEmbedFun, i.isLt]
  · intro n hn
    have hlt : ¬ n < m + 1 := by simpa [Finset.mem_range] using hn
    simp [stageEmbedFun, hlt]

/-- Isometric embedding of stage `m` into the Hilbert tower `lp V 2`. -/
def stageEmbed (m : ℕ) : StageK V m →ₗᵢ[ℂ] TowerH V where
  toLinearMap :=
    { toFun := stageEmbedFun V m
      map_add' := fun u v => by
        ext n; by_cases h : n < m + 1 <;> simp [stageEmbedFun, h]
      map_smul' := fun c v => by
        ext n; by_cases h : n < m + 1 <;> simp [stageEmbedFun, h] }
  norm_map' := fun v => by
    change ‖stageEmbedFun V m v‖ = ‖v‖
    have hsq := norm_sq_stageEmbedFun V m v
    nlinarith [norm_nonneg (stageEmbedFun V m v), norm_nonneg v]

@[simp] theorem stageEmbed_apply (m : ℕ) (v : StageK V m) (n : ℕ) :
    stageEmbed V m v n = if h : n < m + 1 then v ⟨n, h⟩ else 0 := rfl

private def stepEmbedFun (m : ℕ) (v : StageK V m) : StageK V (m + 1) :=
  (WithLp.equiv 2 (∀ i : Fin (m + 2), V i.1)).symm fun i =>
    if h : i.1 < m + 1 then v ⟨i.1, h⟩ else 0

/-- Isometric inclusion of stage `m` into stage `m + 1` (zero in the new increment). -/
def stepEmbed (m : ℕ) : StageK V m →ₗᵢ[ℂ] StageK V (m + 1) where
  toLinearMap :=
    { toFun := stepEmbedFun V m
      map_add' := fun u v => by
        apply (WithLp.equiv 2 _).injective; funext i
        by_cases h : i.1 < m + 1 <;> simp [stepEmbedFun, h]
      map_smul' := fun c v => by
        apply (WithLp.equiv 2 _).injective; funext i
        by_cases h : i.1 < m + 1 <;> simp [stepEmbedFun, h] }
  norm_map' := fun v => by
    have hcomp : stageEmbed V (m + 1) (stepEmbedFun V m v) = stageEmbed V m v := by
      ext n
      by_cases h1 : n < m + 1
      · have h2 : n < m + 2 := Nat.lt_succ_of_lt h1
        simp [stageEmbed, stageEmbedFun, stepEmbedFun, h1, h2]
      · by_cases h2 : n < m + 2 <;> simp [stageEmbed, stageEmbedFun, stepEmbedFun, h1, h2]
    have h1 := (stageEmbed V (m + 1)).norm_map (stepEmbedFun V m v)
    have h2 := (stageEmbed V m).norm_map v
    exact h1.symm.trans ((congrArg norm hcomp).trans h2)

theorem stageEmbed_comp_stepEmbed (m : ℕ) (v : StageK V m) :
    stageEmbed V (m + 1) (stepEmbed V m v) = stageEmbed V m v := by
  ext n
  by_cases h1 : n < m + 1
  · have h2 : n < m + 2 := Nat.lt_succ_of_lt h1
    simp [stageEmbed, stageEmbedFun, stepEmbed, stepEmbedFun, h1, h2]
  · by_cases h2 : n < m + 2 <;> simp [stageEmbed, stageEmbedFun, stepEmbed, stepEmbedFun, h1, h2]

private def stageProjFun (m : ℕ) (x : TowerH V) : TowerH V :=
  ⟨fun n => if n < m + 1 then x n else 0,
   memℓp_of_support_range V m _ fun n h => by simp [h]⟩

private theorem summable_norm_sq (x : TowerH V) : Summable (fun n => ‖x n‖ ^ 2) := by
  have hx := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp x.2
  simpa [Real.rpow_two] using hx

private theorem norm_stageProjFun_le (m : ℕ) (x : TowerH V) :
    ‖stageProjFun V m x‖ ≤ 1 * ‖x‖ := by
  have h1 : ‖stageProjFun V m x‖ ^ 2 = ∑ n ∈ Finset.range (m + 1), ‖x n‖ ^ 2 := by
    have htsum : ‖stageProjFun V m x‖ ^ 2 = ∑' n, ‖stageProjFun V m x n‖ ^ 2 := by
      simpa [Real.rpow_two] using lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
        (stageProjFun V m x)
    rw [htsum, tsum_eq_sum (s := Finset.range (m + 1))]
    · refine Finset.sum_congr rfl fun n hn => ?_
      simp [stageProjFun, Finset.mem_range.mp hn]
    · intro n hn
      have hlt : ¬ n < m + 1 := by simpa [Finset.mem_range] using hn
      simp [stageProjFun, hlt]
  have h2 : ‖x‖ ^ 2 = ∑' n, ‖x n‖ ^ 2 := by
    simpa [Real.rpow_two] using lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) x
  have hle : ‖stageProjFun V m x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [h1, h2]
    exact sum_le_tsum (Finset.range (m + 1)) (fun n _ => sq_nonneg ‖x n‖) (summable_norm_sq V x)
  rw [one_mul]
  nlinarith [norm_nonneg (stageProjFun V m x), norm_nonneg x]

/-- Orthogonal truncation projection onto the first `m + 1` increments. -/
def stageProj (m : ℕ) : TowerH V →L[ℂ] TowerH V :=
  LinearMap.mkContinuous
    { toFun := stageProjFun V m
      map_add' := fun x y => by ext n; by_cases h : n < m + 1 <;> simp [stageProjFun, h]
      map_smul' := fun c x => by ext n; by_cases h : n < m + 1 <;> simp [stageProjFun, h] }
    1 (norm_stageProjFun_le V m)

@[simp] theorem stageProj_apply (m : ℕ) (x : TowerH V) (n : ℕ) :
    stageProj V m x n = if n < m + 1 then x n else 0 := rfl

theorem stageProj_opNorm_le (m : ℕ) : ‖stageProj V m‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem stageProj_idem (m : ℕ) (x : TowerH V) :
    stageProj V m (stageProj V m x) = stageProj V m x := by
  ext n; by_cases h : n < m + 1 <;> simp [h]

theorem stageProj_inner_symm (m : ℕ) (x y : TowerH V) :
    ⟪stageProj V m x, y⟫_ℂ = ⟪x, stageProj V m y⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n => ?_
  by_cases h : n < m + 1 <;> simp [h]

theorem stageProj_stageEmbed (m : ℕ) (v : StageK V m) :
    stageProj V m (stageEmbed V m v) = stageEmbed V m v := by
  ext n; by_cases h : n < m + 1 <;> simp [h]

theorem stageProj_mem_range (m : ℕ) (x : TowerH V) :
    stageProj V m x ∈ LinearMap.range (stageEmbed V m).toLinearMap := by
  refine ⟨(WithLp.equiv 2 (∀ i : Fin (m + 1), V i.1)).symm fun i => x i.1, ?_⟩
  ext n; by_cases h : n < m + 1 <;> simp [h]

/-- Tail norm squared equals the tail of `∑' n, ‖x n‖ ^ 2`. -/
theorem norm_sq_sub_stageProj (m : ℕ) (x : TowerH V) :
    ‖x - stageProj V m x‖ ^ 2 = (∑' n, ‖x n‖ ^ 2) - ∑ n ∈ Finset.range (m + 1), ‖x n‖ ^ 2 := by
  have h1 : ‖x - stageProj V m x‖ ^ 2 = ∑' n, ‖(x - stageProj V m x) n‖ ^ 2 := by
    simpa [Real.rpow_two] using lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
      (x - stageProj V m x)
  have h2 : ∑ n ∈ Finset.range (m + 1), ‖x n‖ ^ 2 = ∑' n, ‖stageProj V m x n‖ ^ 2 := by
    rw [tsum_eq_sum (s := Finset.range (m + 1))]
    · refine Finset.sum_congr rfl fun n hn => by simp [Finset.mem_range.mp hn]
    · intro n hn
      have hlt : ¬ n < m + 1 := by simpa [Finset.mem_range] using hn
      simp [hlt]
  have hadd : (∑' n, ‖stageProj V m x n‖ ^ 2) + (∑' n, ‖(x - stageProj V m x) n‖ ^ 2) =
      ∑' n, ‖x n‖ ^ 2 := by
    rw [← tsum_add (summable_norm_sq V (stageProj V m x)) (summable_norm_sq V (x - stageProj V m x))]
    refine tsum_congr fun n => ?_
    by_cases h : n < m + 1 <;> simp [h]
  linarith [h1, h2, hadd]

theorem stageProj_tendsto (x : TowerH V) :
    Tendsto (fun m => stageProj V m x) atTop (𝓝 x) := by
  have h := (lp.hasSum_single (p := 2) (by norm_num) x).tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)
  convert h using 1
  funext m
  ext n
  by_cases hn : n < m + 1 <;>
    simp [stageProj_apply, lp.coeFn_sum, lp.coeFn_single, Finset.sum_apply,
      Finset.sum_pi_single, Finset.mem_range, hn]

theorem norm_sub_stageProj_tendsto_zero (x : TowerH V) :
    Tendsto (fun m => ‖x - stageProj V m x‖) atTop (𝓝 0) := by
  have hc : Tendsto (fun _ : ℕ => x) atTop (𝓝 x) := tendsto_const_nhds
  simpa using (hc.sub (stageProj_tendsto V x)).norm

/-- The finite-stage union inside `TowerH V`. -/
def stageUnion : Submodule ℂ (TowerH V) :=
  ⨆ m : ℕ, LinearMap.range (stageEmbed V m).toLinearMap

theorem dense_stageUnion : Dense (stageUnion V : Set (TowerH V)) := by
  intro x
  refine mem_closure_of_tendsto (stageProj_tendsto V x) (Eventually.of_forall fun m => ?_)
  exact Submodule.mem_iSup_of_mem m (stageProj_mem_range V m x)

end Shifts.A2HilbertTowerCarrier

#print axioms Shifts.A2HilbertTowerCarrier.stageEmbed
#print axioms Shifts.A2HilbertTowerCarrier.stepEmbed
#print axioms Shifts.A2HilbertTowerCarrier.stageEmbed_comp_stepEmbed
#print axioms Shifts.A2HilbertTowerCarrier.stageProj
#print axioms Shifts.A2HilbertTowerCarrier.stageProj_opNorm_le
#print axioms Shifts.A2HilbertTowerCarrier.stageProj_tendsto
#print axioms Shifts.A2HilbertTowerCarrier.norm_sub_stageProj_tendsto_zero
#print axioms Shifts.A2HilbertTowerCarrier.dense_stageUnion
