import Shifts.B5PointwiseBasisInput
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

noncomputable section
namespace Shifts
open Set Filter MeasureTheory
open scoped InnerProductSpace

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [MeasurableSpace E] [BorelSpace E]

/-- Select a measurable countable family along a measurable index while
retaining strong a.e. measurability even without a global separability instance. -/
theorem b5_ae_countable_select (f : ℕ → X → E) (hf : ∀ j, AEStronglyMeasurable (f j) μ)
    (k : X → ℕ) (hk : AEMeasurable k μ) :
    AEStronglyMeasurable (fun x => f (k x) x) μ := by
  apply aestronglyMeasurable_iff_aemeasurable_separable.mpr
  constructor
  · let F := fun (z : X × ℕ) => (hf z.2).mk (f z.2) z.1
    have hF : Measurable F := measurable_from_prod_countable (fun j => (hf j).measurable_mk)
    have hsel := hF.comp (measurable_id.prodMk hk.measurable_mk)
    refine hsel.aemeasurable.congr ?_
    filter_upwards [ae_all_iff.mpr (fun j => (hf j).ae_eq_mk),hk.ae_eq_mk] with x hx hky
    change (hf (hk.mk k x)).mk (f (hk.mk k x)) x = f (k x) x
    rw [← hky]
    exact (hx _).symm
  · have h (j : ℕ) : ∃ t : Set E, TopologicalSpace.IsSeparable t ∧ (f j) ⁻¹' t ∈ ae μ :=
      (aestronglyMeasurable_iff_aemeasurable_separable.mp (hf j)).2
    choose t ht hm using h
    refine ⟨⋃ j, t j, .iUnion ht, ?_⟩
    filter_upwards [ae_all_iff.mpr hm] with x hx
    exact mem_iUnion_of_mem (k x) (hx (k x))

/-- The first nonzero term; only the harmless no-pivot case defaults to zero. -/
def b5_firstNonzeroIndex (f : ℕ → X → E) (x : X) : ℕ := by
  classical
  exact if h : ∃ j, f j x ≠ 0 then Nat.find h else 0

theorem b5_firstNonzeroIndex_of_exists (f : ℕ → X → E) (x : X) (h : ∃ j, f j x ≠ 0) :
    f (b5_firstNonzeroIndex f x) x ≠ 0 ∧ ∀ j < b5_firstNonzeroIndex f x, f j x = 0 := by
  classical
  unfold b5_firstNonzeroIndex
  rw [dif_pos h]
  exact ⟨Nat.find_spec h, fun j hj => not_not.mp (Nat.find_min h hj)⟩

theorem b5_firstNonzeroIndex_congr {f g : ℕ → X → E} {x : X} (h : ∀ j, f j x = g j x) :
    b5_firstNonzeroIndex f x = b5_firstNonzeroIndex g x := by
  classical
  unfold b5_firstNonzeroIndex
  have he : (∃ j, f j x ≠ 0) ↔ ∃ j, g j x ≠ 0 := by simp only [h]
  by_cases hf : ∃ j, f j x ≠ 0
  · rw [dif_pos hf,dif_pos (he.mp hf)]
    exact Nat.find_congr' (fun {j} => by rw [h j])
  · rw [dif_neg hf,dif_neg (fun h => hf (he.mpr h))]

theorem b5_firstNonzeroIndex_measurable (f : ℕ → X → E) (hf : ∀ j, Measurable (f j)) :
    Measurable (b5_firstNonzeroIndex f) := by
  classical
  let q (x : X) (j : ℕ) := f j x ≠ 0 ∨ (j = 0 ∧ ∀ k, f k x = 0)
  have hq (x : X) : ∃ j, q x j := by
    by_cases h : ∃ j, f j x ≠ 0
    · obtain ⟨j,hj⟩ := h
      exact ⟨j,Or.inl hj⟩
    · exact ⟨0,Or.inr ⟨rfl,fun k => not_not.mp (fun hne => h ⟨k,hne⟩)⟩⟩
  have hu : (fun x => Nat.find (hq x)) = b5_firstNonzeroIndex f := by
    funext x
    unfold b5_firstNonzeroIndex
    by_cases h : ∃ j, f j x ≠ 0
    · rw [dif_pos h]
      obtain ⟨j,hj⟩ := h
      exact Nat.find_congr' (fun {k} => ⟨fun hk => hk.elim id (fun hh => (hj (hh.2 j)).elim),
        Or.inl⟩)
    · rw [dif_neg h]
      exact (Nat.find_eq_zero (hq x)).mpr (Or.inr ⟨rfl,fun k => not_not.mp (fun hne => h ⟨k,hne⟩)⟩)
  rw [← hu]
  apply measurable_find hq
  intro j
  have h0 : MeasurableSet {x | ∀ k, f k x = 0} := by
    convert (MeasurableSet.iInter (fun k => (hf k) (measurableSet_singleton (0 : E)))) using 1
    ext x
    simp
  exact ((hf j) (measurableSet_singleton (0 : E))).compl.union
    ((MeasurableSet.const (j = 0)).inter h0)

theorem b5_firstNonzeroIndex_aeMeasurable (f : ℕ → X → E)
    (hf : ∀ j, AEStronglyMeasurable (f j) μ) :
    AEMeasurable (b5_firstNonzeroIndex f) μ := by
  let g (j : ℕ) := (hf j).mk (f j)
  refine (b5_firstNonzeroIndex_measurable g (fun j => (hf j).measurable_mk)).aemeasurable.congr ?_
  filter_upwards [ae_all_iff.mpr (fun j => (hf j).ae_eq_mk)] with x hx
  exact b5_firstNonzeroIndex_congr (fun j => (hx j).symm)

theorem b5_firstNonzero_vector_aestronglyMeasurable (f : ℕ → X → E)
    (hf : ∀ j, AEStronglyMeasurable (f j) μ) :
    AEStronglyMeasurable (fun x => f (b5_firstNonzeroIndex f x) x) μ :=
  b5_ae_countable_select f hf _ (b5_firstNonzeroIndex_aeMeasurable f hf)

theorem b5_finiteResidual_aestronglyMeasurable {m : ℕ}
    (u : Fin m → X → E) (f : X → E)
    (hu : ∀ i, AEStronglyMeasurable (u i) μ) (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun x => f x - ∑ i : Fin m, ⟪u i x,f x⟫_ℂ • u i x) μ := by
  refine hf.sub (Finset.aestronglyMeasurable_sum Finset.univ ?_)
  intro i _
  exact ((hu i).inner hf).smul (hu i)

theorem b5_normalize_aestronglyMeasurable {f : X → E} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun x => ((‖f x‖ : ℝ)⁻¹ : ℂ) • f x) μ := by
  have h : AEStronglyMeasurable (fun x => ‖f x‖⁻¹) μ :=
    hf.norm.aemeasurable.inv.aestronglyMeasurable
  simpa only [Complex.ofReal_inv] using (Complex.continuous_ofReal.comp_aestronglyMeasurable h).smul hf

end Shifts
