import Shifts.A2HilbertTowerCarrier
import Shifts.A2TowerSeparability
import Shifts.A3TowerDimension
import Shifts.A3StandardStageSeparation

noncomputable section
namespace Shifts.A2A3CarrierAdapter
open Filter A2HilbertTowerCarrier
open scoped InnerProductSpace Topology

variable (V : ℕ → Type*)
    [∀ m, NormedAddCommGroup (V m)] [∀ m, InnerProductSpace ℂ (V m)]
    [∀ m, CompleteSpace (V m)] [∀ m, FiniteDimensional ℂ (V m)]

abbrev ambientStage (m : ℕ) : Submodule ℂ (TowerH V) :=
  LinearMap.range (stageEmbed V m).toLinearMap

instance (m : ℕ) : FiniteDimensional ℂ (StageK V m) :=
  FiniteDimensional.of_injective
    (WithLp.linearEquiv 2 ℂ (∀ i : Fin (m + 1), V i.1)).toLinearMap
    (WithLp.linearEquiv 2 ℂ (∀ i : Fin (m + 1), V i.1)).injective

instance (m : ℕ) : CompleteSpace (ambientStage V m) := FiniteDimensional.complete ℂ _

omit [∀ m, FiniteDimensional ℂ (V m)] in
theorem ambientStage_mono : Monotone (ambientStage V) := by
  apply monotone_nat_of_le_succ
  intro m x hx
  obtain ⟨v, rfl⟩ := hx
  exact ⟨stepEmbed V m v, stageEmbed_comp_stepEmbed V m v⟩

omit [∀ m, FiniteDimensional ℂ (V m)] in
theorem ambientStage_dense : ⊤ ≤ (⨆ m, ambientStage V m).topologicalClosure := by
  intro x _
  exact dense_stageUnion V x

theorem ambientStage_orthogonalProjection (m : ℕ) (x : TowerH V) :
    ((ambientStage V m).orthogonalProjection x : TowerH V) = stageProj V m x := by
  apply Submodule.eq_orthogonalProjection_of_mem_of_inner_eq_zero
    (stageProj_mem_range V m x)
  intro y hy
  obtain ⟨v, rfl⟩ := hy
  change ⟪x - stageProj V m x, stageEmbed V m v⟫_ℂ = 0
  rw [inner_sub_left, stageProj_inner_symm, stageProj_stageEmbed, sub_self]

theorem ambientType
    (h₀ : 0 < Module.finrank ℂ (StageK V 0))
    (horth : ∀ m, ∃ U W : StageK V m →ₗᵢ[ℂ] StageK V (m + 1),
      ∀ x y, ⟪U x, W y⟫_ℂ = 0) :
    TopologicalSpace.SeparableSpace (TowerH V) ∧ ¬ FiniteDimensional ℂ (TowerH V) := by
  refine ⟨A2TowerSeparability.separableSpace_lp_two_of_finiteDimensional V, ?_⟩
  apply a3_tower_not_finiteDimensional (stageEmbed V) h₀
  intro m
  obtain ⟨U, W, hUW⟩ := horth m
  exact a3_two_primary_finrank U W hUW


variable {k r : ℕ}

/-- Concrete countable-sum carrier endpoint. The monotone/dense stage family
and its orthogonal truncations are discharged here; actual graph stages must
still supply the two witness motion inequalities and the two orbit tests. -/
theorem wot_closed_separation_of_stageProj
    (A : Subalgebra ℂ (TowerH V →L[ℂ] TowerH V))
    (D : ℕ → Submodule ℂ (A3TupleSpace (TowerH V) r))
    [∀ n, CompleteSpace (D n)] [∀ n, CompleteSpace (D n)ᗮ]
    {d e : A3TupleSpace (TowerH V) r}
    (hd : d ∈ D 0) (he : e ∈ (D 0)ᗮ) (horth : Orthonormal ℂ (fun i => d i))
    (hne : e ≠ 0) (hr : 0 < r)
    (hstepD : ∀ n w, w ∈ D n →
      ‖w - (D (n + 1)).orthogonalProjection w‖ ≤ a3ProjectionBudget r n * ‖w‖)
    (hstepE : ∀ n w, w ∈ (D n)ᗮ →
      ‖w - (D (n + 1))ᗮ.orthogonalProjection w‖ ≤ a3ProjectionBudget r n * ‖w‖)
    (hPres : ∀ B ∈ A, ∀ᶠ n in atTop,
      a3TupleAction B (a3ProjectedSequence D d n) ∈ D n)
    (hdet : ∀ (m n : ℕ), m = k → ∀ (X : Fin m → TowerH V) (Y : Fin n → TowerH V),
      Orthonormal ℂ X → Orthonormal ℂ Y → ∀ w : Fin m × Fin n → ℂ,
      (∑ p, ‖w p‖ ^ 2) = 1 → ∃ μ : ℝ, 0 < μ ∧
        ∀ᶠ j in atTop, ∃ B ∈ A, ‖B‖ ≤ 1 ∧
          μ ≤ (a3WeightedPair w B (fun i => stageProj V j (X i))
            (fun i => stageProj V j (Y i))).re) :
    ∃ W : Subalgebra ℂ (TowerH V →L[ℂ] TowerH V),
      wotClosure (W : Set (TowerH V →L[ℂ] TowerH V)) = W ∧
      TransitiveAt (W : Set (TowerH V →L[ℂ] TowerH V)) k ∧
      ¬ TransitiveAt (W : Set (TowerH V →L[ℂ] TowerH V)) r := by
  refine a3_wot_closed_separation_standard_interface A (ambientStage V) (ambientStage_mono V)
    (ambientStage_dense V) D hd he horth hne hr hstepD hstepE hPres ?_
  simpa only [ambientStage_orthogonalProjection V] using hdet

end Shifts.A2A3CarrierAdapter

#print axioms Shifts.A2A3CarrierAdapter.ambientStage_mono
#print axioms Shifts.A2A3CarrierAdapter.ambientStage_dense
#print axioms Shifts.A2A3CarrierAdapter.ambientStage_orthogonalProjection
#print axioms Shifts.A2A3CarrierAdapter.ambientType

#print axioms Shifts.A2A3CarrierAdapter.wot_closed_separation_of_stageProj
