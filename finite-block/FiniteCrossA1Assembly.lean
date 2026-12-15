import FiniteCrossA1
import FiniteCrossA1Analytic
import FiniteCrossA1Coordinates
import Mathlib.Tactic.FunProp

/-! Candidate assembly of the compactness and pointwise arguments. The caller
still supplies the graph-specific transport and coefficient-span rank bound. -/
namespace NousphereA1

open scoped InnerProductSpace

theorem uniform_stage_cross_detection
    {X H E F W : Type*}
    [NormedAddCommGroup X] [ProperSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [SeminormedAddCommGroup W] [NormedSpace ℂ W]
    (T : X → (E →L[ℂ] F)) (hT : Continuous T)
    (corner : X → H) (hc : Continuous corner)
    (G : Submodule ℂ H) [G.HasOrthogonalProjection]
    (lift : W →ₗ[ℂ] H) (hlift : LinearMap.range lift = Gᗮ) (r : ℕ)
    (hgraph : ∀ x, corner x ∈ G → corner x ≠ 0 →
      (r : Cardinal) ≤ (T x : E →ₗ[ℂ] F).rank) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ x : X,
      (¬ (r : Cardinal) ≤ (T x : E →ₗ[ℂ] F).rank) →
      (1/4 : ℝ) ≤ ‖corner x‖ → ‖x‖ ≤ 2 →
      ∃ w : W, ‖w‖ ≤ 1 ∧ μ ≤ (⟪corner x, lift w⟫_ℂ).re := by
  classical
  let S : Set X := {x | (¬ (r : Cardinal) ≤ (T x : E →ₗ[ℂ] F).rank) ∧
    (1/4 : ℝ) ≤ ‖corner x‖ ∧ ‖x‖ ≤ 2}
  have hS : IsCompact S := isCompact_rank_hs_test T hT corner hc r 2 (1/4)
  let U := {w : W // ‖w‖ ≤ 1}
  let pair : U → X → ℝ := fun w x => (⟪corner x, lift (w : W)⟫_ℂ).re
  have hcont (w : U) : Continuous (pair w) := by
    dsimp [pair]
    exact Complex.continuous_re.comp (continuous_inner.comp (hc.prodMk continuous_const))
  have hpoint (x : X) (hx : x ∈ S) : ∃ w : U, 0 < pair w x := by
    have hn : corner x ≠ 0 := by
      intro h
      have hbad : (1/4 : ℝ) ≤ ‖corner x‖ := hx.2.1
      rw [h, norm_zero] at hbad
      linarith
    have hm : corner x ∉ G := fun hg => hx.1 (hgraph x hg hn)
    let L : W →ₗ[ℂ] ℂ := (innerₛₗ ℂ (corner x)).comp lift
    have hLn : ∃ w, L w ≠ 0 := exists_pair_nonzero_of_not_mem G lift hlift hm
    obtain ⟨w, hw, hpos⟩ := real_positive_unit_witness L hLn
    exact ⟨⟨w,hw⟩, hpos⟩
  obtain ⟨μ, hμ, hμs⟩ := uniform_positive_of_compact hS pair hcont hpoint
  refine ⟨μ, hμ, ?_⟩
  intro x hr hlo hhi
  obtain ⟨w,hw⟩ := hμs x ⟨hr,hlo,hhi⟩
  exact ⟨w.1, w.2, hw⟩

end NousphereA1
