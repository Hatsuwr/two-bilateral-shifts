import Shifts.Models

noncomputable section
namespace Shifts.B5.Replay
open Set Filter
open scoped InnerProductSpace

/-- If `r > 0` linear maps `P : Fin r → (K →ₗ[ℂ] K)` sum to `1` on an infinite-dimensional
complex vector space `K`, and each `P a` is intertwined with `P 0` by a linear equivalence
`U a : K ≃ₗ[ℂ] K`, then `LinearMap.range (P 0)` is infinite-dimensional. -/
theorem not_finiteDimensional_range_zero {K : Type*} [AddCommGroup K] [Module ℂ K]
    (hinf : ¬ FiniteDimensional ℂ K) {r : ℕ} (hr : 0 < r)
    (P : Fin r → (K →ₗ[ℂ] K))
    (hsum : ∀ x : K, ∑ a : Fin r, P a x = x)
    (U : Fin r → (K ≃ₗ[ℂ] K))
    (hinter : ∀ a : Fin r, ∀ x : K, P a (U a x) = U a (P ⟨0, hr⟩ x)) :
    ¬ FiniteDimensional ℂ (LinearMap.range (P ⟨0, hr⟩)) := by
  intro hfin0
  have hrange_eq : ∀ a : Fin r,
      LinearMap.range (P a) = (LinearMap.range (P ⟨0, hr⟩)).map (U a).toLinearMap := by
    intro a
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨P ⟨0, hr⟩ ((U a).symm x), ⟨(U a).symm x, rfl⟩, ?_⟩
      change U a (P ⟨0, hr⟩ ((U a).symm x)) = P a x
      rw [← hinter a ((U a).symm x), LinearEquiv.apply_symm_apply]
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨U a x, hinter a x⟩
  have hfin_a : ∀ a : Fin r, FiniteDimensional ℂ (LinearMap.range (P a)) := by
    intro a
    rw [hrange_eq a]
    exact Module.Finite.map (LinearMap.range (P ⟨0, hr⟩)) (U a).toLinearMap
  have htop : (⨆ a : Fin r, LinearMap.range (P a)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [← hsum x]
    exact Submodule.sum_mem _ fun a _ =>
      Submodule.mem_iSup_of_mem a ⟨x, rfl⟩
  have hfin_sup : FiniteDimensional ℂ ↥(⨆ a : Fin r, LinearMap.range (P a)) := by
    classical
    haveI : ∀ a : Fin r, FiniteDimensional ℂ (LinearMap.range (P a)) := hfin_a
    infer_instance
  rw [htop] at hfin_sup
  exact hinf (Module.Finite.equiv (Submodule.topEquiv (R := ℂ) (M := K)))

/-- If a unitary `T : H ≃ₗᵢ[ℂ] H` admits a countable family `u : ℕ → H` of unit vectors
whose bilateral translates `(T ^ i) (u m)` are pairwise orthogonal and total in `H`,
then `InfiniteShift T` holds. -/
theorem infiniteShift_of_orthonormal_bilateral {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H ≃ₗᵢ[ℂ] H) (u : ℕ → H)
    (hnorm : ∀ m : ℕ, ‖u m‖ = 1)
    (horth : ∀ m n : ℕ, ∀ i j : ℤ, (m ≠ n ∨ i ≠ j) →
      ⟪(T ^ i) (u m), (T ^ j) (u n)⟫_ℂ = 0)
    (htot : ∀ w : H, (∀ m : ℕ, ∀ i : ℤ, ⟪(T ^ i) (u m), w⟫_ℂ = 0) → w = 0) :
    InfiniteShift T := by
  let K₀ : Submodule ℂ H := Submodule.span ℂ (Set.range u)
  let K : Submodule ℂ H := K₀.topologicalClosure
  have hu (m : ℕ) : u m ∈ K := K₀.le_topologicalClosure (Submodule.subset_span (mem_range_self m))
  have hK_closed : IsClosed (K : Set H) := K₀.isClosed_topologicalClosure
  have hK_orth_span : ∀ x ∈ K₀, ∀ y ∈ K₀, ∀ i j : ℤ, i ≠ j →
      ⟪(T ^ i) x, (T ^ j) y⟫_ℂ = 0 := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨m, rfl⟩ y hy i j hij
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨n, rfl⟩
        exact horth m n i j (Or.inr hij)
      · simp
      · intro a b _ _ ha hb
        rw [map_add, inner_add_right, ha, hb, add_zero]
      · intro c a _ ha
        rw [map_smul, inner_smul_right, ha, mul_zero]
    · intro y _ i j _
      simp
    · intro a b _ _ ha hb y hy i j hij
      rw [map_add, inner_add_left, ha y hy i j hij, hb y hy i j hij, add_zero]
    · intro c a _ ha y hy i j hij
      rw [map_smul, inner_smul_left, ha y hy i j hij, mul_zero]
  have hK_orth : ∀ x ∈ K, ∀ y ∈ K, ∀ i j : ℤ, i ≠ j →
      ⟪(T ^ i) x, (T ^ j) y⟫_ℂ = 0 := by
    intro x hx y hy i j hij
    -- First fix `x₀ ∈ K₀` and extend `y` by continuity to `K = closure K₀`
    have hright : ∀ x₀ ∈ K₀, ⟪(T ^ i) x₀, (T ^ j) y⟫_ℂ = 0 := by
      intro x₀ hx₀
      have hcont : Continuous (fun z : H => ⟪(T ^ i) x₀, (T ^ j) z⟫_ℂ) :=
        continuous_const.inner (T ^ j).continuous
      have hmem : y ∈ {z : H | ⟪(T ^ i) x₀, (T ^ j) z⟫_ℂ = 0} := by
        have hclosed : IsClosed {z : H | ⟪(T ^ i) x₀, (T ^ j) z⟫_ℂ = 0} :=
          isClosed_eq hcont continuous_const
        exact hclosed.closure_subset_iff.mpr (fun z hz => hK_orth_span x₀ hx₀ z hz i j hij) hy
      exact hmem
    have hcont : Continuous (fun z : H => ⟪(T ^ i) z, (T ^ j) y⟫_ℂ) :=
      (T ^ i).continuous.inner continuous_const
    have hclosed : IsClosed {z : H | ⟪(T ^ i) z, (T ^ j) y⟫_ℂ = 0} :=
      isClosed_eq hcont continuous_const
    exact hclosed.closure_subset_iff.mpr (fun z hz => hright z hz) hx
  have hK_dense : Dense (↑(⨆ i : ℤ, K.map ((T ^ i).toLinearEquiv : H →ₗ[ℂ] H)) : Set H) := by
    let M : Submodule ℂ H := ⨆ i : ℤ, K.map ((T ^ i).toLinearEquiv : H →ₗ[ℂ] H)
    change Dense (M : Set H)
    rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe]
    have hbot : M.topologicalClosureᗮ = ⊥ := by
      rw [eq_bot_iff]
      intro w hw
      rw [Submodule.mem_bot]
      apply htot w
      intro m i
      have hum : (T ^ i) (u m) ∈ M.topologicalClosure := by
        apply Submodule.le_topologicalClosure
        refine Submodule.mem_iSup_of_mem i ?_
        refine ⟨u m, hu m, rfl⟩
      exact hw _ hum
    have htop : M.topologicalClosure = ⊤ := by
      rw [← Submodule.orthogonal_orthogonal M.topologicalClosure, hbot,
        Submodule.bot_orthogonal_eq_top]
    simp [htop]
  have hK_inf : ¬ FiniteDimensional ℂ K := by
    intro hfin
    let uK : ℕ → K := fun m => ⟨u m, hu m⟩
    have huK_on : Orthonormal ℂ uK := by
      refine ⟨fun m => hnorm m, fun {m n} hmn => ?_⟩
      have h0 := horth m n 0 0 (Or.inl hmn)
      simpa [uK] using h0
    exact Module.Finite.not_linearIndependent_of_infinite _ huK_on.linearIndependent
  exact ⟨K, ⟨hK_closed, hK_orth, hK_dense⟩, hK_inf⟩

end Shifts.B5.Replay
