import Shifts.B5MeasurableScanCompression

noncomputable section
namespace Shifts
open Set Filter MeasureTheory
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem b5_scan_mem (S : Submodule ℂ E) (v : ℕ → E) (hv : ∀ j, v j ∈ S) (n : ℕ) :
    b5_orthogonalScan v n ∈ S := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [b5_scan_eq]
    apply S.smul_mem
    exact S.sub_mem (hv n) (S.sum_mem fun j _ => S.smul_mem _ (ih j j.isLt))

theorem b5_scan_total [CompleteSpace E] (S : Submodule ℂ E) (v : ℕ → E)
    (ht : ∀ x ∈ S, (∀ j, ⟪v j,x⟫_ℂ = 0) → x = 0) (x : E) (hx : x ∈ S)
    (h : ∀ j, ⟪b5_orthogonalScan v j,x⟫_ℂ = 0) : x = 0 := by
  apply ht x hx
  intro j
  rw [b5_scan_expansion v j,inner_add_left,inner_smul_left,h j,mul_zero,sum_inner]
  rw [Finset.sum_eq_zero (fun i _ => by rw [inner_smul_left,h i,mul_zero]),add_zero]

theorem b5_scan_nonzero_tail [CompleteSpace E] (S : Submodule ℂ E)
    (hs : ¬ FiniteDimensional ℂ S) (v : ℕ → E) (hv : ∀ j, v j ∈ S)
    (ht : ∀ x ∈ S, (∀ j, ⟪v j,x⟫_ℂ = 0) → x = 0) (k : ℕ) :
    ∃ j ≥ k, b5_orthogonalScan v j ≠ 0 := by
  by_contra! h
  let u : Fin k → E := fun j => b5_orthogonalScan v j
  let A := Submodule.span ℂ (range u)
  have hle : A ≤ S := Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact b5_scan_mem S v hv j)
  have hfin : FiniteDimensional ℂ A := FiniteDimensional.span_of_finite ℂ (Set.finite_range u)
  have hlt : A < S := lt_of_le_of_ne hle (fun he => hs (he ▸ hfin))
  obtain ⟨w,hw,hn⟩ := Wold.exists_unit_defect S A.closed_of_finiteDimensional hlt
  have hw0 := b5_scan_total S v ht w hw.1 (fun j => by
    by_cases hj : j < k
    · exact hw.2 _ (Submodule.subset_span (mem_range_self (⟨j,hj⟩ : Fin k)))
    · rw [h j (by omega),inner_zero_left])
  simp [hw0] at hn

theorem b5_scan_orthogonal_ne (v : ℕ → E) {i j : ℕ} (h : i ≠ j) :
    ⟪b5_orthogonalScan v i,b5_orthogonalScan v j⟫_ℂ = 0 := by
  by_cases hi : i < j
  · exact b5_scan_orthogonal v j i hi
  · exact inner_eq_zero_symm.mpr (b5_scan_orthogonal v i j (by omega))

/-- A complete measurable basis for the projected fibres, using a sparse
streaming scan followed by measurable enumeration of its nonzero rows. -/
theorem b5_pointwise_basis_of_field {r : ℕ} {a₀ : Fin r} {M : B6CircleSplit r a₀}
    (F : B5FieldSplit M) : Nonempty (B5PointwiseMeasurableBasis F) := by
  borelize (↥B6CountableFibre)
  let v (j : ℕ) (y : UnitAddCircle) := F.P a₀ y (b5_fibreBasis j)
  let u (j : ℕ) (y : UnitAddCircle) := b5_orthogonalScan (fun i => v i y) j
  let w (j : ℕ) (y : UnitAddCircle) := u (b5_scanPick u j y) y
  have hv (j : ℕ) : AEStronglyMeasurable (v j) circleHaar := F.p_meas a₀ (b5_fibreBasis j)
  have hu (j : ℕ) : AEStronglyMeasurable (u j) circleHaar := b5_scan_aestronglyMeasurable v hv j
  have hpoint : ∀ᵐ y ∂circleHaar,
      Orthonormal ℂ (fun j => w j y) ∧ (∀ j, F.P a₀ y (w j y) = w j y) ∧
      ∀ x : B6CountableFibre, F.P a₀ y x = x → (∀ j, ⟪w j y,x⟫_ℂ = 0) → x = 0 := by
    filter_upwards [F.p_projection,F.rank_infinite] with y hy hInf
    let P := F.P a₀ y
    let S := LinearMap.range P.toLinearMap
    have hIdem : P.comp P = P := (hy a₀).2.2
    have hpMem (j : ℕ) : v j y ∈ S := ⟨b5_fibreBasis j,rfl⟩
    have hpTot (x : B6CountableFibre) (hx : x ∈ S)
        (h : ∀ j, ⟪v j y,x⟫_ℂ = 0) : x = 0 := b5_projected_basis_total P hIdem hx h
    have htail : ∀ k, ∃ j ≥ k, u j y ≠ 0 :=
      b5_scan_nonzero_tail S hInf (fun i => v i y) hpMem hpTot
    have hwmem (j : ℕ) : w j y ∈ S :=
      b5_scan_mem S (fun i => v i y) hpMem (b5_scanPick u j y)
    refine ⟨?_,?_,?_⟩
    · constructor
      · intro i
        rcases b5_scan_zero_or_unit (fun j => v j y) (b5_scanPick u i y) with h0 | h1
        · exact False.elim (b5_scanPick_nonzero u y htail i h0)
        · exact h1
      · intro i j hij
        exact b5_scan_orthogonal_ne (fun k => v k y) (fun h =>
          hij ((b5_scanPick_strictMono u y).injective h))
    · intro j
      obtain ⟨z,hz⟩ := hwmem j
      change P z = w j y at hz
      change P (w j y) = w j y
      rw [← hz]
      exact congrArg (fun Q : B5FibreOp => Q z) hIdem
    · intro x hx horth
      apply b5_scan_total S (fun j => v j y) hpTot x ⟨x,hx⟩
      intro k
      by_cases hk : u k y = 0
      · change ⟪u k y,x⟫_ℂ = 0
        rw [hk,inner_zero_left]
      · obtain ⟨m,hm⟩ := b5_scanPick_complete u y htail k hk
        change ⟪u k y,x⟫_ℂ = 0
        rw [← hm]
        exact horth m
  exact ⟨⟨w, b5_scanPick_aestronglyMeasurable u hu, hpoint.mono (fun _ h => h.1),
    hpoint.mono (fun _ h => h.2.1),hpoint.mono (fun _ h => h.2.2)⟩⟩

theorem phaseB5Descent_unconditional (n : ℕ) : PhaseB5Descent n := by
  apply phaseB5_descent_of_measurableChoice
  apply b5_measurableChoice_of_pointwiseBasis
  intro r hr M F
  exact b5_pointwise_basis_of_field F

end Shifts
