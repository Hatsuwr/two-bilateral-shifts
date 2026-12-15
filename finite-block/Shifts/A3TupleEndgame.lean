import Shifts.Orbit
import Shifts.Obstruction
import Shifts.Weak
import Mathlib.Data.Matrix.ConjTranspose

/-! Draft only: not yet compiled. These finish the abstract endgame, not the tower. -/
noncomputable section
namespace Shifts
open scoped InnerProductSpace Topology
open Set Filter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {k r : ℕ}

/-- A nondense orbit has a nonzero orthogonal tuple in the finite Hilbert product. -/
theorem a3_exists_tuple_annihilator
    (A : Subalgebra ℂ (E →L[ℂ] E)) (x : Fin k → E)
    (hnd : ¬ Dense (orbit A x)) :
    ∃ y : Fin k → E, y ≠ 0 ∧ ∀ B ∈ A, (∑ i, ⟪B (x i), y i⟫_ℂ) = 0 := by
  classical
  let F := PiLp.continuousLinearEquiv (p := 2) (𝕜 := ℂ) (β := fun _ : Fin k => E)
  let M := (orbitSpace A x).topologicalClosure
  let K := M.comap F.toLinearEquiv.toLinearMap
  letI : CompleteSpace (PiLp 2 (fun _ : Fin k => E)) :=
    inferInstanceAs (CompleteSpace (Fin k → E))
  have hK : IsClosed (K : Set (PiLp 2 (fun _ : Fin k => E))) :=
    (orbitSpace A x).isClosed_topologicalClosure.preimage F.continuous
  letI : CompleteSpace K := hK.completeSpace_coe
  obtain ⟨z, hz⟩ : ∃ z, z ∉ closure (orbit A x) := by
    by_contra hn
    apply hnd
    apply dense_iff_closure_eq.mpr
    exact Set.eq_univ_of_forall fun z => not_not.mp fun h => hn ⟨z, h⟩
  let u := F.symm z
  let v := u - (K.orthogonalProjection u : PiLp 2 (fun _ : Fin k => E))
  have huv : v ≠ 0 := by
    intro hv
    have hu' : u = (K.orthogonalProjection u : PiLp 2 (fun _ : Fin k => E)) :=
      sub_eq_zero.mp hv
    have huK : u ∈ K := hu'.symm ▸ (K.orthogonalProjection u).property
    change F (F.symm z) ∈ M at huK
    rw [F.apply_symm_apply] at huK
    exact hz huK
  refine ⟨F v, ?_, ?_⟩
  · intro h
    apply huv
    apply F.injective
    simpa only [map_zero] using h
  · intro B hB
    let b : Fin k → E := fun i => B (x i)
    have hbM : b ∈ M := by
      change b ∈ closure (orbit (A : Set (E →L[ℂ] E)) x)
      exact subset_closure ⟨B, hB, rfl⟩
    have hbK : F.symm b ∈ K := by
      change F (F.symm b) ∈ M
      rw [F.apply_symm_apply]
      exact hbM
    have hvb : ⟪v, F.symm b⟫_ℂ = 0 :=
      Submodule.orthogonalProjection_inner_eq_zero u _ hbK
    have hbv : ⟪F.symm b, v⟫_ℂ = 0 := inner_eq_zero_symm.mp hvb
    rw [PiLp.inner_apply] at hbv
    exact hbv

/-- Failure only needs a nonzero limit tuple, not its normalization. -/
theorem a3_raw_target_excluded (A : Set (E →L[ℂ] E))
    {u v : Fin r → E} (hv : v ≠ 0)
    (hann : ∀ B ∈ A, (∑ i, ⟪B (u i), v i⟫_ℂ) = 0) :
    v ∉ closure (orbit A u) := by
  let g : (Fin r → E) → ℂ := fun z => ∑ i, ⟪z i, v i⟫_ℂ
  have hg : Continuous g :=
    continuous_finset_sum _ fun i _ => (continuous_apply i).inner continuous_const
  have hsub : orbit A u ⊆ {z | g z = 0} := by
    rintro _ ⟨B, hB, rfl⟩
    exact hann B hB
  intro hmem
  have hz : g v = 0 := closure_minimal hsub (isClosed_eq hg continuous_const) hmem
  let F := PiLp.continuousLinearEquiv (p := 2) (𝕜 := ℂ) (β := fun _ : Fin r => E)
  have hinner : ⟪F.symm v, F.symm v⟫_ℂ = 0 := by
    rw [PiLp.inner_apply]
    exact hz
  apply hv
  apply F.symm.injective
  simpa only [map_zero] using (inner_self_eq_zero.mp hinner)

/-- Eventual finite-stage orthogonality persists for any fixed bounded operator.
This does not build the bounded extension or the tuple limits. -/
theorem a3_limit_pairing_zero {ι : Type*} {f : Filter ι} [f.NeBot]
    (B : E →L[ℂ] E) {d e : ι → (Fin r → E)} {u v : Fin r → E}
    (hd : Filter.Tendsto d f (𝓝 u)) (he : Filter.Tendsto e f (𝓝 v))
    (h0 : ∀ᶠ j in f, (∑ i, ⟪B (d j i), e j i⟫_ℂ) = 0) :
    (∑ i, ⟪B (u i), v i⟫_ℂ) = 0 := by
  let g : (Fin r → E) × (Fin r → E) → ℂ :=
    fun z => ∑ i, ⟪B (z.1 i), z.2 i⟫_ℂ
  have hg : Continuous g := by
    apply continuous_finset_sum
    intro i hi
    exact (B.continuous.comp ((continuous_apply i).comp continuous_fst)).inner
      ((continuous_apply i).comp continuous_snd)
  have ht : Filter.Tendsto (fun j => g (d j, e j)) f (𝓝 (g (u, v))) :=
    hg.continuousAt.tendsto.comp (hd.prodMk_nhds he)
  have hz : Filter.Tendsto (fun j => g (d j, e j)) f (𝓝 0) :=
    tendsto_const_nhds.congr' (h0.mono fun j hj => hj.symm)
  exact tendsto_nhds_unique ht hz

/-- Low-rank detection plus a limit witness, on the same WOT-closed algebra. -/
theorem a3_wot_separation_from_tuple_tests
    (A : Subalgebra ℂ (E →L[ℂ] E))
    (hdetect : ∀ x : Fin k → E, LinearIndependent ℂ x →
      ∀ y : Fin k → E, y ≠ 0 → ∃ B ∈ A, (∑ i, ⟪B (x i), y i⟫_ℂ) ≠ 0)
    {u v : Fin r → E} (hu : LinearIndependent ℂ u) (hv : v ≠ 0)
    (hann : ∀ B ∈ A, (∑ i, ⟪B (u i), v i⟫_ℂ) = 0) :
    TransitiveAt (wotClosure (A : Set (E →L[ℂ] E))) k ∧
      ¬ TransitiveAt (wotClosure (A : Set (E →L[ℂ] E))) r := by
  have hd : TransitiveAt (A : Set (E →L[ℂ] E)) k := by
    intro x hx
    by_contra hf
    obtain ⟨y, hy, hzero⟩ := a3_exists_tuple_annihilator A x hf
    obtain ⟨B, hB, hn⟩ := hdetect x hx y hy
    exact hn (hzero B hB)
  constructor
  · intro x hx z
    exact closure_mono (Set.image_mono subset_wotClosure) (hd x hx z)
  · intro h
    exact (a3_raw_target_excluded (wotClosure (A : Set (E →L[ℂ] E)))
      (u := u) hv (fun B hB => weak_sum_zero hann (wotClosure_weak hB))) (h u hu v)

/-- Rank test from arbitrary coefficient matrices, rather than singular vectors.
The coefficient inside the last sum is the (l,j) entry of β α*. -/
theorem a3_rectangular_coefficient_pairing
    {m n : ℕ} (B : E →L[ℂ] E) (X : Fin m → E) (Y : Fin n → E)
    (α : Fin m → Fin k → ℂ) (β : Fin n → Fin k → ℂ) :
    (∑ i, ⟪B (∑ j, α j i • X j), (∑ l, β l i • Y l)⟫_ℂ) =
      ∑ j, ∑ l, (∑ i, β l i * (starRingEnd ℂ) (α j i)) * ⟪B (X j), Y l⟫_ℂ := by
  let D (i : Fin k) (j : Fin m) (l : Fin n) :=
    ((starRingEnd ℂ) (α j i) * β l i) * ⟪B (X j), Y l⟫_ℂ
  calc
    _ = ∑ i, ∑ j, ∑ l, D i j l := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [map_sum, sum_inner]
      simp only [map_smul, inner_smul_left, inner_sum, inner_smul_right, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro l hl
      dsimp [D]
      rw [mul_left_comm (β l i), mul_assoc]
    _ = ∑ j, ∑ i, ∑ l, D i j l := Finset.sum_comm
    _ = ∑ j, ∑ l, ∑ i, D i j l := by
      apply Finset.sum_congr rfl
      intro j hj
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro l hl
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      dsimp [D]
      rw [mul_comm ((starRingEnd ℂ) (α j i)) (β l i)]

/-- Tern's #11143 right-inverse certificate. Once the first coordinates give
a basis change, nonzero y yields a nonzero coefficient matrix without rank
computations or normalizing a possibly zero matrix. -/
theorem a3_coeff_nonzero_of_left_inverse {m : ℕ}
    (α g : Matrix (Fin k) (Fin k) ℂ) (β : Matrix (Fin m) (Fin k) ℂ)
    (hleft : g * α = 1) (hb : β ≠ 0) :
    β * α.conjTranspose ≠ 0 := by
  have hg : α.conjTranspose * g.conjTranspose = 1 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_one]
      using congrArg Matrix.conjTranspose hleft
  intro h
  apply hb
  calc
    β = β * 1 := (Matrix.mul_one _).symm
    _ = (β * α.conjTranspose) * g.conjTranspose := by rw [Matrix.mul_assoc, hg]
    _ = 0 := by rw [h, Matrix.zero_mul]

end Shifts

