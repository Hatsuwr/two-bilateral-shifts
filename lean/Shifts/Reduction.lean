import Shifts.Orbit

/-! Reduction of amplification invariance to the scalar commutant.
The orthogonal projection onto a joint reducing subspace of a finite
amplification is an operator matrix. Its entries commute with the given
unitaries, so if their commutant is scalar then the projection commutes
with every diagonal operator. -/

noncomputable section
namespace Shifts
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {n : ℕ} {ι : Type*}

/-- Orthogonal projection commutes with a unitary that reduces the subspace. -/
theorem projection_commutes_unitary (U : E ≃ₗᵢ[ℂ] E)
    (M : Submodule ℂ E) [CompleteSpace M]
    (hf : ∀ x ∈ M, U x ∈ M) (hb : ∀ x ∈ M, U.symm x ∈ M) (x : E) :
    (M.orthogonalProjection (U x) : E) = U (M.orthogonalProjection x) := by
  apply Submodule.eq_orthogonalProjection_of_mem_of_inner_eq_zero
    (hf _ (M.orthogonalProjection x).property)
  intro v hv
  rw [← map_sub, ← U.symm.inner_map_map, U.symm_apply_apply]
  exact Submodule.orthogonalProjection_inner_eq_zero x _ (hb v hv)

/-- A finite operator matrix commuting with the amplified family commutes with
every diagonal operator whenever the commutant of the family is scalar. -/
theorem amplified_commutes (U : ι → E ≃ₗᵢ[ℂ] E)
    (hscalar : ∀ B : E →L[ℂ] E, (∀ j x, B (U j x) = U j (B x)) →
      ∃ c : ℂ, ∀ x, B x = c • x)
    (P : (Fin n → E) →L[ℂ] (Fin n → E))
    (hp : ∀ j v, P (fun i => U j (v i)) = fun i => U j (P v i))
    (C : E →L[ℂ] E) (x : Fin n → E) :
    P (fun i => C (x i)) = fun i => C (P x i) := by
  let e (k : Fin n) := ContinuousLinearMap.single ℂ (fun _ : Fin n => E) k
  have hsum (v : Fin n → E) : ∑ k, e k (v k) = v := by
    funext i
    change (∑ k, (Pi.single k (v k) : Fin n → E)) i = v i
    simp [Finset.sum_apply, Pi.single_apply]
  have hs (k : Fin n) (j : ι) (w : E) :
      e k (U j w) = fun i => U j (e k w i) := by
    funext i
    change (Pi.single k (U j w) : Fin n → E) i = U j ((Pi.single k w : Fin n → E) i)
    by_cases h : i = k <;> simp [Pi.single_apply, h]
  have hentry (i k : Fin n) (w : E) : P (e k (C w)) i = C (P (e k w) i) := by
    let B : E →L[ℂ] E :=
      (ContinuousLinearMap.proj (φ := fun _ : Fin n => E) i).comp (P.comp (e k))
    have hcom (j : ι) (z : E) : B (U j z) = U j (B z) := by
      change P (e k (U j z)) i = U j (P (e k z) i)
      rw [hs, hp]
    obtain ⟨c, h⟩ := hscalar B hcom
    change B (C w) = C (B w)
    rw [h, h, map_smul]
  have hexpand (v : Fin n → E) (i : Fin n) : P v i = ∑ k, P (e k (v k)) i := by
    conv => lhs; rw [← hsum v, map_sum, Finset.sum_apply]
  funext i
  rw [hexpand, hexpand x, map_sum]
  exact Finset.sum_congr rfl fun k _ => hentry i k (x k)

/-- A closed reducing subspace in a finite amplification of a family of unitaries
with scalar commutant is invariant under all diagonal operators. -/
theorem preserves_of_scalar_commutant [CompleteSpace E] (U : ι → E ≃ₗᵢ[ℂ] E)
    (hscalar : ∀ B : E →L[ℂ] E, (∀ j x, B (U j x) = U j (B x)) →
      ∃ c : ℂ, ∀ x, B x = c • x)
    (M : Submodule ℂ (Fin n → E)) (hc : IsClosed (M : Set (Fin n → E)))
    (hf : ∀ j, Preserves M (U j).toContinuousLinearEquiv.toContinuousLinearMap)
    (hb : ∀ j, Preserves M (U j).symm.toContinuousLinearEquiv.toContinuousLinearMap) :
    ∀ C : E →L[ℂ] E, Preserves M C := by
  let F := PiLp.continuousLinearEquiv (p := 2) (𝕜 := ℂ) (β := fun _ : Fin n => E)
  let D := M.comap F.toLinearEquiv.toLinearMap
  let V (j : ι) := LinearIsometryEquiv.piLpCongrRight 2 (fun _ : Fin n => U j)
  letI : CompleteSpace (PiLp 2 (fun _ : Fin n => E)) :=
    inferInstanceAs (CompleteSpace (Fin n → E))
  have hdc : IsClosed (D : Set (PiLp 2 (fun _ : Fin n => E))) := hc.preimage F.continuous
  letI : CompleteSpace D := hdc.completeSpace_coe
  let P := F.toContinuousLinearMap.comp
    (D.subtypeL.comp (D.orthogonalProjection.comp F.symm.toContinuousLinearMap))
  have hp (j : ι) (v : Fin n → E) :
      P (fun i => U j (v i)) = fun i => U j (P v i) := by
    exact congrArg F (projection_commutes_unitary (V j) D
      (fun z hz => hf j (F z) hz) (fun z hz => hb j (F z) hz) (F.symm v))
  intro C x hx
  have hfix : P x = x :=
    congrArg F ((Submodule.orthogonalProjection_eq_self_iff
      (K := D) (v := F.symm x)).2 hx)
  have he := amplified_commutes U hscalar P hp C x
  rw [hfix] at he
  rw [← he]
  exact (D.orthogonalProjection (F.symm (fun i => C (x i)))).property

end Shifts
