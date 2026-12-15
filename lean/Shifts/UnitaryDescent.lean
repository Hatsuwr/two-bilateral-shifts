import Shifts.Models
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Transport of the bilateral model, including the unamplified wandering space. -/

noncomputable section
namespace Shifts.Transport
open Set Filter
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def move (J : E ≃ₗᵢ[ℂ] F) (U : E ≃ₗᵢ[ℂ] E) : F ≃ₗᵢ[ℂ] F :=
  (J.symm.trans U).trans J

theorem intertwines (J : E ≃ₗᵢ[ℂ] F) (U : E ≃ₗᵢ[ℂ] E) (x : E) :
    J (U x) = move J U (J x) := by
  change J (U x) = J (U (J.symm (J x)))
  rw [J.symm_apply_apply]

variable {J : E ≃ₗᵢ[ℂ] F} {U : E ≃ₗᵢ[ℂ] E} {V : F ≃ₗᵢ[ℂ] F}

theorem reverse (h : ∀ x, J (U x) = V (J x)) (y : F) :
    J.symm (V y) = U (J.symm y) := by
  apply J.injective
  rw [J.apply_symm_apply, h, J.apply_symm_apply]

theorem inverse (h : ∀ x, J (U x) = V (J x)) (x : E) :
    J (U.symm x) = V.symm (J x) := by
  apply V.injective
  rw [← h, U.apply_symm_apply, V.apply_symm_apply]

theorem powers (h : ∀ x, J (U x) = V (J x)) (k : ℤ) (x : E) :
    J ((U ^ k) x) = (V ^ k) (J x) := by
  induction k using Int.induction_on with
  | hz => simp
  | hp k ih =>
    rw [add_comm, zpow_add, zpow_add, zpow_one, zpow_one]
    change J (U ((U ^ (k : ℤ)) x)) = V ((V ^ (k : ℤ)) (J x))
    rw [h, ih]
  | hn k ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_add, zpow_neg _ 1, zpow_neg V 1,
      zpow_one, zpow_one]
    change J (U.symm ((U ^ (-(k : ℤ))) x)) = V.symm ((V ^ (-(k : ℤ))) (J x))
    rw [inverse h, ih]

theorem infinite (h : ∀ x, J (U x) = V (J x)) (hu : InfiniteShift U) : InfiniteShift V := by
  obtain ⟨K, ⟨hc, ho, hd⟩, hi⟩ := hu
  let L := K.comap (J.symm.toLinearEquiv : F →ₗ[ℂ] E)
  have mem (x : E) (hx : x ∈ K) : J x ∈ L := by
    change J.symm (J x) ∈ K
    rwa [J.symm_apply_apply]
  refine ⟨L, ⟨hc.preimage J.symm.continuous, ?_, ?_⟩, ?_⟩
  · intro x hx y hy i j hij
    rw [← J.symm.inner_map_map, powers (reverse h), powers (reverse h)]
    exact ho _ hx _ hy i j hij
  · let A := ⨆ i : ℤ, K.map ((U ^ i).toLinearEquiv : E →ₗ[ℂ] E)
    let B := ⨆ i : ℤ, L.map ((V ^ i).toLinearEquiv : F →ₗ[ℂ] F)
    have hle : A ≤ B.comap (J.toLinearEquiv : E →ₗ[ℂ] F) := by
      apply iSup_le
      intro i
      rintro _ ⟨x, hx, rfl⟩
      change J ((U ^ i) x) ∈ B
      rw [powers h]
      exact Submodule.mem_iSup_of_mem i (Submodule.mem_map_of_mem (mem _ hx))
    have hm : MapsTo J (A : Set E) (B : Set F) := fun _ hx => hle hx
    intro y
    obtain ⟨x, rfl⟩ := J.surjective y
    exact hm.closure J.continuous (hd x)
  · intro hfin
    exact hi (Module.Finite.equiv (J.symm.toLinearEquiv.ofSubmodule' K))

theorem amplified (h : ∀ x, J (U x) = V (J x)) (r : ℕ)
    (hu : InfiniteShift (ampShift U r)) : InfiniteShift (ampShift V r) := by
  let A := LinearIsometryEquiv.piLpCongrRight 2 (fun _ : Fin r => J)
  apply infinite (J := A) _ hu
  intro v
  ext i
  exact h (v i)

theorem orbitBasis [CompleteSpace E] {e : E} (he : FourierGenerator U e) (hu : ‖e‖ = 1) :
    ∃ b : HilbertBasis ℤ ℂ E, ∀ k : ℤ, b k = (U ^ k) e := by
  let M := Submodule.span ℂ (range fun k : ℤ => (U ^ k) e)
  have hd : ⊤ ≤ M.topologicalClosure := by
    intro x _
    change x ∈ closure (M : Set E)
    apply isClosed_closure.mem_of_tendsto (he x)
    refine Eventually.of_forall fun t => subset_closure (M.sum_mem ?_)
    intro k _
    exact M.smul_mem _ (Submodule.subset_span (mem_range_self k))
  exact ⟨HilbertBasis.mk (he.orthonormal hu) hd,
    fun k => congrFun (HilbertBasis.coe_mk (he.orthonormal hu) hd) k⟩

theorem simple [CompleteSpace E] [CompleteSpace F] (hu : SimpleShift U) (hv : SimpleShift V) :
    ∃ J : E ≃ₗᵢ[ℂ] F, ∀ x, J (U x) = V (J x) := by
  obtain ⟨e, he, h⟩ := hu
  obtain ⟨f, hf, g⟩ := hv
  obtain ⟨a, ha⟩ := orbitBasis h he
  obtain ⟨b, hb⟩ := orbitBasis g hf
  let J := a.repr.trans b.repr.symm
  have hj (k : ℤ) : J ((U ^ k) e) = (V ^ k) f := by
    rw [← ha, ← hb]
    change b.repr.symm (a.repr (a k)) = b k
    rw [a.repr_self, ← b.repr_self, b.repr.symm_apply_apply]
  refine ⟨J, fun x => ?_⟩
  have h1 := (h x).map (U.trans J) (U.trans J).continuous
  have h2 := (h x).map (J.trans V) (J.trans V).continuous
  apply HasSum.unique h1
  convert h2 using 1
  funext k
  simp only [Function.comp_apply, map_smul, LinearIsometryEquiv.trans_apply]
  rw [hj, show U ((U ^ k) e) = (U ^ (1+k)) e by rw [zpow_add, zpow_one]; rfl, hj,
    zpow_add, zpow_one]
  rfl

end Shifts.Transport
