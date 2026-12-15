import Shifts.A2GraphChart
import Shifts.A2CrossGlue
import Mathlib.Algebra.Algebra.NonUnitalSubalgebra

noncomputable section
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 250000
namespace Shifts.A2DiagonalImages
open Shifts.A2InvariantFamily Shifts.A2AuxiliaryOrder Shifts.A2ActualDiagonal
open Shifts.A2InstalledDiagonal Shifts.A2CrossGlue
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {r : ℕ}

private theorem diagPair_add' {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (A A' : E →L[ℂ] E) (B B' : F →L[ℂ] F) :
    diagPair (A+A') (B+B') = diagPair A B + diagPair A' B' := by ext x; rfl

private theorem diagPair_smul' {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (a : ℂ) (A : E →L[ℂ] E) (B : F →L[ℂ] F) :
    diagPair (a • A) (a • B) = a • diagPair A B := by ext x; rfl

private theorem diagPair_zero' {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] :
    diagPair (0 : E →L[ℂ] E) (0 : F →L[ℂ] F) = 0 := by ext x; rfl

private theorem conjugation_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U Ui B : E →L[ℂ] E) (c : ℂ) : U * (c • B) * Ui = c • (U * B * Ui) := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply, map_smul]

/-- The actual minus diagonal as a nonunital algebra map from the old stage. -/
def minusSideHom (S : NonUnitalSubalgebra ℂ (H →L[ℂ] H))
    (D : Submodule ℂ (Tuples r H)) (U Ui : D →L[ℂ] D)
    (hi : Ui*U = 1) (hD : ∀ A ∈ S, ∀ x ∈ D, tupleAction r A x ∈ D) :
    S →ₙₐ[ℂ] (Side H D r →L[ℂ] Side H D r) where
  toFun A := minusSide D U Ui A (hD A A.2)
  map_zero' := by
    have hz : restrictOp D (tupleAction r (0 : H →L[ℂ] H)) (hD _ S.zero_mem) = 0 := by ext x; rfl
    change minusSide D U Ui 0 (hD _ S.zero_mem) = 0
    unfold minusSide minusAux
    rw [hz, mul_zero, zero_mul]
    change diagPair 0 ((tupleActionHom r) (0 : D →L[ℂ] D)) = 0
    rw [map_zero, diagPair_zero']
  map_add' A B := by
    have ha : restrictOp D (tupleAction r ((A:H →L[ℂ] H)+B)) (hD _ (S.add_mem A.2 B.2)) =
        restrictOp D (tupleAction r A) (hD _ A.2) + restrictOp D (tupleAction r B) (hD _ B.2) :=
      by ext x; rfl
    change minusSide D U Ui ((A:H →L[ℂ] H)+B) _ = _
    unfold minusSide minusAux
    rw [ha, mul_add, add_mul]
    change diagPair ((A : H →L[ℂ] H)+(B : H →L[ℂ] H)) ((tupleActionHom r) ((_ : D →L[ℂ] D)+_)) =
      diagPair (A : H →L[ℂ] H) ((tupleActionHom r) _) + diagPair (B : H →L[ℂ] H) ((tupleActionHom r) _)
    rw [map_add, diagPair_add']
  map_mul' A B := by
    change minusSide D U Ui ((A:H →L[ℂ] H)*B) _ = _
    unfold minusSide
    rw [diagPair_mul, minusAux_mul D U Ui hi A B (hD _ A.2) (hD _ B.2) (hD _ (S.mul_mem A.2 B.2))]
    rfl
  map_smul' c A := by
    have ha : restrictOp D (tupleAction r (c • (A:H →L[ℂ] H))) (hD _ (S.smul_mem c A.2)) =
        c • restrictOp D (tupleAction r A) (hD _ A.2) := by ext x; rfl
    change minusSide D U Ui (c • (A:H →L[ℂ] H)) _ = c • _
    unfold minusSide minusAux
    rw [ha, conjugation_smul]
    have ht (B : D →L[ℂ] D) : tupleAction r (c • B) = c • tupleAction r B := by ext x i; rfl
    rw [ht, diagPair_smul']

/-- The actual plus diagonal; the two anti-linear adjoints cancel on scalars. -/
def plusSideHom (S : NonUnitalSubalgebra ℂ (H →L[ℂ] H))
    (D : Submodule ℂ (Tuples r H)) [CompleteSpace D] (U Ui : D →L[ℂ] D)
    (hi : Ui*U = 1) (hD : ∀ A ∈ S, ∀ x ∈ D, tupleAction r A.adjoint x ∈ D) :
    S →ₙₐ[ℂ] (Side H D r →L[ℂ] Side H D r) where
  toFun A := plusSide D U Ui A (hD A A.2)
  map_zero' := by
    have hz : restrictOp D (tupleAction r (0 : H →L[ℂ] H).adjoint) (hD _ S.zero_mem) = 0 := by
      apply ContinuousLinearMap.ext
      intro x
      apply Subtype.ext
      apply (WithLp.equiv 2 (Fin r → H)).injective
      funext i
      change (ContinuousLinearMap.adjoint (0 : H →L[ℂ] H)) ((x : Tuples r H) i) = 0
      rw [map_zero]
      rfl
    change plusSide D U Ui 0 (hD _ S.zero_mem) = 0
    unfold plusSide plusAux
    rw [hz, mul_zero, zero_mul, map_zero]
    change diagPair 0 ((tupleActionHom r) (0 : D →L[ℂ] D)) = 0
    rw [map_zero, diagPair_zero']
  map_add' A B := by
    have ha : restrictOp D (tupleAction r ((A:H →L[ℂ] H)+B).adjoint) (hD _ (S.add_mem A.2 B.2)) =
        restrictOp D (tupleAction r (A:H →L[ℂ] H).adjoint) (hD _ A.2) +
          restrictOp D (tupleAction r (B:H →L[ℂ] H).adjoint) (hD _ B.2) := by
      apply ContinuousLinearMap.ext
      intro x
      apply Subtype.ext
      apply (WithLp.equiv 2 (Fin r → H)).injective
      funext i
      simp
    change plusSide D U Ui ((A:H →L[ℂ] H)+B) _ = _
    unfold plusSide plusAux
    rw [ha, mul_add, add_mul, map_add]
    change diagPair ((A : H →L[ℂ] H)+(B : H →L[ℂ] H)) ((tupleActionHom r) ((_ : D →L[ℂ] D)+_)) =
      diagPair (A : H →L[ℂ] H) ((tupleActionHom r) _) + diagPair (B : H →L[ℂ] H) ((tupleActionHom r) _)
    rw [map_add, diagPair_add']
  map_mul' A B := by
    change plusSide D U Ui ((A:H →L[ℂ] H)*B) _ = _
    unfold plusSide
    rw [diagPair_mul, plusAux_mul D U Ui hi A B (hD _ A.2) (hD _ B.2) (hD _ (S.mul_mem A.2 B.2))]
    rfl
  map_smul' c A := by
    have hs : (c • (A:H →L[ℂ] H)).adjoint = star c • (A:H →L[ℂ] H).adjoint :=
      by simpa using ContinuousLinearMap.adjoint.map_smulₛₗ c (A : H →L[ℂ] H)
    have ha : restrictOp D (tupleAction r (c • (A:H →L[ℂ] H)).adjoint) (hD _ (S.smul_mem c A.2)) =
        star c • restrictOp D (tupleAction r (A:H →L[ℂ] H).adjoint) (hD _ A.2) := by
      apply ContinuousLinearMap.ext
      intro x
      apply Subtype.ext
      apply (WithLp.equiv 2 (Fin r → H)).injective
      funext i
      simp [hs]
    change plusSide D U Ui (c • (A:H →L[ℂ] H)) _ = c • _
    unfold plusSide plusAux
    rw [ha, conjugation_smul]
    have hac (B : D →L[ℂ] D) : (star c • B).adjoint = c • B.adjoint := by
      simpa using ContinuousLinearMap.adjoint.map_smulₛₗ (star c) B
    rw [hac]
    have ht (B : D →L[ℂ] D) : tupleAction r (c • B) = c • tupleAction r B := by ext x i; rfl
    rw [ht, diagPair_smul']


variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Image words require nonempty products: a nonunital map does not
preserve the empty product. This is precisely why the old budget is positive. -/
theorem jointNilpotent_range
    (S : NonUnitalSubalgebra ℂ (H →L[ℂ] H)) (f : S →ₙₐ[ℂ] (F →L[ℂ] F))
    {N : ℕ} (hN : 0 < N) (hS : JointNilpotent (S : Set (H →L[ℂ] H)) N) :
    JointNilpotent (NonUnitalAlgHom.range (R := ℂ) f : Set (F →L[ℂ] F)) N := by
  have lift (w : List (F →L[ℂ] F)) (hw : ∀ B ∈ w, B ∈ NonUnitalAlgHom.range (R := ℂ) f) :
      ∃ v : List S, v.map f = w := by
    induction w with
    | nil => exact ⟨[], rfl⟩
    | cons B w ih =>
      obtain ⟨A,hA⟩ := hw B List.mem_cons_self
      obtain ⟨v,hv⟩ := ih (fun T hT => hw T (List.mem_cons_of_mem _ hT))
      exact ⟨A::v, by rw [List.map_cons, hv]; exact congrArg (fun b => b :: w) hA⟩
  have liftProd (v : List S) (hn : v ≠ []) :
      ∃ a : S, (v.map (fun b : S => b.val)).prod = (a : H →L[ℂ] H) ∧
        (v.map f).prod = f a := by
    induction v with
    | nil => exact (hn rfl).elim
    | cons a v ih =>
      by_cases he : v = []
      · subst v
        exact ⟨a,by simp,by simp⟩
      · obtain ⟨b,hb,hfb⟩ := ih he
        refine ⟨a*b, ?_, ?_⟩
        · rw [List.map_cons, List.prod_cons, hb]; rfl
        · rw [List.map_cons, List.prod_cons, hfb, map_mul]
  intro w hlen hw
  obtain ⟨v,hv⟩ := lift w hw
  have hl : v.length = N := by simpa [← hv] using hlen
  have hn : v ≠ [] := by
    intro h
    rw [h, List.length_nil] at hl
    omega
  obtain ⟨a,ha,hfa⟩ := liftProd v hn
  have hzero := hS (v.map (fun b : S => b.val)) (by simpa using hl) (by
    intro A hA
    change A ∈ S
    obtain ⟨(b : S), _, hb⟩ := List.mem_map.mp hA
    rw [← hb]
    exact b.property)
  have haz : a = 0 := Subtype.ext (ha.symm.trans hzero)
  rw [← hv,hfa,haz,map_zero]

variable {r : ℕ}

/-- Actual full one-step nonunital successor algebra, with the two
diagonal images and *all* admissible cross corners in the same chart. -/
def installedSuccessorAlgebra
    (S : NonUnitalSubalgebra ℂ (H →L[ℂ] H)) (D E : Submodule ℂ (Tuples r H))
    [CompleteSpace E] [CompleteSpace (Tuples r E)] [CompleteSpace (Side H E r)]
    [CompleteSpace (Tuples r (Side H E r))]
    (U Ui : D →L[ℂ] D) (V Vi : E →L[ℂ] E)
    (hUi : U*Ui = 1) (hIu : Ui*U = 1) (hVi : V*Vi = 1) (hIv : Vi*V = 1)
    (hD : ∀ A ∈ S, ∀ x ∈ D, tupleAction r A x ∈ D)
    (hE : ∀ A ∈ S, ∀ x ∈ E, tupleAction r A.adjoint x ∈ E) (δ : ℂ) :
    NonUnitalSubalgebra ℂ
      (ForkSpace H (Tuples r D) (Tuples r E) →L[ℂ] ForkSpace H (Tuples r D) (Tuples r E)) :=
  graphLowerAlgebra (NonUnitalAlgHom.range (R := ℂ) (minusSideHom S D U Ui hIu hD))
    (NonUnitalAlgHom.range (R := ℂ) (plusSideHom S E V Vi hIv hE))
    (LinearMap.range (graphSide D U.toLinearMap δ)) (LinearMap.range (graphSide E V.toLinearMap δ))
    (by
      rintro A ⟨a,rfl⟩
      exact minusSide_installedGraph D U Ui hUi hIu a (hD a a.2) δ)
    (by
      rintro A ⟨a,rfl⟩
      exact plusSide_preserves_graph_complement E V Vi hVi hIv a (hE a a.2) δ)

theorem installedSuccessor_jointNilpotent
    (S : NonUnitalSubalgebra ℂ (H →L[ℂ] H)) (D E : Submodule ℂ (Tuples r H))
    [CompleteSpace E] [CompleteSpace (Tuples r E)] [CompleteSpace (Side H E r)]
    [CompleteSpace (Tuples r (Side H E r))]
    (U Ui : D →L[ℂ] D) (V Vi : E →L[ℂ] E)
    (hUi : U*Ui = 1) (hIu : Ui*U = 1) (hVi : V*Vi = 1) (hIv : Vi*V = 1)
    (hD : ∀ A ∈ S, ∀ x ∈ D, tupleAction r A x ∈ D)
    (hE : ∀ A ∈ S, ∀ x ∈ E, tupleAction r A.adjoint x ∈ E) (δ : ℂ)
    {N : ℕ} (hN : 0 < N) (hS : JointNilpotent (S : Set (H →L[ℂ] H)) N) :
    JointNilpotent (installedSuccessorAlgebra S D E U Ui V Vi hUi hIu hVi hIv hD hE δ :
      Set (ForkSpace H (Tuples r D) (Tuples r E) →L[ℂ] ForkSpace H (Tuples r D) (Tuples r E))) (N+N) := by
  unfold installedSuccessorAlgebra graphLowerAlgebra
  exact lowerAlgebra_jointNilpotent _ _ _ _ _
    (jointNilpotent_range S (minusSideHom S D U Ui hIu hD) hN hS)
    (jointNilpotent_range S (plusSideHom S E V Vi hIv hE) hN hS)

end Shifts.A2DiagonalImages

#print axioms Shifts.A2DiagonalImages.minusSideHom
#print axioms Shifts.A2DiagonalImages.plusSideHom

#print axioms Shifts.A2DiagonalImages.jointNilpotent_range
#print axioms Shifts.A2DiagonalImages.installedSuccessorAlgebra
#print axioms Shifts.A2DiagonalImages.installedSuccessor_jointNilpotent
