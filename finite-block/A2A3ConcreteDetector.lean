import Shifts.A2ConcreteGraph
import FiniteCrossA1GraphStage
import A3CanonicalGraphLeaf
import Shifts.A3LimitWitness
import Mathlib.Tactic

noncomputable section
namespace Shifts.A2ConcreteDetector
open scoped Matrix InnerProductSpace
open NousphereA1

abbrev Coord (n : ℕ) := EuclideanSpace ℂ (Fin n)

def slotInsert {m d r : ℕ} (row : Fin r × Fin d → Fin m) (a : Fin r) :
    Coord d →ₗ[ℂ] Coord m :=
  Matrix.toEuclideanLin (fun i j => if i = row (a,j) then 1 else 0)

theorem slotInsert_read {m d r : ℕ} (row : Fin r × Fin d → Fin m)
    (hinj : Function.Injective row) (a b : Fin r) (i : Fin d) (x : Coord d) :
    slotInsert row b x (row (a,i)) = if a = b then x i else 0 := by
  classical
  change (∑ j, (if row (a,i) = row (b,j) then (1 : ℂ) else 0) * x j) = _
  simp only [hinj.eq_iff, Prod.mk.injEq]
  by_cases h : a = b
  · simp [h, Finset.sum_ite_eq', eq_comm]
  · simp [h]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {r m d : ℕ}

/-- Use the pullback of the standard auxiliary basis by U. This turns the
previously arbitrary auxiliary matrix into a scalar times identity. -/
def graphBasisTuple
    (P : Submodule ℂ (PiLp 2 (fun _ : Fin r => H))) (j : H →ₗ[ℂ] Coord m)
    (row : Fin r × Fin d → Fin m) (U : P ≃ₗ[ℂ] Coord d) (δ : ℂ) (u : Fin d) :
    PiLp 2 (fun _ : Fin r => Coord m) :=
  A2ConcreteGraph.installedGraph P j (slotInsert row) U.toLinearMap δ
    (U.symm (EuclideanSpace.single u 1))

theorem graphBasisTuple_read
    (P : Submodule ℂ (PiLp 2 (fun _ : Fin r => H))) (j : H →ₗ[ℂ] Coord m)
    (row : Fin r × Fin d → Fin m) (U : P ≃ₗ[ℂ] Coord d) (δ : ℂ)
    (hinj : Function.Injective row) (hprimary : ∀ x a i, j x (row (a,i)) = 0)
    (u : Fin d) (t a : Fin r) (i : Fin d) :
    graphBasisTuple P j row U δ u t (row (a,i)) =
      if a = t then (δ • (1 : Matrix (Fin d) (Fin d) ℂ)) i u else 0 := by
  classical
  rw [graphBasisTuple, A2ConcreteGraph.installedGraph_apply]
  change j _ (row (a,i)) + δ * slotInsert row t (U (U.symm _)) (row (a,i)) = _
  rw [hprimary, zero_add, U.apply_symm_apply, slotInsert_read row hinj]
  by_cases h : a = t
  · simp [h, Matrix.one_apply, EuclideanSpace.single_apply, eq_comm]
  · simp [h]

theorem graphBasisTuple_span
    (P : Submodule ℂ (PiLp 2 (fun _ : Fin r => H))) (j : H →ₗ[ℂ] Coord m)
    (row : Fin r × Fin d → Fin m) (U : P ≃ₗ[ℂ] Coord d) (δ : ℂ) :
    Submodule.span ℂ (Set.range (graphBasisTuple P j row U δ)) =
      LinearMap.range (A2ConcreteGraph.installedGraph P j (slotInsert row) U.toLinearMap δ) := by
  let b : Basis (Fin d) ℂ P := (EuclideanSpace.basisFun (Fin d) ℂ).toBasis.map U.symm
  let G := A2ConcreteGraph.installedGraph P j (slotInsert row) U.toLinearMap δ
  have h : graphBasisTuple P j row U δ = G ∘ b := by
    funext i
    simp [graphBasisTuple, b, G, EuclideanSpace.basisFun_apply]
  rw [h, Set.range_comp, ← Submodule.map_span, b.span_eq, ← LinearMap.range_eq_map]

private theorem scalar_one_inverse (δ : ℂ) (hδ : δ ≠ 0) (n : ℕ) :
    (δ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ)) * (δ • 1) = 1 := by
  rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, inv_mul_cancel₀ hδ, one_smul]

/-- Supplies the actual graph arrays and inverse matrices to the old
conditional uniform detector. Its output constraints are on the
installed graph basis pairs, with the orientation made explicit. -/
theorem uniform_detector_on_installed_bases {H' : Type*}
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    {n l e : ℕ} (p : Fin m → Fin n) (q : Fin l → Fin n)
    (P : Submodule ℂ (PiLp 2 (fun _ : Fin r => H)))
    (Q : Submodule ℂ (PiLp 2 (fun _ : Fin r => H')))
    (jP : H →ₗ[ℂ] Coord m) (jQ : H' →ₗ[ℂ] Coord l)
    (row : Fin r × Fin d → Fin m) (col : Fin r × Fin e → Fin l)
    (V : P ≃ₗ[ℂ] Coord d) (U : Q ≃ₗ[ℂ] Coord e)
    (δ : ℂ) (hδ : δ ≠ 0)
    (hr : Function.Injective row) (hc : Function.Injective col)
    (hp : ∀ x a i, jP x (row (a,i)) = 0) (hq : ∀ x a i, jQ x (col (a,i)) = 0) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ M : Matrix (Fin n) (Fin n) ℂ, M.rank < r →
      (1/4 : ℝ) ≤ ‖rectHS (M.submatrix p q)‖ → ‖rectHS M‖ ≤ 2 →
      ∃ X : Matrix (Fin m) (Fin l) ℂ,
        (∀ u : Fin d, ∀ v : Fin e,
          (∑ t : Fin r, ∑ b : Fin l, ∑ a : Fin m,
            (graphBasisTuple Q jQ col U δ v t b *
              star (graphBasisTuple P jP row V δ u t a)) * X a b) = 0) ∧
        ‖rectOp X‖ ≤ 1 ∧ μ ≤ (Matrix.trace ((M.submatrix p q).conjTranspose * X)).re := by
  have hs : (δ • (1 : Matrix (Fin e) (Fin e) ℂ)).conjTranspose =
      star δ • (1 : Matrix (Fin e) (Fin e) ℂ) := by simp
  have hi : (δ • (1 : Matrix (Fin e) (Fin e) ℂ)).conjTranspose * ((star δ)⁻¹ • 1) = 1 := by
    rw [hs, Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul,
      mul_inv_cancel₀ (by simpa using hδ), one_smul]
  exact graph_finite_detection p q
    (fun u t a => graphBasisTuple P jP row V δ u t a)
    (fun v t b => graphBasisTuple Q jQ col U δ v t b)
    (δ • 1) (δ⁻¹ • 1) (δ • 1) ((star δ)⁻¹ • 1)
    (scalar_one_inverse δ hδ d) hi row col
    (graphBasisTuple_read P jP row V δ hr hp)
    (graphBasisTuple_read Q jQ col U δ hc hq)


/-- The concrete rectangular block acting on each graph coordinate. -/
def tupleCross {m l r : ℕ} (X : Matrix (Fin m) (Fin l) ℂ) :
    PiLp 2 (fun _ : Fin r => Coord l) →ₗ[ℂ] PiLp 2 (fun _ : Fin r => Coord m) where
  toFun z := (WithLp.equiv 2 (Fin r → Coord m)).symm
    (fun i => Matrix.toEuclideanLin X (z i))
  map_add' x y := by
    apply (WithLp.equiv 2 _).injective
    funext i
    exact (Matrix.toEuclideanLin X).map_add (x i) (y i)
  map_smul' c x := by
    apply (WithLp.equiv 2 _).injective
    funext i
    exact (Matrix.toEuclideanLin X).map_smul c (x i)

theorem tupleCross_pairing {m l r : ℕ} (X : Matrix (Fin m) (Fin l) ℂ)
    (y : PiLp 2 (fun _ : Fin r => Coord m)) (z : PiLp 2 (fun _ : Fin r => Coord l)) :
    ⟪y, tupleCross X z⟫_ℂ =
      ∑ t : Fin r, ∑ j : Fin l, ∑ i : Fin m, (z t j * star (y t i)) * X i j := by
  classical
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (∑ i : Fin m, (∑ j : Fin l, X i j * z t j) * star (y t i)) = _
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))

/-- Extending the finite matrix pairing test from graph basis pairs certifies
actual invariance of the cross corner on the whole installed graph. -/
theorem installed_cross_from_basis_test {H' : Type*}
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    {l e : ℕ}
    (P : Submodule ℂ (PiLp 2 (fun _ : Fin r => H)))
    (Q : Submodule ℂ (PiLp 2 (fun _ : Fin r => H')))
    (jP : H →ₗ[ℂ] Coord m) (jQ : H' →ₗ[ℂ] Coord l)
    (row : Fin r × Fin d → Fin m) (col : Fin r × Fin e → Fin l)
    (V : P ≃ₗ[ℂ] Coord d) (U : Q ≃ₗ[ℂ] Coord e)
    (δ : ℂ) (X : Matrix (Fin m) (Fin l) ℂ)
    (hX : ∀ u : Fin d, ∀ v : Fin e,
      (∑ t : Fin r, ∑ b : Fin l, ∑ a : Fin m,
        (graphBasisTuple Q jQ col U δ v t b *
          star (graphBasisTuple P jP row V δ u t a)) * X a b) = 0) :
    ∀ z ∈ LinearMap.range
      (A2ConcreteGraph.installedGraph Q jQ (slotInsert col) U.toLinearMap δ),
      tupleCross X z ∈ (LinearMap.range
        (A2ConcreteGraph.installedGraph P jP (slotInsert row) V.toLinearMap δ))ᗮ := by
  intro z hz
  rw [← graphBasisTuple_span Q jQ col U δ] at hz
  rw [← graphBasisTuple_span P jP row V δ]
  have hh : (Submodule.span ℂ (Set.range (graphBasisTuple Q jQ col U δ))).map
      (tupleCross X) ≤ (Submodule.span ℂ (Set.range (graphBasisTuple P jP row V δ)))ᗮ := by
    rw [Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    apply (mem_graph_cross_iff _ _).mpr
    intro u
    apply inner_eq_zero_symm.mp
    rw [tupleCross_pairing]
    exact hX u v
  exact hh ⟨z, hz, rfl⟩


/-- The detector tests the full actual installed graph, not only a
matrix indexed by an abstract coefficient basis. -/
theorem uniform_detector_on_installed_graphs {H' : Type*}
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    {n l e : ℕ} (p : Fin m → Fin n) (q : Fin l → Fin n)
    (P : Submodule ℂ (PiLp 2 (fun _ : Fin r => H)))
    (Q : Submodule ℂ (PiLp 2 (fun _ : Fin r => H')))
    (jP : H →ₗ[ℂ] Coord m) (jQ : H' →ₗ[ℂ] Coord l)
    (row : Fin r × Fin d → Fin m) (col : Fin r × Fin e → Fin l)
    (V : P ≃ₗ[ℂ] Coord d) (U : Q ≃ₗ[ℂ] Coord e)
    (δ : ℂ) (hδ : δ ≠ 0)
    (hr : Function.Injective row) (hc : Function.Injective col)
    (hp : ∀ x a i, jP x (row (a,i)) = 0) (hq : ∀ x a i, jQ x (col (a,i)) = 0) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ M : Matrix (Fin n) (Fin n) ℂ, M.rank < r →
      (1/4 : ℝ) ≤ ‖rectHS (M.submatrix p q)‖ → ‖rectHS M‖ ≤ 2 →
      ∃ X : Matrix (Fin m) (Fin l) ℂ,
        (∀ z ∈ LinearMap.range
          (A2ConcreteGraph.installedGraph Q jQ (slotInsert col) U.toLinearMap δ),
          tupleCross X z ∈ (LinearMap.range
            (A2ConcreteGraph.installedGraph P jP (slotInsert row) V.toLinearMap δ))ᗮ) ∧
        ‖rectOp X‖ ≤ 1 ∧ μ ≤ (Matrix.trace ((M.submatrix p q).conjTranspose * X)).re := by
  obtain ⟨μ, hpμ, hdet⟩ :=
    uniform_detector_on_installed_bases p q P Q jP jQ row col V U δ hδ hr hc hp hq
  refine ⟨μ, hpμ, fun M hM hlow hhigh => ?_⟩
  obtain ⟨X, hX, hXn, hXpay⟩ := hdet M hM hlow hhigh
  exact ⟨X, installed_cross_from_basis_test P Q jP jQ row col V U δ X hX, hXn, hXpay⟩


/-- Canonical layout: the old coordinates come first, followed by the
r orthogonal auxiliary slots indexed by their Cartesian product. -/
def auxiliaryChart (k r d : ℕ) : Fin r × Fin d → Fin (k + r*d) :=
  (Fin.natAddEmb k) ∘ finProdFinEquiv

theorem auxiliaryChart_injective (k r d : ℕ) : Function.Injective (auxiliaryChart k r d) :=
  (Fin.natAddEmb k).injective.comp finProdFinEquiv.injective

def primaryChart (k b : ℕ) : Coord k →ₗ[ℂ] Coord (k+b) :=
  Matrix.toEuclideanLin (fun i j => if i = Fin.castAdd b j then 1 else 0)

theorem primaryChart_vanish_auxiliary (k r d : ℕ) (x : Coord k) (a : Fin r) (i : Fin d) :
    primaryChart k (r*d) x (auxiliaryChart k r d (a,i)) = 0 := by
  classical
  change (∑ j, (if auxiliaryChart k r d (a,i) = Fin.castAdd (r*d) j then
      (1 : ℂ) else 0) * x j) = 0
  apply Finset.sum_eq_zero
  intro j _
  have hne : auxiliaryChart k r d (a,i) ≠ Fin.castAdd (r*d) j := by
    intro h
    have z := congrArg Fin.val h
    change k + (finProdFinEquiv (a,i) : Fin (r*d)).val = j.val at z
    exact (not_le_of_gt j.isLt) (z ▸ Nat.le_add_right k _)
  simp [hne]

/-- The one-stage detector for standard finite coordinate blocks, including
membership in the actual cross corner. No slot-support axioms remain. -/
theorem uniform_detector_canonical_graph_stage {n kplus kminus r d e : ℕ}
    (p : Fin (kplus + r*d) → Fin n) (q : Fin (kminus + r*e) → Fin n)
    (P : Submodule ℂ (PiLp 2 (fun _ : Fin r => Coord kplus)))
    (Q : Submodule ℂ (PiLp 2 (fun _ : Fin r => Coord kminus)))
    (V : P ≃ₗ[ℂ] Coord d) (U : Q ≃ₗ[ℂ] Coord e) (δ : ℂ) (hδ : δ ≠ 0) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ M : Matrix (Fin n) (Fin n) ℂ, M.rank < r →
      (1/4 : ℝ) ≤ ‖rectHS (M.submatrix p q)‖ → ‖rectHS M‖ ≤ 2 →
      ∃ X : Matrix (Fin (kplus + r*d)) (Fin (kminus + r*e)) ℂ,
        (∀ z ∈ LinearMap.range (A2ConcreteGraph.installedGraph Q (primaryChart kminus (r*e))
          (slotInsert (auxiliaryChart kminus r e)) U.toLinearMap δ),
            tupleCross X z ∈ (LinearMap.range
              (A2ConcreteGraph.installedGraph P (primaryChart kplus (r*d))
                (slotInsert (auxiliaryChart kplus r d)) V.toLinearMap δ))ᗮ) ∧
        ‖rectOp X‖ ≤ 1 ∧ μ ≤ (Matrix.trace ((M.submatrix p q).conjTranspose * X)).re :=
  uniform_detector_on_installed_graphs p q P Q (primaryChart kplus (r*d)) (primaryChart kminus (r*e))
    (auxiliaryChart kplus r d) (auxiliaryChart kminus r e) V U δ hδ
    (auxiliaryChart_injective kplus r d) (auxiliaryChart_injective kminus r e)
    (primaryChart_vanish_auxiliary kplus r d) (primaryChart_vanish_auxiliary kminus r e)


/-- Membership of the concrete rectangular corner, stated using the full
installed graphs. The actual finite stage can use this predicate directly in
its lower off-diagonal block. -/
def IsCanonicalCross {kplus kminus r d e : ℕ}
    (P : Submodule ℂ (PiLp 2 (fun _ : Fin r => Coord kplus)))
    (Q : Submodule ℂ (PiLp 2 (fun _ : Fin r => Coord kminus)))
    (V : P ≃ₗ[ℂ] Coord d) (U : Q ≃ₗ[ℂ] Coord e) (δ : ℂ)
    (X : Matrix (Fin (kplus + r*d)) (Fin (kminus + r*e)) ℂ) : Prop :=
  ∀ z ∈ LinearMap.range (A2ConcreteGraph.installedGraph Q (primaryChart kminus (r*e))
      (slotInsert (auxiliaryChart kminus r e)) U.toLinearMap δ),
    tupleCross X z ∈ (LinearMap.range
      (A2ConcreteGraph.installedGraph P (primaryChart kplus (r*d))
        (slotInsert (auxiliaryChart kplus r d)) V.toLinearMap δ))ᗮ

/-- Close the bridge to the uniform weighted A3 detector. The remaining
algebraic input is exactly that the actual stage contains its pure cross
block with zero diagonals. -/
theorem canonical_graph_uniform_good_leaf {n kplus kminus r d e : ℕ}
    (p : Fin (kplus + r*d) → Fin n) (q : Fin (kminus + r*e) → Fin n)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (P : Submodule ℂ (PiLp 2 (fun _ : Fin r => Coord kplus)))
    (Q : Submodule ℂ (PiLp 2 (fun _ : Fin r => Coord kminus)))
    (V : P ≃ₗ[ℂ] Coord d) (U : Q ≃ₗ[ℂ] Coord e) (δ : ℂ) (hδ : δ ≠ 0)
    (A : Set (Coord n →L[ℂ] Coord n))
    (hA : ∀ D, IsCanonicalCross P Q V U δ D →
      A3DetectorBridge.crossLeafOp (a3RowInsert q hq) (a3RowInsert p hp) D ∈ A) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ {k h : ℕ}
      (X : Fin k → Coord n) (Y : Fin h → Coord n) (w : Fin k × Fin h → ℂ),
      k < r → A3MatrixEnergy.energy (A3DetectorBridge.leafWeightMatrix w) = 1 →
      A3MatrixEnergy.Upper (A3DetectorBridge.leafFrameMatrix X) (17/16) →
      A3MatrixEnergy.Upper (A3DetectorBridge.leafFrameMatrix Y) (17/16) →
      A3MatrixEnergy.Lower ((A3DetectorBridge.leafFrameMatrix Y).submatrix p id) (5/8) →
      A3MatrixEnergy.Lower ((A3DetectorBridge.leafFrameMatrix X).submatrix q id) (5/8) →
      ∃ B ∈ A, ‖B‖ ≤ 1 ∧ μ ≤ (a3WeightedPair w B X Y).re := by
  obtain ⟨μ,hm,hd⟩ := uniform_detector_canonical_graph_stage p q P Q V U δ hδ
  refine ⟨μ,hm,?_⟩
  intro k h X Y w hr hw hX hY hV hW
  exact A3DetectorBridge.good_leaf_canonical_detector p q hp hq
    (IsCanonicalCross P Q V U δ) A hA μ hd X Y w hr hw hX hY hV hW


variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Coordinate-wise tuple insertion for the two orthogonal sides. -/
def sideLift {s : ℕ} (J : Coord s →ₗᵢ[ℂ] F) :
    PiLp 2 (fun _ : Fin r => Coord s) →ₗ[ℂ] PiLp 2 (fun _ : Fin r => F) where
  toFun z := (WithLp.equiv 2 (Fin r → F)).symm (fun i => J (z i))
  map_add' x y := by
    apply (WithLp.equiv 2 _).injective
    funext i
    exact J.map_add (x i) (y i)
  map_smul' a x := by
    apply (WithLp.equiv 2 _).injective
    funext i
    exact J.map_smul a (x i)

/-- The tested pure cross block really preserves the graph-fork subspace
inside the full ambient leaf. It vanishes on the plus side. -/
theorem pureCross_preserves_graph_fork {l : ℕ}
    (Jin : Coord l →ₗᵢ[ℂ] F) (Jout : Coord m →ₗᵢ[ℂ] F)
    (hortho : ∀ x y, ⟪Jin x, Jout y⟫_ℂ = 0)
    (Gin : Submodule ℂ (PiLp 2 (fun _ : Fin r => Coord l)))
    (Gout : Submodule ℂ (PiLp 2 (fun _ : Fin r => Coord m)))
    (X : Matrix (Fin m) (Fin l) ℂ)
    (hX : ∀ z ∈ Gin, tupleCross X z ∈ Goutᗮ) :
    ∀ z ∈ Gin.map (sideLift Jin) ⊔ (Goutᗮ).map (sideLift Jout),
      a3TupleAction (A3DetectorBridge.crossLeafOp Jin Jout X) z ∈
        Gin.map (sideLift Jin) ⊔ (Goutᗮ).map (sideLift Jout) := by
  have hin : ∀ x, Jin.toContinuousLinearMap.adjoint (Jin x) = x := by
    intro x
    apply ext_inner_left ℂ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact Jin.inner_map_map y x
  have hout : ∀ y, Jin.toContinuousLinearMap.adjoint (Jout y) = 0 := by
    intro y
    apply ext_inner_left ℂ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
    exact hortho x y
  intro z hz
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨u,hu,rfl⟩ := ha
  obtain ⟨v,hv,rfl⟩ := hb
  have hEq :
      a3TupleAction (A3DetectorBridge.crossLeafOp Jin Jout X) (sideLift Jin u + sideLift Jout v) =
        sideLift Jout (tupleCross X u) := by
    apply (WithLp.equiv 2 _).injective
    funext i
    change Jout ((rectOp X) (Jin.toContinuousLinearMap.adjoint (Jin (u i) + Jout (v i)))) =
      Jout (Matrix.toEuclideanLin X (u i))
    rw [map_add, hin, hout, add_zero]
    rfl
  rw [hEq]
  exact Submodule.mem_sup_right ⟨tupleCross X u, hX u hu, rfl⟩


/-- Coordinate insertion into disjoint row lists has orthogonal ranges. -/
theorem rowInsert_pair_zero {m l n : ℕ}
    (p : Fin m → Fin n) (q : Fin l → Fin n)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (hsep : ∀ i j, p i ≠ q j) (x : Coord l) (y : Coord m) :
    ⟪a3RowInsert q hq x, a3RowInsert p hp y⟫_ℂ = 0 := by
  have hz (i : Fin m) : (a3RowInsert q hq x) (p i) = 0 := by
    change (ContinuousLinearMap.adjoint (a3RowRestrict q) x) (p i) = 0
    have hqz : a3RowRestrict q (EuclideanSpace.single (p i) (1 : ℂ)) = 0 := by
      ext j
      simp [a3RowRestrict_apply, EuclideanSpace.single_apply, Ne.symm (hsep i j)]
    have h := ContinuousLinearMap.adjoint_inner_right (a3RowRestrict q)
      (EuclideanSpace.single (p i) (1 : ℂ)) x
    rw [hqz, inner_zero_left] at h
    simpa only [EuclideanSpace.inner_single_left, map_one, one_mul] using h
  have hr : a3RowRestrict p (a3RowInsert q hq x) = 0 := by
    ext i
    exact hz i
  change ⟪a3RowInsert q hq x, (a3RowRestrict p).adjoint y⟫_ℂ = 0
  rw [ContinuousLinearMap.adjoint_inner_right, hr, inner_zero_left]

/-- Square block detector with its actual invariant subspace: no extra
admissibility hypothesis beyond disjointness of the chosen side coordinates.
Membership in a caller's particular smaller stage algebra is a separate
obligation (there it suffices to include all such pure allowed corners). -/
theorem canonical_graph_good_leaf_preserving {n kplus kminus r d e : ℕ}
    (p : Fin (kplus + r*d) → Fin n) (q : Fin (kminus + r*e) → Fin n)
    (hp : Function.Injective p) (hq : Function.Injective q) (hsep : ∀ i j, p i ≠ q j)
    (P : Submodule ℂ (PiLp 2 (fun _ : Fin r => Coord kplus)))
    (Q : Submodule ℂ (PiLp 2 (fun _ : Fin r => Coord kminus)))
    (V : P ≃ₗ[ℂ] Coord d) (U : Q ≃ₗ[ℂ] Coord e) (δ : ℂ) (hδ : δ ≠ 0) :
    let Gin := LinearMap.range (A2ConcreteGraph.installedGraph Q
      (primaryChart kminus (r*e)) (slotInsert (auxiliaryChart kminus r e)) U.toLinearMap δ)
    let Gout := LinearMap.range (A2ConcreteGraph.installedGraph P
      (primaryChart kplus (r*d)) (slotInsert (auxiliaryChart kplus r d)) V.toLinearMap δ)
    let Dnew := Gin.map (sideLift (a3RowInsert q hq)) ⊔
      Goutᗮ.map (sideLift (a3RowInsert p hp))
    ∃ μ : ℝ, 0 < μ ∧ ∀ {k h : ℕ}
      (X : Fin k → Coord n) (Y : Fin h → Coord n) (w : Fin k × Fin h → ℂ),
      k < r → A3MatrixEnergy.energy (A3DetectorBridge.leafWeightMatrix w) = 1 →
      A3MatrixEnergy.Upper (A3DetectorBridge.leafFrameMatrix X) (17/16) →
      A3MatrixEnergy.Upper (A3DetectorBridge.leafFrameMatrix Y) (17/16) →
      A3MatrixEnergy.Lower ((A3DetectorBridge.leafFrameMatrix Y).submatrix p id) (5/8) →
      A3MatrixEnergy.Lower ((A3DetectorBridge.leafFrameMatrix X).submatrix q id) (5/8) →
      ∃ B : Coord n →L[ℂ] Coord n,
        (∀ z ∈ Dnew, a3TupleAction B z ∈ Dnew) ∧
        ‖B‖ ≤ 1 ∧ μ ≤ (a3WeightedPair w B X Y).re := by
  intro Gin Gout Dnew
  let A : Set (Coord n →L[ℂ] Coord n) := {B | ∀ z ∈ Dnew, a3TupleAction B z ∈ Dnew}
  have hA : ∀ D, IsCanonicalCross P Q V U δ D →
      A3DetectorBridge.crossLeafOp (a3RowInsert q hq) (a3RowInsert p hp) D ∈ A := by
    intro D hD
    exact pureCross_preserves_graph_fork (a3RowInsert q hq) (a3RowInsert p hp)
      (rowInsert_pair_zero p q hp hq hsep) Gin Gout D hD
  exact canonical_graph_uniform_good_leaf p q hp hq P Q V U δ hδ A hA


/-- The explicit matrix slot is exactly the canonical isometric insertion. -/
theorem slotInsert_eq_rowInsert {s b a : ℕ} (row : Fin a × Fin b → Fin s)
    (hinj : Function.Injective row) (t : Fin a) :
    slotInsert row t =
      (a3RowInsert (fun i => row (t,i))
        (fun i j h => congrArg Prod.snd (hinj h))).toLinearMap := by
  classical
  apply (EuclideanSpace.basisFun (Fin b) ℂ).toBasis.ext
  intro j
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  change slotInsert row t (EuclideanSpace.single j 1) =
    (a3RowRestrict (fun i => row (t,i))).adjoint (EuclideanSpace.single j 1)
  rw [a3RowRestrict_adjoint_single]
  ext i
  change (∑ k, (if i = row (t,k) then (1 : ℂ) else 0) *
    EuclideanSpace.single j (1 : ℂ) k) = EuclideanSpace.single (row (t,j)) (1 : ℂ) i
  rw [Finset.sum_eq_single j]
  · simp [EuclideanSpace.single_apply, eq_comm]
  · intro k _ hk
    simp [EuclideanSpace.single_apply, hk, Ne.symm hk]
  · simp

theorem slotInsert_norm {s b a : ℕ} (row : Fin a × Fin b → Fin s)
    (hinj : Function.Injective row) (t : Fin a) (u : Coord b) :
    ‖slotInsert row t u‖ = ‖u‖ := by
  rw [slotInsert_eq_rowInsert row hinj t]
  exact (a3RowInsert (fun i => row (t,i))
    (fun i j h => congrArg Prod.snd (hinj h))).norm_map u

/-- Exact unbalanced one-side graph motion in the actual installed tuple.
The balanced fork contributes the additional squared factor 1/2. -/
theorem installedGraph_primary_sub_norm_sq
    (P : Submodule ℂ (PiLp 2 (fun _ : Fin r => H))) (j : H →ₗ[ℂ] Coord m)
    (row : Fin r × Fin d → Fin m) (hinj : Function.Injective row)
    (U : P →ₗ[ℂ] Coord d) (δ : ℂ) (z : P) :
    ‖A2ConcreteGraph.installedGraph P j (slotInsert row) U δ z -
      (WithLp.equiv 2 (Fin r → Coord m)).symm (fun t => j ((z : PiLp 2 (fun _ : Fin r => H)) t))‖ ^ 2 =
    (r : ℝ) * ‖δ‖ ^ 2 * ‖U z‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  have hh (t : Fin r) :
      (A2ConcreteGraph.installedGraph P j (slotInsert row) U δ z -
        (WithLp.equiv 2 (Fin r → Coord m)).symm
          (fun t => j ((z : PiLp 2 (fun _ : Fin r => H)) t))) t =
      δ • slotInsert row t (U z) := by
    change A2ConcreteGraph.installedGraph P j (slotInsert row) U δ z t -
      j ((z : PiLp 2 (fun _ : Fin r => H)) t) = _
    rw [A2ConcreteGraph.installedGraph_apply, add_sub_cancel_left]
  simp_rw [hh, norm_smul, slotInsert_norm row hinj]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring


omit [CompleteSpace F] in
theorem sideLift_norm_sq {s : ℕ} (J : Coord s →ₗᵢ[ℂ] F)
    (x : PiLp 2 (fun _ : Fin r => Coord s)) :
    ‖sideLift J x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  change (∑ i, ‖J (x i)‖ ^ 2) = ∑ i, ‖x i‖ ^ 2
  simp only [J.norm_map]

omit [CompleteSpace F] in
/-- One graph-side substitution in the balanced copy: the untouched primary
companion cancels exactly. Norm squared of c equal to one half gives (4). -/
theorem balanced_installedGraph_primary_move_sq
    (P : Submodule ℂ (PiLp 2 (fun _ : Fin r => H))) (j : H →ₗ[ℂ] Coord m)
    (row : Fin r × Fin d → Fin m) (hinj : Function.Injective row)
    (U : P →ₗ[ℂ] Coord d) (δ c : ℂ) (z : P)
    (J : Coord m →ₗᵢ[ℂ] F) (companion : PiLp 2 (fun _ : Fin r => F)) :
    ‖c • (sideLift J (A2ConcreteGraph.installedGraph P j (slotInsert row) U δ z) + companion) -
      c • (sideLift J ((WithLp.equiv 2 (Fin r → Coord m)).symm
        (fun t => j ((z : PiLp 2 (fun _ : Fin r => H)) t))) + companion)‖ ^ 2 =
    ‖c‖ ^ 2 * ((r : ℝ) * ‖δ‖ ^ 2 * ‖U z‖ ^ 2) := by
  rw [← smul_sub, add_sub_add_right_eq_sub, ← map_sub, norm_smul, mul_pow,
    sideLift_norm_sq, installedGraph_primary_sub_norm_sq P j row hinj U δ z]

end Shifts.A2ConcreteDetector

#print axioms Shifts.A2ConcreteDetector.slotInsert_read
#print axioms Shifts.A2ConcreteDetector.graphBasisTuple_read
#print axioms Shifts.A2ConcreteDetector.graphBasisTuple_span
#print axioms Shifts.A2ConcreteDetector.uniform_detector_on_installed_bases

#print axioms Shifts.A2ConcreteDetector.tupleCross_pairing
#print axioms Shifts.A2ConcreteDetector.installed_cross_from_basis_test

#print axioms Shifts.A2ConcreteDetector.uniform_detector_on_installed_graphs

#print axioms Shifts.A2ConcreteDetector.primaryChart_vanish_auxiliary
#print axioms Shifts.A2ConcreteDetector.uniform_detector_canonical_graph_stage

#print axioms Shifts.A2ConcreteDetector.canonical_graph_uniform_good_leaf

#print axioms Shifts.A2ConcreteDetector.pureCross_preserves_graph_fork

#print axioms Shifts.A2ConcreteDetector.rowInsert_pair_zero
#print axioms Shifts.A2ConcreteDetector.canonical_graph_good_leaf_preserving

#print axioms Shifts.A2ConcreteDetector.slotInsert_eq_rowInsert
#print axioms Shifts.A2ConcreteDetector.slotInsert_norm
#print axioms Shifts.A2ConcreteDetector.installedGraph_primary_sub_norm_sq

#print axioms Shifts.A2ConcreteDetector.sideLift_norm_sq
#print axioms Shifts.A2ConcreteDetector.balanced_installedGraph_primary_move_sq
