import Shifts.A3BalancedEmbedding

noncomputable section
namespace Shifts.A2BranchRecursion
open A3DescendantEnergy

def Leaf : ℕ → Type
  | 0 => PUnit
  | d+1 => Fin 2 × Leaf d

instance (d : ℕ) : Fintype (Leaf d) := by
  induction d with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ d ih =>
    letI := ih
    exact inferInstanceAs (Fintype (Fin 2 × Leaf d))

@[simp] theorem leaf_card (d : ℕ) : Fintype.card (Leaf d) = 2^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change Fintype.card (Fin 2 × Leaf d) = _
    rw [Fintype.card_prod, Fintype.card_fin, ih, pow_succ, mul_comm]

variable {K : ℕ → Type*} [∀ n, NormedAddCommGroup (K n)] [∀ n, InnerProductSpace ℂ (K n)]
variable (U : ∀ n, Fin 2 → K n →ₗᵢ[ℂ] K (n+1))
variable (J : ∀ n, K n →ₗᵢ[ℂ] K (n+1))

/-- Terminal-first indexing matches exact flattening of orthogonal copy blocks. -/
def copies (n : ℕ) : ∀ d, Leaf d → K n →ₗᵢ[ℂ] K (n+d)
  | 0, _ => LinearIsometry.id
  | d+1, p => (U (n+d) p.1).comp (copies n d p.2)

def inclusion (n : ℕ) : ∀ d, K n →ₗᵢ[ℂ] K (n+d)
  | 0 => LinearIsometry.id
  | d+1 => (J (n+d)).comp (inclusion n d)

variable [∀ n, CompleteSpace (K n)]

theorem orthogonal_copies
    (hU : ∀ n, OrthogonalFamily ℂ (fun _ : Fin 2 => K n) (U n)) (n d : ℕ) :
    OrthogonalFamily ℂ (fun _ : Leaf d => K n) (copies U n d) := by
  induction d with
  | zero =>
    intro i j hij x y
    letI : Subsingleton (Leaf 0) := inferInstanceAs (Subsingleton PUnit)
    exact (hij (Subsingleton.elim _ _)).elim
  | succ d ih => exact orthogonal_composite _ _ ih (hU _)

theorem inclusion_sum (c : ℂ)
    (hJ : ∀ n x, J n x = c • ∑ i, U n i x)
    (n d : ℕ) (x : K n) :
    inclusion J n d x = c^d • ∑ p : Leaf d, copies U n d p x := by
  induction d generalizing x with
  | zero =>
    change x = c^0 • ∑ _ : PUnit, x
    simp
  | succ d ih =>
    have h := balanced_composite (copies U n d) (U (n+d)) (inclusion J n d) (J (n+d))
      (c^d) c ih (hJ _) x
    simpa only [inclusion, copies, LinearIsometry.comp_apply, pow_succ, mul_comm] using h

end Shifts.A2BranchRecursion

#print axioms Shifts.A2BranchRecursion.leaf_card
#print axioms Shifts.A2BranchRecursion.orthogonal_copies
#print axioms Shifts.A2BranchRecursion.inclusion_sum
