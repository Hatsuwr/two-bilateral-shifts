import Shifts.A2InvariantFamily
import Mathlib.Analysis.InnerProductSpace.Orthogonal

noncomputable section
namespace Shifts.A2InitialFrames
open Shifts.A2InvariantFamily
open scoped InnerProductSpace

variable {r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def d (u : Fin (r+r) → H) : Tuples r H :=
  (WithLp.equiv 2 _).symm (fun i => u (i.castAdd r))

def e (u : Fin (r+r) → H) : Tuples r H :=
  (WithLp.equiv 2 _).symm (fun i => u (Fin.natAdd r i))

def graph (u : Fin (r+r) → H) : Submodule ℂ (Tuples r H) :=
  ℂ ∙ d u

theorem left_mem (u : Fin (r+r) → H) : d u ∈ graph u :=
  Submodule.subset_span (Set.mem_singleton _)

theorem right_mem (u : Fin (r+r) → H) (h : Orthonormal ℂ u) : e u ∈ (graph u)ᗮ := by
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro i hi
  apply h.inner_eq_zero
  intro he
  have he' := congrArg Fin.val he
  change i.val = r + i.val at he'
  omega

theorem coordinate_frames (u : Fin (r+r) → H) (h : Orthonormal ℂ u) :
    Orthonormal ℂ (fun i => d u i) ∧ Orthonormal ℂ (fun i => e u i) := by
  exact ⟨h.comp (Fin.castAddEmb r) (Fin.castAddEmb r).injective,
    h.comp (Fin.natAddEmb r) (Fin.natAddEmb r).injective⟩

end Shifts.A2InitialFrames

#print axioms Shifts.A2InitialFrames.left_mem
#print axioms Shifts.A2InitialFrames.right_mem
#print axioms Shifts.A2InitialFrames.coordinate_frames
