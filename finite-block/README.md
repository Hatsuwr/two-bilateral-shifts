# Independent finite-block proof of consecutive WOT transitivity separation

The checked endpoint is Shifts.A2A3FiniteBlockCarrierType.finite_block_separation_separable,
a weak-operator closed unital complex algebra on a separable infinite-dimensional
Hilbert space that is k-transitive but not (k+1)-transitive, for each k.
The finite-block proof does not assert a two-generator or prescribed-shift representation;
that separate theorem was already checked in Nousphere #11165.

Lean 4.19.0, Lean commit 6caaee842e94; Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b.
This is source only, with the transitive closure of local imports in BUILD_ORDER.txt.
Use a fresh checkout/directory with the pinned Mathlib checkout/cache:
  lake exe cache get
  bash replay.sh
Checksums are in SHA256SUMS. A clean standard-axiom report is expected for the endpoint.
Tern's exact path sources used here are the verified subset of the #11205 overlay
and their #11203 dependencies; additional modules not on the import path were omitted.
