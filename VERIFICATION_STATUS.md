# Verification guide

The repository contains two Lean projects with separate dependency directories. Both pin Lean 4.19.0 (commit `6caaee842e94`) and Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Keep both Lake manifests as supplied.

| Project | What the workflow checks | Evidence |
| --- | --- | --- |
| [Two shifts](lean/) | 185 local modules including `Shifts`, 16 axiom checks and an additional Lean kernel replay | [Statement and axiom reference](lean/Audit.txt), [kernel reference](lean/KernelReplay.txt) |
| [Finite blocks](finite-block/) | 122 local modules in the endpoint import graph and 19 axiom checks after rebuilding | [Module order](finite-block/BUILD_ORDER.txt), [names and reference results](finite-block/ISOLATED-ENDPOINT-REPLAY.txt) |

These numbers apply to version 1.0.0. For evidence for a particular commit, select its [workflow run](https://github.com/Hatsuwr/two-bilateral-shifts/actions/workflows/verify.yml) and inspect both job logs. The tracked reports are reference outputs from development. Each run generates new output.

## Direct Lake build of the paper

In a clean checkout with the pinned Lean toolchain, run

```sh
cd lean
lake exe cache get
lake build Shifts
lake env lean -s65536 Audit.lean
lake env lean -s65536 --run KernelReplay.lean
```

The commands also apply inside the `BilateralShifts` directory of the [exact proof archive](https://github.com/Hatsuwr/two-bilateral-shifts/releases/download/v1.0.0/Two-bilateral-shifts-Lean-core.zip) named on page 9. From that directory run `sha256sum -c SHA256SUMS` to check its 195 source and reference files. The ZIP digest on page 9 describes that release asset. GitHub's automatically generated source archives contain the whole repository and have different digests.

### Matching the formal statements

- **Theorem 1** uses [a one-dimensional bilateral wandering space](lean/Shifts/MainTheorem.lean) for the given shift. The second shift has a bilateral basis indexed by the integers and natural numbers. The orbit uses the forward unital algebra. Failure at the next order concerns its weak operator closure. The minimum is expressed by `IsLeast`. Operator distance is a separate `Metric.infDist` statement.
- **Corollary 2** uses [the unit Fourier generator characterization](lean/Shifts/SimpleModel.lean) through `simpleShift_iff_rank_one`. The [formal corollary](lean/Shifts/Publication.lean) asserts properness, strong closedness, inclusion of the prescribed shift and triviality of the closed common invariant subspaces.
- **Proposition 3** uses [the combined theorem](lean/Shifts/Publication.lean). The word set is the subsemigroup of forward products. The empty word would make the distance claim false. Taking the one-letter word $S$ supplies the tuple in Theorem 1. The density clause assumes the algebra contains $S,T,S^*$.

The kernel reference reports 2,175 distinct logical declarations over 62 external import roots, with no new logical axioms. It records 1,659 theorem entries, six identical repeats and 887 excluded unsafe or partial compiler entries. The [replay program](lean/KernelReplay.lean) starts from the external imports, checks the logical declarations with Lean's kernel and requires eight named results to be present afterward. Mathlib and the external dependencies are imported.

## Finite-block proof

From the repository root run `bash verification/check.sh finite-block`. The build checks the 132 files in the project manifest, verifies the import graph and compiles in dependency order. It then imports the final module and audits all 19 named declarations. The two [carrier statements](finite-block/A2A3FiniteBlockCarrierType.lean) give the space and the transitivity gap. No two-shift theorem is imported. This project has no separate post-build kernel replay pass.

## Automated checks and their limits

[The checker](verification/check.py) verifies the hashes, the dependency revisions on disk and the Lean version. Each job uses the Mathlib cache for dependencies and runs Lean directly under `lake env` with a new output directory for project files. Set `JOBS=1` to compile one module at a time on a smaller machine. For both projects every named axiom report must contain exactly `propext`, `Classical.choice` and `Quot.sound`. Compiler warnings are retained in the logs.

The mathematical statements have formal proofs. The paper gives a shorter Fourier argument in Section 3. The formal check does not certify every intermediate step of the exposition, historical attributions, priority or peer review.
