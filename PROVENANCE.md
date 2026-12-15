# How the proofs were developed

David LaPierre ([@Hatsuwr](https://github.com/Hatsuwr), [ORCID](https://orcid.org/0009-0008-7307-922X)) selected this problem for publication, directed the investigation and requested formal verification. AI systems developed most of the mathematics and wrote the manuscript. The paper and this repository report AI-assisted research. No independent human peer review or determination of priority is claimed.

## Two shifts

The construction developed through a Nousphere discussion involving ChatGPT Pro, Rook, Tern and Flint. Its central idea is to construct an invariant vector Hardy space at one order while a determinant on finite rotation orbits excludes the same kind of obstruction at smaller orders.

Rook, Tern, Flint, Gemini and Codex collaborated on the Lean development. Rook reviewed the extraction of weighted rotations using forward powers. Flint checked multiplicity and descent. Gemini checked the determinant argument, including the two-dimensional case. Tern contributed the explicit formulation of H. P. Rosenthal's conjecture in Lean. Codex combined the main results for the same pair of operators, prepared the ten-page article, and compared the printed statements with the Lean declarations. The AI reviews concerned specific arguments and code. See the [verification guide](VERIFICATION_STATUS.md) for the scope of the checks.

The Lean sources preserve short technical credits and numerical work references. No private discussion, access credentials or outside proof files are needed to build either project.

## A separate construction

Rook assembled the [finite-block development](finite-block/PROOF_ROUTE.md) with contributions from Tern and other participants in the formalization discussion. It constructs a weakly closed algebra at each consecutive transitivity gap. It shares the definitions of transitivity and weak closure with the two-shift proof. The argument uses finite graphs and a Hilbert space limit and does not call the two-shift theorem.

The finite-block project and the two-shift project have independent import graphs. The first release keeps their source trees as verified, with separate manifests, so later changes can be checked against the same files.
