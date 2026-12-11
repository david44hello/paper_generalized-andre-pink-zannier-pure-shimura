# Pure Shimura lattices, frames and complexity bounds

This Lean development accompanies version 1.06 of *Effective and Uniform Generalized André–Pink–Zannier in All Pure Shimura Varieties*. It uses Lean 4.35.0 and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. [Paper, version 1.06](https://zenodo.org/records/25076928)

The formalization starts with the integer structure matrices of a Lie lattice. It constructs the coordinate Lie algebra, proves the Cartan splitting at an actual period point, and shows that a rational Lie subalgebra meeting the domain is reductive. The frame results construct a frame over every point of the chosen connected component and prove that the Petersson quantity defines a function there. A rank-three integral example realizes a one-dimensional domain.

For a product of total rank N, the index bound is the product of the individual index bounds times the factorial of floor(N/3). For a bounded integral graph representing a modular isogeny, the primitive positive determinant is at most 3 sqrt(3) times the cube of the generator height. The development also proves the Hecke index estimate, the orthogonal fixed-lattice discriminant estimate, and the stated degree bounds for finitely generated fields. The minimum-complexity theorem proves that a special lift attains the minimum. The table in `CLAIM_MAP.tsv` identifies individual statements and their scope.

## Verification

`RegistryChallenge.lean` contains the mathematical interfaces and open target statements. It imports Mathlib directly. `RegistrySolution.lean` imports the proof modules. The list in `comparator.json` identifies the declarations to compare. Seven of them verify the structure laws used to construct the coordinate Lie algebra, its real subalgebra, and the integral direct sum.

With the pinned packages available, run these commands from the project directory.

```sh
bash scripts/check.sh
lake comparator --config=comparator.json
```

`scripts/check.sh` verifies the frozen statement hashes, builds the proof and companion modules, and checks the logical dependencies in `PrintAxioms.lean`. The permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`.

## Conditional results

The four pure Shimura inputs from Appendix A are proposition definitions in `APZ/UNREFEREED/Inputs.lean`. Companion theorems take the input they use as an explicit argument. The arbitrary-model bound, together with the proved minimum-complexity result, gives a bounded special lift of the least special closure of an optimal subvariety. The effective input gives an Ackermann bound for the number of optimal subvarieties cut out by projective equations. Its degree-to-weight step handles nonhomogeneous polynomials and degree zero.

The main André–Pink–Zannier assertions of Theorems 1.1 and 1.2 and Corollary 1.3 retain their conditional status. The proof covers the coordinate discriminant and elliptic-lattice endomorphism step of Proposition 2.6(2). The fundamental-discriminant divisibility step, the geometric identification of maximal compact subgroups, and the cusp-form dictionary are outside the proved scope.

## Sources and license

The common pure definitions derive from the two formal statements cited in Appendix A. `APZ/Definitions.lean` gives their coordinate data in the namespaces `APZ.PureShimura` and `APZ.PureShimuraBounds`. The matching paper PDF and TeX have MD5 digests `dc7faf7bc165868bdf678690e8091124` and `feffa8c9becad45eed68aa641ffbd941`, respectively. OpenAI Codex wrote the formalization. The source is licensed under Apache-2.0.
