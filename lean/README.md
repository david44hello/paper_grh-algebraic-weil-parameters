# Lean 4 Formalization: Generalized Riemann Hypothesis for Algebraic Weil Parameters

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).

See also the repository overview in [../README.md](../README.md) and the detailed verification guide in [WHAT_TO_READ.md](WHAT_TO_READ.md).

This directory contains the Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization of *Generalized Riemann Hypothesis Proven for Algebraic Weil Parameters over Every Number Field*, comprising **`36` mapped declarations: `26` unconditional declarations (`25` supporting results plus one model-consistency witness, `PROVED`) and `10` conditional versions of the four main results and two geometric applications (`PROVED GIVEN`; the arithmetic and geometric realizations of the main results are not formalized in Lean)**:

- **Theorem 1.1** (`GrhAlgebraicWeil.theorem_1_1_main`, `GrhAlgebraicWeil.theorem_1_1_original_zeros`): entireness, order at most one, nonvanishing off the critical line (`Re s ≠ 1/2`) for the invariant-removed quotient, exact endpoint pole orders at `0` and `1`, and all zeros of the unmodified completed `L`-function lie on `Re s = 1/2`.
- **Proposition 2.1** (`GrhAlgebraicWeil.proposition_2_1_model`, `GrhAlgebraicWeil.proposition_2_1_from_cm_marking`): common compact group model and continuous unitary characters for finite lists of unitarized algebraic Hecke characters, connected directly to Galois-averaged CM trace-form self-adjointness and the real-plane centralizer equality.
- **Theorem 2.2** (`GrhAlgebraicWeil.theorem_2_2_bands`, `GrhAlgebraicWeil.theorem_2_2_von_liechtenstein_Cstar`): simultaneous disjoint-band correlation inequalities on the monomial projection, exact closed support-generated subgroup equality, derived row-and-column affine pullback, and full Condition `C_*`.
- **Theorem 4.1 & Sections 4.1–4.2** (`GrhAlgebraicWeil.theorem_4_1_geometric`, `GrhAlgebraicWeil.corollary_4_1_products_cm_and_diagonal`, `GrhAlgebraicWeil.corollary_4_2_fermat_septic_orbit`): pure semisimple potentially abelian geometric representations with arbitrary finite-image twists, products and pure subquotients of CM abelian varieties and smooth diagonal hypersurfaces in every degree, and the Fermat septic `6`-character orbit with derivation of its three diagonal differentials from the full `15`-element plane-curve basis and non-decomposability beyond imaginary quadratic lines.

## Layout

- `GrhAlgebraicWeil/Defs/Basic.lean`: analytic definitions, centralizer subalgebra, monomial group, cycle products, `AffMonomial`, `lawSupportUnion`, `OmittedLocalFactors`, smoothed prime-power sums, band profiles, and concrete Haar/Lebesgue integrals.
- `GrhAlgebraicWeil/Defs/Geometry.lean`: diagonal hypersurface Euler characteristic and Lefschetz/character sums, `IsPotentiallyAbelian`, tensor/direct-sum/dual homomorphisms, commuting line idempotents, equivariant subquotients, `tateTwistedInvDim`, and Fermat septic differential orders and jump obstruction.
- `GrhAlgebraicWeil/Defs/Inputs.lean`: explicit typed hypothesis structures encoding cited results, standard facts, and intermediate arguments of this paper (zero custom axioms; all inputs appear as ordinary structure parameters, and the arithmetic and geometric realizations are not formalized in Lean).
- `GrhAlgebraicWeil/Paper/Statements.lean`: all `36` formal statements mapped in `CLAIM_MAP.tsv`, wired to complete proofs.
- `GrhAlgebraicWeil/Proofs/`: modular proof files (`Model.lean`, `Geometry.lean`, `AnalyticCore.lean`, `Bands.lean`, `MainTheorems.lean`, `ModelWitness.lean`).
- `PrintAxioms.lean`: standalone kernel axiom probe printing dependencies for all `36` declarations.
- `CLAIM_MAP.tsv`: claim-by-claim map from paper sections to Lean declarations and scope classes.
- `AUDIT.md`: verified kernel dependency report for all `36` declarations (standard axioms `propext`, `Classical.choice`, `Quot.sound` only).
- `FROZEN_STATEMENTS_SHA256SUMS`: SHA-256 manifest of the frozen definition and challenge files.
- `scripts/check.sh` and `scripts/audit.py`: reproducible build, source scan, and kernel dependency audit.

## Building and Checking

From this `lean/` directory:

```bash
./scripts/check.sh --test
./scripts/check.sh
lake env lean PrintAxioms.lean
```

`./scripts/check.sh` verifies `FROZEN_STATEMENTS_SHA256SUMS` against the three definition files and `../comparator/Challenge.lean`, scans all Lean sources for forbidden constructs, runs `lake --no-cache build`, and verifies that `AUDIT.md` matches Lean's live `#print axioms` output for all `36` mapped declarations. Expected final lines on success:

```text
Audited 36 distinct declarations across 36 mapped rows (0 unmapped).
PASS AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```
