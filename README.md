# Generalized Riemann Hypothesis Proven for Algebraic Weil Parameters over Every Number Field

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v2` (December 21, 2026 — Zenodo draft reserved 2026-12-21, 08:44 UTC; adds Lean 4 formalization, mathematics unchanged since `v1`; first version December 21, 2026)  
**Preprint:** [Zenodo (`v2`): 10.5281/zenodo.25479827](https://doi.org/10.5281/zenodo.25479827) · [Latest version (Zenodo): 10.5281/zenodo.25473551](https://doi.org/10.5281/zenodo.25473551)  
**GitHub release tag:** [`v2`](https://github.com/david44hello/paper_grh-algebraic-weil-parameters/tree/v2) · **Cryptographic timestamp proofs:** [`timestamps/` on `main`](https://github.com/david44hello/paper_grh-algebraic-weil-parameters/tree/main/timestamps)

[Read the `v2` paper](paper/grh_algebraic_weil_parameters_v2.pdf) · [`v2` LaTeX source](paper/grh_algebraic_weil_parameters_v2.tex)

## Abstract

For every number field we prove that the completed L-function of an irreducible algebraic Weil parameter, in unitary normalization and nontrivial after that normalization, is entire of order at most one and has all its zeros on the critical line. For pure semisimple parameters we remove exactly the completed zeta factors of the normalized invariants. We include arbitrary finite-image twists of algebraic Hecke characters and all ramified and infinite factors. We prove the simultaneous complex multiplication inequalities in von Liechtenstein's conditional theorem by projecting a marked real multiplication construction onto ordered character lines. A one-sided estimate on the resulting genuine representation excludes poles on the critical line. The result applies to pure potentially abelian geometric representations via their Weil parameters, including arbitrary products of smooth diagonal hypersurfaces and abelian varieties with potential complex multiplication. General nonalgebraic Hecke characters are outside the assertion. These results are verified in Lean.

## Lean 4 Verification Scope

These results are verified in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) given the stated hypotheses, checked with `lake comparator` using `nanoda 0.4.32` ([`lean/`](https://github.com/david44hello/paper_grh-algebraic-weil-parameters/tree/v2/lean), `36` compared statements):
- **26 of 36** checked statements are proved unconditionally (25 supporting results across Sections 2–4 on CM polarization, centralizer dimension, monomial projection, Haar pushforward, band subdivision, local Euler/Gamma units, Abel–Laplace pole exclusion, Jensen–Poisson order, potentially abelian closure, diagonal hypersurface trace counts, and Fermat septic jumps and non-decomposability, plus one model-consistency witness).
- **10 of 36** checked statements (Theorem 1.1 and its original-product zeros, Proposition 2.1 and its dependent CM marking application, Theorem 2.2 and Condition C*, Section 3.4 irreducible constituent entireness and GRH, Theorem 4.1, Section 4.1 CM and diagonal hypersurface products, and Section 4.2 Fermat septic orbit) are proved from explicit arithmetic, analytic, and geometric hypotheses (marked real multiplication construction, ordered CM realization, short-profile and signed estimates, primitive local-factor and functional-equation data, Abel–Laplace transform prerequisites, Brauer and growth bounds, Dedekind zeta ERH, and geometric correspondence and comparison data) passed as theorem inputs rather than custom Lean axioms.

See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem cross-references.

## Contents

- `paper/grh_algebraic_weil_parameters_v2.pdf` — Preprint PDF (`v2`, 9 pages; MD5 `04409ef983cd2b3aa08bb1c1992becb4`)
- `paper/grh_algebraic_weil_parameters_v2.tex` — Complete standalone LaTeX source (`v2`; MD5 `7a23b5e958f860474f5ac08cc1521917`)
- `lean/` — Lean 4 (`v4.35.0`) formalization (`36` compared statements: `26` unconditional + `10` from explicit theorem inputs)
- `comparator/` — Sandboxed `lake comparator` challenge (`Challenge.lean`), configuration (`comparator.json`), and guide (`nanoda 0.4.32`)
- `SHA256SUMS` — SHA-256 checksums for the `v2` release files (excluding `timestamps/`)

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–present. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–present. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-21 06:09:53 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981036** (`2026-12-21 07:02:44 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (29 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-21 08:59:41 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981049** (`2026-12-21 09:44:32 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
