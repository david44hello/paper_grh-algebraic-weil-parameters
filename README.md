# Generalized Riemann Hypothesis Proven for Algebraic Weil Parameters over Every Number Field

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))

**Preprint (v4, 13 pages):** [grh_algebraic_weil_parameters_v4.pdf](paper/grh_algebraic_weil_parameters_v4.pdf) · [grh_algebraic_weil_parameters_v4.tex](paper/grh_algebraic_weil_parameters_v4.tex)
**Zenodo DOI (latest):** https://doi.org/10.5281/zenodo.25473551 (v4: https://doi.org/10.5281/zenodo.25522326 ; v3: https://doi.org/10.5281/zenodo.25491849 ; v2: https://doi.org/10.5281/zenodo.25479827 ; v1: https://doi.org/10.5281/zenodo.25473552 )
**Hexagon preprint:** https://hexagonmath.org/2612.05362
**MathPreprints master record:** https://mathpreprints.org/RETWC.AVXEY
**Timestamp proofs:** [`timestamps/`](https://github.com/david44hello/paper_grh-algebraic-weil-parameters/tree/main/timestamps)

## Abstract

Brauer induction continues unitarized Artin–Hecke $`L`$-functions $`\Lambda_F(s, \rho \otimes \psi)`$ only as quotients of abelian factors, so denominator zeros on $`\Re s = 1/2`$ might still produce poles. Over every number field $`F`$, we resolve this cancellation problem. If $`r`$ is an irreducible algebraic Weil parameter whose unitary normalization $`R`$ is nontrivial, we prove that $`\Lambda_F(s, R)`$ is entire of order at most one and has every zero on $`\Re s = 1/2`$. For any pure semisimple parameter $`r`$ with normalized form $`R`$ and invariant dimension $`e = \dim R^{W_F}`$, we get the same conclusion once we divide $`\Lambda_F(s, R)`$ by $`\Lambda_F(s, 1)^e`$, with arbitrary finite-image twists and all ramified and infinite local factors included. We construct a single compact model $`H`$ (with subgroup $`H_K`$ over $`K`$) that couples ordered complex multiplication character lines with finite Frobenius labels. From this model, we derive the band inequalities in von Liechtenstein's prime-power criterion and rule out poles on $`\Re s = 1/2`$ via a one-sided prime-sum bound. Our theorem transfers to all pure potentially abelian cohomology, which covers products of smooth diagonal hypersurfaces and abelian varieties with potential complex multiplication, while general nonalgebraic Hecke characters lie outside our theorem.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_grh-algebraic-weil-parameters/tree/v4/lean (checked with `lake comparator` using `nanoda` 0.4.32). 26 of 36 checked statements are proved unconditionally (25 supporting results across Sections 2–4 and one model-consistency witness), and 10 are conditional versions of the four main results and two geometric applications (Theorem 1.1 and its original-product zeros, Proposition 2.1 and its dependent CM marking application, Theorem 2.2 and Condition C_*, Section 3.4 irreducible constituent entireness and GRH, Theorem 4.1, Section 4.1 CM and diagonal hypersurface products, and Section 4.2 Fermat septic orbit), proved from cited results, standard facts, and parts of this paper's own arguments (including constructing the common character model and CM marking, deriving the short-band cost and signed prime-sum estimates, identifying local factors and the initial Abel–Laplace transform identity, supplying the growth estimates, and establishing the geometric and cohomological identifications) passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). The arithmetic and geometric realizations of the main results are not formalized in Lean.

See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem cross-references.

## Rights

- **Manuscript (`paper/`):** Copyright (C) Dave Goel 2026–present. All rights reserved.
- **Lean 4 formalization companion and comparator configuration (`lean/`, `comparator/`):** Copyright (C) Dave Goel 2026–present. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_grh-algebraic-weil-parameters/tree/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_grh-algebraic-weil-parameters/tree/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-21 06:09:53 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981036** (`2026-12-21 07:02:44 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_grh-algebraic-weil-parameters/tree/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_grh-algebraic-weil-parameters/tree/main/timestamps/v2/SHA256SUMS.txt) (29 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-21 08:59:41 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981049** (`2026-12-21 09:44:32 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_grh-algebraic-weil-parameters/tree/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_grh-algebraic-weil-parameters/tree/main/timestamps/v3/SHA256SUMS.txt) (29 files: PDF, TeX source, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-21 23:48:53 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981112** (`2026-12-21 23:57:20 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_grh-algebraic-weil-parameters/tree/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_grh-algebraic-weil-parameters/tree/main/timestamps/v4/SHA256SUMS.txt) (25 files: PDF, TeX source, source archive, supplemental files) | RFC 3161 (DigiCert): `2026-12-22 10:28:25 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981161** (`2026-12-22 10:46:52 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
