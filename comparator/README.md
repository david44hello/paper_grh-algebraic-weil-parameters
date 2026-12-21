# Comparator Verification Package

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).

This directory contains the challenge specification for independently verifying that the formal proofs in `../lean/` match all `36` locked theorem signatures and depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

- `Challenge.lean`: the frozen statement file containing all `36` theorem signatures with `sorry` stubs, sharing the exact `GrhAlgebraicWeil.Defs.*` imports with `../lean/GrhAlgebraicWeil/Paper/Statements.lean`.
- `comparator.json`: the manifest listing `challenge_module`, `solution_module`, all `36` `theorem_names`, the three `permitted_axioms`, and `"enable_nanoda": true`.
- `lakefile.toml`: matching Lake configuration for Lean `v4.35.0` / Mathlib `v4.35.0`.

## Verified Commands and Settings

Place `Challenge.lean`, `comparator.json`, and the `GrhAlgebraicWeil` sources in a comparator workspace with the Lean `v4.35.0` toolchain `bin/` on `PATH` (so bundled `nanoda_bin` and paranoid kernel checkers resolve), build `GrhAlgebraicWeil` and `Challenge`, and run:

1. **Standard mode (bundled `nanoda_bin` `0.4.19`, `"enable_nanoda": true` in `comparator.json`):**

   ```bash
   lake comparator --config comparator.json
   ```

2. **Paranoid mode (`7` kernel invocations across `6` implementations):**

   ```bash
   lake comparator --paranoid --config comparator.json
   ```

3. **Standalone `nanoda` `0.4.32` mode:** copy `comparator.json` to `comparator_nanoda0432.json` setting `"enable_nanoda": false` and `"external_kernels": {"nanoda": ["/path/to/nanoda/0.4.32/nanoda_bin"]}`, then run:

   ```bash
   lake comparator --config comparator_nanoda0432.json
   ```

Expected verdict in all three modes:

```text
Your solution is okay!
```
