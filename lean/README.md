<!-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -->
# Passive Quantum Memories from Good Quantum Locally Testable Codes (Lean 4.35.0)

Standalone, zero-custom-definition pure-Mathlib `v4.35.0` formalization of the core storage, spectral-perturbation, energy-confinement, decoder, and CSS-soundness theorems of *Good Quantum Locally Testable Codes Make Passive Memories That Survive Low-Temperature Noise and Weak Perturbations* ([Concept DOI `10.5281/zenodo.25348895`](https://doi.org/10.5281/zenodo.25348895)).

## Quick Verification

From this `lean/` directory (with Lean `v4.35.0` via `elan` and Mathlib `v4.35.0` fetched):

```bash
bash scripts/check.sh
```

This checks:
1. `sha256sum -c FROZEN_STATEMENTS_SHA256SUMS` (frozen statements, proof modules, claim map, axiom probe, and comparator config).
2. `python3 -B scripts/audit.py --scan` (zero forbidden constructs across all `.lean` files; sole intentional `sorry` in `RegistryChallenge.lean`).
3. `lake build PassiveMemory RegistrySolution RegistryChallenge` (cold compilation in `module` mode).
4. `python3 -B scripts/audit.py` (`lake env lean PrintAxioms.lean` confirming all 26 mapped declarations depend strictly on `[propext, Classical.choice, Quot.sound]`).

## Layout

- `RegistryChallenge.lean` — Zero-custom-definition pure-Mathlib target theorem `PassiveMemoryTarget.passive_quantum_memory_theorems` (sole intentional `sorry`).
- `RegistrySolution.lean` — Complete proof of `PassiveMemoryTarget.passive_quantum_memory_theorems` from `PassiveMemory`.
- `comparator.json` — Comparator specification (`definition_names: []`, `enable_nanoda: true`, standard axioms only).
- `PassiveMemory/` — Unconditional pure-Mathlib library (`Defs/` and `Proofs/` plus `Paper/Statements.lean`, 24 modules, zero external paper hypotheses).
- `CLAIM_MAP.tsv`, `PrintAxioms.lean`, `FROZEN_STATEMENTS_SHA256SUMS`, `formalization.yaml`, `WHAT_TO_READ.md`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
