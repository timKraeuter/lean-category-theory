# Lean Category Theory

Category-theory proofs in Lean 4, using mathlib.

## Setup

Install [elan](https://github.com/leanprover/elan#installation), the Lean
toolchain manager, and Git. From this directory, run:

```powershell
lake update
lake exe cache get
lake build
```

The toolchain and mathlib dependency are pinned to v4.36.0. Commit
`lake-manifest.json` to keep transitive dependencies reproducible.
The first setup downloads Lean and mathlib's compiled cache and can require
several gigabytes of disk space.

For interactive proofs, open this folder in VS Code with the
[Lean 4 extension](https://marketplace.visualstudio.com/items?itemName=leanprover.lean4).

## Proofs

- [Basic](LeanCategoryTheory/Basic.lean): composing a morphism with identity
  morphisms on either side leaves it unchanged.
- [Library entry point](LeanCategoryTheory.lean): imports the project's proofs.

Add new proof modules under `LeanCategoryTheory` and import them in
`LeanCategoryTheory.lean`.
