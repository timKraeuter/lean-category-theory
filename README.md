# Lean Category Theory

Category-theory proofs in Lean 4, using mathlib. Just for fun!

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

GitHub Actions runs `lake build` on pushes and pull requests.

## Proofs

The [Basic module](LeanCategoryTheory/Basic.lean) contains:

- `compose_identities`: composing with identities on both sides changes nothing.
- `identity_unique_left`: a morphism acting as a left identity is the identity.
- `identity_unique_right`: a morphism acting as a right identity is the identity.
- `identity_unique_right2`: the same right-identity result proved using `calc`.
- `inverse_unique`: a left inverse and a right inverse of a morphism are equal.
- `inverse_of_composite`: the inverse of a composite is the composite of the
  inverses in reverse order.
- `initial_objects_iso`: constructs the unique isomorphism between two initial
  objects; its uniqueness follows from initiality.
- `terminal_objects_iso`: constructs the unique isomorphism between two terminal
  objects; its uniqueness follows from terminality.

The [library entry point](LeanCategoryTheory.lean) imports the project's proofs.

Add new proof modules under `LeanCategoryTheory` and import them in
`LeanCategoryTheory.lean`.
