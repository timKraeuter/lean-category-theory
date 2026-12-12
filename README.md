# Lean Category Theory

Category-theory proofs in Lean, using mathlib. Just for fun!

## Cheat sheet

The category theory cheat sheet is available as a
[PDF](docs/Category_theory_cheat_sheet.pdf), with its
[LaTeX source](docs/main.tex).

## Setup

Install [elan](https://github.com/leanprover/elan#installation), the Lean
toolchain manager, and Git. From this directory, run:

```powershell
lake update
lake exe cache get
lake build
```

For interactive proofs, open this folder in VS Code with the
[Lean 4 extension](https://marketplace.visualstudio.com/items?itemName=leanprover.lean4).

GitHub Actions runs `lake build` and audits proof axioms on pushes and pull
requests. The audit rejects unfinished proofs using `sorry` or `admit` and
axioms outside its standard allowlist.

## Proofs

The [Basic module](LeanCategoryTheory/Basic.lean) contains:

- `compose_identities`: composing with identities on both sides changes nothing.
- `mono_composition`: the composite of two monomorphisms is a monomorphism.
- `epi_composition`: the composite of two epimorphisms is an epimorphism.
- `iso_composition`: the composite of two isomorphisms is an isomorphism.
- `every_iso_is_mono`: every isomorphism is a monomorphism.
- `every_iso_is_epi`: every isomorphism is an epimorphism.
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

The [LimitsColimits module](LeanCategoryTheory/LimitsColimits.lean) contains:

- `products_iso`: constructs an isomorphism between two products of the same
  objects, using their universal properties.
- `products_commute`: constructs an isomorphism between products of `A` and `B`
  in opposite orders.
- `sums_iso`: constructs an isomorphism between two coproducts (sums) of the
  same objects, using their universal properties.

The module is also intended for pullback and pushout proofs.

The [library entry point](LeanCategoryTheory.lean) imports the project's proofs.

Add new proof modules under `LeanCategoryTheory` and import them in
`LeanCategoryTheory.lean`.
