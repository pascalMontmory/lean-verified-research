# Algèbre binaire exacte

[Accueil](../README.fr.md) · [English overview](../README.md) · [Vérification](../verification/latest.json)

9 théorèmes. Les formules, domaines et hypothèses exacts figurent dans les déclarations Lean liées ci-dessous.

Les descriptions de portée sont des aides de lecture. Le contrôle Lean porte sur le type exact de chaque théorème. Les numéros d’équations renvoient à leur contexte scientifique, sans certifier intégralement les publications sources.

## Exact

[Source intégrale](../lean/Exact.lean)

- [`Exact.bitplane_exact`](../lean/Exact.lean#L49)
- [`Exact.duplicate_cancels`](../lean/Exact.lean#L37)
- [`Exact.encode_xor`](../lean/Exact.lean#L10)
- [`Exact.packed_partition_exact`](../lean/Exact.lean#L78)
- [`Exact.padding_false`](../lean/Exact.lean#L33)
- [`Exact.padding_row_unchanged`](../lean/Exact.lean#L67)
- [`Exact.reduce_append`](../lean/Exact.lean#L27)
- [`Exact.reduce_correct`](../lean/Exact.lean#L19)
- [`Exact.sparse_row_correct`](../lean/Exact.lean#L60)

Exact XOR/bit-plane and sparse-row identities over F₂. No factoring algorithm, key recovery or cryptographic breakthrough.
