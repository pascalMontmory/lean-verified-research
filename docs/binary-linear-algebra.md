# Algèbre binaire exacte

[Accueil](../README.fr.md) · [English overview](../README.md) · [Vérification](../verification/latest.json)

9 théorèmes. Les formules, domaines et hypothèses exacts figurent dans les déclarations Lean liées ci-dessous.

Les descriptions de portée sont des aides de lecture. Le contrôle Lean porte sur le type exact de chaque théorème. Les numéros d’équations renvoient à leur contexte scientifique, sans certifier intégralement les publications sources.

## Calcul binaire exact

### XOR et addition dans le corps à deux éléments

Avec l'encodage $\iota:\{\mathrm{false},\mathrm{true}\}\to\mathbb F_2$ :

$$
\iota(a\mathbin{\mathrm{xor}}b)=\iota(a)+\iota(b).
$$

La réduction d'une liste $x_1,\ldots,x_n$ depuis un accumulateur $a$ vérifie :

$$
\iota\!\left(\operatorname{reduce}(x_1,\ldots,x_n;a)\right)
=\iota(a)+\sum_{j=1}^n\iota(x_j).
$$

Les additions de cette formule sont dans $\mathbb F_2$.
[Lean : encode_xor](../lean/Exact.lean#L10) · [Lean : reduce_correct](../lean/Exact.lean#L19).

### Découpage et remplissage

Pour deux listes $X,Y$ de mots de 32 bits :

$$
\operatorname{accumulate}(X\mathbin{+\!+}Y,a)
=\operatorname{accumulate}\bigl(Y,\operatorname{accumulate}(X,a)\bigr).
$$

Le résultat est exact bit par bit. Un élément de remplissage nul ne change
pas l'accumulateur ; deux occurrences identiques s'annulent dans une réduction XOR.
[Lean : packed_partition_exact](../lean/Exact.lean#L78) · [Lean : padding_row_unchanged](../lean/Exact.lean#L67) ·
[Lean : duplicate_cancels](../lean/Exact.lean#L37).

## Catalogue exhaustif des preuves

Les formules ci-dessus donnent une lecture mathématique des résultats principaux. Le catalogue conserve les **9 déclarations**, leurs hypothèses exactes, leurs références et leurs limites. Il comprend aussi les lemmes intermédiaires et les contre-exemples. La notation de cette page ne remplace pas le type Lean.

<details>
<summary>Ouvrir les 9 déclarations et leurs sources Lean</summary>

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

</details>
