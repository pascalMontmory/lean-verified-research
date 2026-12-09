# Contributions ouvertes

[Accueil](../README.fr.md) · [English overview](../README.md) · [Vérification](../verification/latest.json)

1 théorèmes. Les formules, domaines et hypothèses exacts figurent dans les déclarations Lean liées ci-dessous.

Les descriptions de portée sont des aides de lecture. Le contrôle Lean porte sur le type exact de chaque théorème. Les numéros d’équations renvoient à leur contexte scientifique, sans certifier intégralement les publications sources.

## Identité de somme filtrée

Pour toute fonction $f:\mathbb N\to\mathbb N$ et tout entier $m\ge3$ :

$$
\sum_{\substack{2^{m-1}+1\le n<2^m\\2^{m-3}\mid n}}f(n)
=f(5\cdot2^{m-3})+f(6\cdot2^{m-3})+f(7\cdot2^{m-3}).
$$

Lean vérifie que le filtre sélectionne exactement ces trois arguments et
réduit la somme. La borne supérieure est stricte. Ce lemme de réindexation
ne constitue pas une résolution intégrale du problème d'Erdős auquel il se rattache.
[Lean : erdos1160_filtered_sum](../lean/OpenContributions/Erdos1160FilteredSum.lean#L19).

## Catalogue exhaustif des preuves

Les formules ci-dessus donnent une lecture mathématique des résultats principaux. Le catalogue conserve les **1 déclarations**, leurs hypothèses exactes, leurs références et leurs limites. Il comprend aussi les lemmes intermédiaires et les contre-exemples. La notation de cette page ne remplace pas le type Lean.

<details>
<summary>Ouvrir les 1 déclarations et leurs sources Lean</summary>

## Erdos1160FilteredSum

[Source intégrale](../lean/OpenContributions/Erdos1160FilteredSum.lean)

- [`OpenContributions.erdos1160_filtered_sum`](../lean/OpenContributions/Erdos1160FilteredSum.lean#L19)

For every f : Nat -> Nat and m >= 3, exact three-term evaluation of the filtered sum from reduction Erdos1160.erdos_1160.variants.sum.R1.H1.R2.H2.R1.H1. No estimate on group counts, no eventual inequality, no verification of the full reduction chain, no site acceptance. Candidate pending fresh common build and two independent reviews.

</details>
