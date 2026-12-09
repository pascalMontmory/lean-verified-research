# Séries arithmétiques et identités de Farey

[Accueil](../README.fr.md) · [English overview](../README.md) · [Vérification](../verification/latest.json)

30 théorèmes. Les formules, domaines et hypothèses exacts figurent dans les déclarations Lean liées ci-dessous.

Les descriptions de portée sont des aides de lecture. Le contrôle Lean porte sur le type exact de chaque théorème. Les numéros d’équations renvoient à leur contexte scientifique, sans certifier intégralement les publications sources.

Ce dossier vérifie la convergence et des bornes de restes de séries de premiers jumeaux, des identités arithmétiques, des bornes Collatz/Farey et des obstructions de projection. Il ne démontre ni RH, ni Hardy–Littlewood, ni l’infinitude des premiers jumeaux, ni la convergence globale de Collatz, ni une accélération cryptanalytique.

Les nouvelles preuves sur les applications accélérées de Collatz, les changements
de borne et la mémoire des trajectoires figurent dans le
[catalogue Collatz–Montmory](collatz-montmory.md). Leur
[portée détaillée](collatz-montmory-scope.md) distingue ces résultats des grandes
bornes de temps encore conditionnelles dans les notes historiques.

## Série des nombres premiers jumeaux

On note $\mathcal T=\{p\in\mathbb N:p\text{ et }p+2\text{ premiers}\}$.
La série formalisée est :

$$
M=\sum_{p\in\mathcal T}\frac1{p(p+2)}.
$$

Elle converge. Pour la somme partielle sur $p\le N$, le reste vérifie :

$$
0\le M-\sum_{\substack{p\in\mathcal T\\p\le N}}\frac1{p(p+2)}
\le\frac1{N+1}.
$$

[Lean : summable_term](../lean/Montmory/Basic.lean#L51) ·
[Lean : remainder_nonneg](../lean/Montmory/Basic.lean#L60) ·
[Lean : remainder_le](../lean/Montmory/Basic.lean#L97).

### Décomposition et développement convergent

Pour $x\ne0,-2$ :

$$
\frac1{x(x+2)}=\frac12\left(\frac1x-\frac1{x+2}\right).
$$

En posant $T(q)=\sum_{p\in\mathcal T}p^{-q}$, Lean justifie l'échange
des sommes par convergence absolue et obtient :

$$
M=\sum_{k=0}^{\infty}(-2)^kT(k+2).
$$

[Lean : reciprocal_product_identity](../lean/Montmory/Basic.lean#L38) ·
[Lean : summable_expansion_abs](../lean/Montmory/Series.lean#L56) ·
[Lean : M_eq_Tnat_expansion](../lean/Montmory/Series.lean#L111).

### Identités de Farey

Pour des entiers vérifiant $rq-pt=1$ :

$$
p(rs-tk)+r(qk-ps)=k,\qquad
q(rs-tk)+t(qk-ps)=s.
$$

Si $p,r\ge0$ et les deux coefficients entre parenthèses sont au moins $1$,
la première identité donne $p+r\le k$ ; la borne du dénominateur possède
les hypothèses analogues $q,t\ge0$.
[Lean : numerator_identity](../lean/Montmory/CollatzFarey.lean#L13) ·
[Lean : denominator_identity](../lean/Montmory/CollatzFarey.lean#L19) ·
[Lean : numerator_bound](../lean/Montmory/CollatzFarey.lean#L25) ·
[Lean : denominator_bound](../lean/Montmory/CollatzFarey.lean#L33).

La convergence de $M$ et ces identités ne démontrent ni l'hypothèse de
Riemann, ni l'infinitude des nombres premiers jumeaux, ni la conjecture d'Andrica.

## Catalogue exhaustif des preuves

Les formules ci-dessus donnent une lecture mathématique des résultats principaux. Le catalogue conserve les **30 déclarations**, leurs hypothèses exactes, leurs références et leurs limites. Il comprend aussi les lemmes intermédiaires et les contre-exemples. La notation de cette page ne remplace pas le type Lean.

<details>
<summary>Ouvrir les 30 déclarations et leurs sources Lean</summary>

## Basic

[Source intégrale](../lean/Montmory/Basic.lean)

- [`Montmory.M_nonneg`](../lean/Montmory/Basic.lean#L55)
- [`Montmory.finite_tail_bound`](../lean/Montmory/Basic.lean#L84)
- [`Montmory.kernel_hasSum`](../lean/Montmory/Basic.lean#L104)
- [`Montmory.partial_le_M`](../lean/Montmory/Basic.lean#L57)
- [`Montmory.reciprocal_product_identity`](../lean/Montmory/Basic.lean#L38)
- [`Montmory.remainder_eq_tail`](../lean/Montmory/Basic.lean#L63)
- [`Montmory.remainder_le`](../lean/Montmory/Basic.lean#L97)
- [`Montmory.remainder_nonneg`](../lean/Montmory/Basic.lean#L60)
- [`Montmory.summable_term`](../lean/Montmory/Basic.lean#L51)
- [`Montmory.term_le_pseries`](../lean/Montmory/Basic.lean#L42)
- [`Montmory.term_le_telescoping`](../lean/Montmory/Basic.lean#L70)
- [`Montmory.term_nonneg`](../lean/Montmory/Basic.lean#L34)

## CollatzFarey

[Source intégrale](../lean/Montmory/CollatzFarey.lean)

- [`CollatzFarey.denominator_bound`](../lean/Montmory/CollatzFarey.lean#L33)
- [`CollatzFarey.denominator_identity`](../lean/Montmory/CollatzFarey.lean#L19)
- [`CollatzFarey.numerator_bound`](../lean/Montmory/CollatzFarey.lean#L25)
- [`CollatzFarey.numerator_identity`](../lean/Montmory/CollatzFarey.lean#L13)
- [`CollatzFarey.selected_interval_bound`](../lean/Montmory/CollatzFarey.lean#L41)

## ProjectionArithmetic

[Source intégrale](../lean/Montmory/ProjectionArithmetic.lean)

- [`ProjectionArithmetic.bezout_projection_zero`](../lean/Montmory/ProjectionArithmetic.lean#L12)
- [`ProjectionArithmetic.doubling_invariant`](../lean/Montmory/ProjectionArithmetic.lean#L22)
- [`ProjectionArithmetic.final_interval_unique`](../lean/Montmory/ProjectionArithmetic.lean#L29)

## Series

[Source intégrale](../lean/Montmory/Series.lean)

- [`Montmory.Fnat_one_eq_M`](../lean/Montmory/Series.lean#L13)
- [`Montmory.M_eq_Tnat_expansion`](../lean/Montmory/Series.lean#L111)
- [`Montmory.expansionTerm_abs_le`](../lean/Montmory/Series.lean#L38)
- [`Montmory.expansionTerm_hasSum`](../lean/Montmory/Series.lean#L28)
- [`Montmory.expansion_column_sum`](../lean/Montmory/Series.lean#L88)
- [`Montmory.summable_Tnat_expansion_abs`](../lean/Montmory/Series.lean#L97)
- [`Montmory.summable_Tnat_terms`](../lean/Montmory/Series.lean#L76)
- [`Montmory.summable_expansion`](../lean/Montmory/Series.lean#L72)
- [`Montmory.summable_expansion_abs`](../lean/Montmory/Series.lean#L56)
- [`Montmory.twinPrime_three_le`](../lean/Montmory/Series.lean#L19)

</details>
