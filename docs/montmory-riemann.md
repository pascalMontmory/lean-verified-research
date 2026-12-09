# Séries arithmétiques — dossier Montmory/Riemann

[Accueil](../README.fr.md) · [English overview](../README.md) · [Vérification](../verification/latest.json)

30 théorèmes. Les formules, domaines et hypothèses exacts figurent dans les déclarations Lean liées ci-dessous.

Les descriptions de portée sont des aides de lecture. Le contrôle Lean porte sur le type exact de chaque théorème. Les numéros d’équations renvoient à leur contexte scientifique, sans certifier intégralement les publications sources.

Ce dossier vérifie la convergence et des bornes de restes de séries de premiers jumeaux, des identités arithmétiques, des bornes Collatz/Farey et des obstructions de projection. Il ne démontre ni RH, ni Hardy–Littlewood, ni l’infinitude des premiers jumeaux, ni la convergence globale de Collatz, ni une accélération cryptanalytique.

Les nouvelles preuves sur les applications accélérées de Collatz, les changements
de borne et la mémoire des trajectoires figurent dans le
[catalogue Collatz–Montmory](collatz-montmory.md). Leur
[portée détaillée](collatz-montmory-scope.md) distingue ces résultats des grandes
bornes de temps encore conditionnelles dans les notes historiques.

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
