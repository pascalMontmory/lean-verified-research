# Séries arithmétiques et identités de Farey

[Accueil](../../README.fr.md) · [English overview](../../README.md) · [Vérification](../../verification/latest.json)

30 théorèmes. Les formules, domaines et hypothèses exacts figurent dans les déclarations Lean liées ci-dessous.

Les descriptions de portée sont des aides de lecture. Le contrôle Lean porte sur le type exact de chaque théorème. Les numéros d’équations renvoient à leur contexte scientifique, sans certifier intégralement les publications sources.

Ce dossier vérifie la convergence et des bornes de restes de séries de premiers jumeaux, des identités arithmétiques, des bornes Collatz/Farey et des obstructions de projection. Il ne démontre ni RH, ni Hardy–Littlewood, ni l’infinitude des premiers jumeaux, ni la convergence globale de Collatz, ni une accélération cryptanalytique.

Les nouvelles preuves sur les applications accélérées de Collatz, les changements
de borne et la mémoire des trajectoires figurent dans le
[catalogue Collatz–Montmory](../../docs/collatz-montmory.md). Leur
[portée détaillée](../../docs/collatz-montmory-scope.md) distingue ces résultats des grandes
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

[Lean : summable_term](Basic.md) ·
[Lean : remainder_nonneg](Basic.md) ·
[Lean : remainder_le](Basic.md).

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

[Lean : reciprocal_product_identity](Basic.md) ·
[Lean : summable_expansion_abs](Series.md) ·
[Lean : M_eq_Tnat_expansion](Series.md).

### Identités de Farey

Pour des entiers vérifiant $rq-pt=1$ :

$$
p(rs-tk)+r(qk-ps)=k,\qquad
q(rs-tk)+t(qk-ps)=s.
$$

Si $p,r\ge0$ et les deux coefficients entre parenthèses sont au moins $1$,
la première identité donne $p+r\le k$ ; la borne du dénominateur possède
les hypothèses analogues $q,t\ge0$.
[Lean : numerator_identity](CollatzFarey.md) ·
[Lean : denominator_identity](CollatzFarey.md) ·
[Lean : numerator_bound](CollatzFarey.md) ·
[Lean : denominator_bound](CollatzFarey.md).

La convergence de $M$ et ces identités ne démontrent ni l'hypothèse de
Riemann, ni l'infinitude des nombres premiers jumeaux, ni la conjecture d'Andrica.

## Lecture complète sans ouvrir les fichiers Lean

**30 déclarations dans 4 modules.** Chaque lien Markdown contient les énoncés et les preuves intégrales, avec la même empreinte que la source contrôlée.

| Module | Déclarations | Lecture Markdown | Source compilée |
| --- | ---: | --- | --- |
| Basic | 12 | [Basic.md](Basic.md) | [Basic.lean](Basic.lean) |
| CollatzFarey | 5 | [CollatzFarey.md](CollatzFarey.md) | [CollatzFarey.lean](CollatzFarey.lean) |
| ProjectionArithmetic | 3 | [ProjectionArithmetic.md](ProjectionArithmetic.md) | [ProjectionArithmetic.lean](ProjectionArithmetic.lean) |
| Series | 10 | [Series.md](Series.md) | [Series.lean](Series.lean) |
