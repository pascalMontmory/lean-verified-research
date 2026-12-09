# TACM : trois extensions avec preuves Lean

[English](prng-research-extensions.en.md) · [Catalogue PRNG](prng-tacm.md) · [Portée de TACM](tacm-coverage.md) · [Vérification](../verification/latest.json)

**27 nouvelles déclarations, 3 modules, 9 décembre 2026.** Ces travaux prolongent
le projet de diagnostic des PRNG par leurs effets sur des estimateurs Monte-Carlo.
Ils apportent des contre-exemples exacts et un certificat d'amélioration sous
hypothèses explicites. Ils ne démontrent pas la supériorité d'un moteur existant.

**English abstract.** We formalize three finite-law results motivated by
workload-based PRNG diagnostics: exact independent pair laws at every odd lag
can coexist with non-decaying Monte Carlo MSE; lower MSE on each of two benchmark
functions need not imply lower MSE on their sum; and a bijective output mixer can
remove a coarse Pearson discrepancy while preserving full-state total variation.
A sufficient second-moment matrix certificate, including a conservative bound
version, guarantees improvement for every real linear combination of two
workload errors. All statements are checked by Lean. The underlying matrix and
probability principles are classical; no claim of worldwide priority is made.

| Question | Résultat exact | Usage proposé dans TACM |
| --- | --- | --- |
| Plusieurs décalages satisfaisants suffisent-ils ? | Tous les décalages impairs peuvent avoir la loi de deux bits indépendants, avec une MSE constante de 1/8. | Ajouter des décalages de parités différentes et vérifier l'erreur des estimateurs sur plusieurs horizons. |
| Améliorer chaque fonction test améliore-t-il leurs combinaisons ? | Deux MSE passent de 1 à 9/16, mais celle de leur somme passe de 2 à 9/4. | Examiner les moments croisés et certifier une matrice de différences de MSE. |
| Un histogramme amélioré prouve-t-il une meilleure uniformité globale ? | Le Pearson normalisé de deux classes passe de 1 à 0, tandis que la distance TV sur les quatre sorties reste 1/2. | Séparer le diagnostic sur les classes de la qualité de la loi complète. |

Les recommandations de protocole sont des applications de ces résultats. Aucun
théorème ne garantit qu'une batterie finie de diagnostics détecte tous les défauts.

![Illustration analytique des trois résultats](figures/prng-research-extensions.svg)

[Figure PDF](figures/prng-research-extensions.pdf). Ces courbes illustrent les
formules exactes ci-dessous ; elles ne représentent pas des mesures de performance.
Le [script de rendu](../tools/prng_research_figure.py) se lance avec
`python3 tools/prng_research_figure.py` et Matplotlib (rendu initial : 3.6.3).
Le panneau central utilise $a=\cos\theta$, $b=\sin\theta$ ; à 45°, il représente la
somme normalisée, dont la MSE vaut $9/8$ au lieu de $1$.

## 1. Décalages impairs parfaits, variance qui ne décroît pas

On tire une seule fois deux bits indépendants équitables $A$ et $B$, puis on
produit la suite $A, B, A, B, \ldots$. L'espace des seeds est exactement $\{0,1,2,3\}$,
muni de la loi uniforme. Chaque sortie est équitable. Pour tout instant $t$ et
tout décalage impair $\ell$, la loi de $(X_t,X_{t+\ell})$ est exactement la loi produit.

Pour un horizon $N = 2m$, avec $m > 0$, la moyenne est $(A+B)/2$. Ainsi :

```math
\mathbb E[\bar X_{2m}]=\frac12,\qquad
\operatorname{MSE}(\bar X_{2m};1/2)
=\operatorname{Var}(\bar X_{2m})=\frac18
=m\,\frac{1}{4(2m)}.
```

Le dernier terme compare à la référence IID de variance $1/(4N)$. Le facteur
d'inflation est $m$. La preuve couvre tous les entiers positifs $m$, et pas
seulement une liste d'horizons simulés. Le décalage 2 expose la copie exacte
$X_{t+2}=X_t$.

**Preuves :** [LagBlindSpot.lean](../lean/PRNG/LagBlindSpot.lean), notamment
`every_odd_lag_pair_exact`, `lag_two_copy`, `mse_exact` et
`iid_variance_inflation`.

**Limite essentielle :** il s'agit des lois de paires sur le tirage aléatoire du
seed à instants fixés. Il n'est pas affirmé que chaque longue trajectoire de ce
générateur réussirait un test sériel empirique. L'exemple ne vérifie pas
l'indépendance à tous les décalages et ne contredit aucun résultat fondé sur cette
hypothèse plus forte. Il n'identifie aucun défaut de Montmory ou de Threefry.

## 2. Certifier les combinaisons de fonctions

Soient $e_{0}$ et $e_{1}$ les erreurs de deux estimateurs, définies sur une loi finie de
seeds $\mu$. L'erreur quadratique d'une combinaison est :

```math
R(a,b)=\mathbb E_\mu[(ae_0+be_1)^2]
=a^2\mathbb E[e_0^2]+2ab\mathbb E[e_0e_1]+b^2\mathbb E[e_1^2].
```

Pour comparer une version ancienne et une version nouvelle, on pose :

```math
A=\mathbb E[e_{0,\mathrm{old}}^2]-\mathbb E[e_{0,\mathrm{new}}^2],\quad
B=\mathbb E[e_{0,\mathrm{old}}e_{1,\mathrm{old}}]
  -\mathbb E[e_{0,\mathrm{new}}e_{1,\mathrm{new}}],\quad
C=\mathbb E[e_{1,\mathrm{old}}^2]-\mathbb E[e_{1,\mathrm{new}}^2].
```

Le certificat formalisé est :

```math
A\ge0,\quad C\ge0,\quad AC-B^2\ge0
\quad\Longrightarrow\quad
R_{\mathrm{new}}(a,b)\le R_{\mathrm{old}}(a,b)
\quad\text{pour tous }a,b\in\mathbb R.
```

Ce sont des **moments d'erreurs non centrées** : le biais est inclus. Aucune
normalité, indépendance entre fonctions ou absence de biais n'est supposée.
L'interprétation en combinaisons de fonctions requiert que leurs estimateurs
se combinent linéairement, comme une moyenne Monte-Carlo sur le même flux.

Une version robuste suffit lorsque des bornes valides sont disponibles :
$0\le\underline A\le A$, $0\le\underline C\le C$, $\vert B\vert \le\overline B$ et
$\overline B^2\le\underline A\,\underline C$. La construction de telles bornes simultanées à
partir d'observations n'est pas démontrée ici. Substituer des moments empiriques
aux vrais moments ne donne pas automatiquement un certificat statistique.

### Pourquoi les résultats séparés ne suffisent pas

Soient $U,V$ deux signes indépendants uniformes dans $\{-1,+1\}$. On compare les
erreurs anciennes $(U,V)$ aux erreurs nouvelles $(3U/4,3U/4)$. Elles sont toutes
sans biais, mais les nouvelles erreurs sont identiques :

```math
R_{\mathrm{old}}(a,b)=a^2+b^2,\qquad
R_{\mathrm{new}}(a,b)=\frac9{16}(a+b)^2.
```

| Fonction évaluée | MSE ancienne | MSE nouvelle |
| --- | ---: | ---: |
| Première fonction | 1 | 9/16 |
| Deuxième fonction | 1 | 9/16 |
| Somme des deux fonctions | 2 | 9/4 |

**Preuves :** [BenchmarkSpan.lean](../lean/PRNG/BenchmarkSpan.lean), notamment
`all_combinations_improve`, `robust_quadratic_certificate`,
`both_benchmarks_improve`, `sum_workload_worsens` et `all_errors_unbiased`.

Il s'agit d'un contre-exemple sur des erreurs d'estimateurs. Aucun moteur PRNG
réel n'est présenté comme réalisant cette transformation. Le résultat positif
garantit seulement le sous-espace engendré par les deux erreurs choisies ; il ne
garantit pas tous les intégrands, toutes les tailles d'échantillon ou tous les
modèles de seed.

## 3. Améliorer un histogramme sans améliorer la loi complète

Pour une permutation $\pi$ d'un espace fini, Lean vérifie :

```math
\operatorname{TV}(\pi_*\mu,\pi_*\nu)=\operatorname{TV}(\mu,\nu).
```

En particulier, une permutation conserve la loi uniforme $u$, donc
$\operatorname{TV}(\pi_*\mu,u)=\operatorname{TV}(\mu,u)$. Une transformation bijective fixe peut déplacer un défaut
marginal entre les valeurs ; elle ne réduit pas cette distance à l'uniformité.

Le témoin utilise la loi $(1/2,1/2,0,0)$ sur $\{0,1,2,3\}$, les deux classes
$\{0,1\}$ et $\{2,3\}$, puis la permutation qui échange $1$ et $2$ :

| Quantité | Avant | Après |
| --- | --- | --- |
| Loi complète | $(1/2,1/2,0,0)$ | $(1/2,0,1/2,0)$ |
| Loi des deux classes | $(1,0)$ | $(1/2,1/2)$ |
| Pearson normalisé des classes | 1 | 0 |
| TV à l'uniforme sur les quatre valeurs | 1/2 | 1/2 |

Ici « Pearson normalisé » désigne $\sum_i(p_i-q_i)^2/q_i$ sur des probabilités exactes.
Ce n'est ni une p-valeur ni une conclusion d'un test d'échantillon.

**Preuves :** [HistogramCamouflage.lean](../lean/PRNG/HistogramCamouflage.lean),
notamment `distance_uniform_invariant`, `coarse_law_becomes_uniform`,
`full_distance_stays_half` et `coarse_pearson_before_after`.

La conclusion porte sur une bijection fixe de la sortie complète. Elle ne
s'étend pas sans argument à une transformation utilisant de nouveaux bits
aléatoires, un état supplémentaire ou plusieurs sorties. Elle ne dit pas non
plus que les mélangeurs bijectifs sont inutiles pour d'autres critères.

## Apport, sources et statut scientifique

Ces trois modules ont été développés dans cette archive le 9 décembre 2026.
Le projet de publication retrouvé dans `FondamentalWork/Math/PRNG` étudie les
variances d'estimateurs répliqués conditionnées par seed et leur calibration.
L'[index de provenance](../provenance/prng-tacm-sources.json) identifie le fichier
LaTeX consolidé par son empreinte. Les nouvelles preuves ne certifient pas
l'ensemble de ce manuscrit, sa calibration asymptotique ou ses expériences.

L'apport à ce projet est un ensemble de témoins formels reproductibles et un
critère positif de comparaison qui tient compte des erreurs croisées. Une
priorité scientifique mondiale n'est pas établie. Les composants suivants sont
classiques :

- Les formes quadratiques et l'ordre des matrices semi-définies positives :
  Boyd et Vandenberghe, *Convex Optimization* (2004),
  [ouvrage des auteurs](https://web.stanford.edu/~boyd/cvxbook/).
- L'invariance de la variation totale sous transformations bijectives :
  Devroye et Lugosi, *Combinatorial Methods in Density Estimation* (2001),
  chapitre 5, [ouvrage et sommaire](https://luc.devroye.org/webbooktable.html).
- Les tests de lois jointes de sorties successives ont une littérature établie :
  L'Ecuyer, Simard et Wegenkittl, *Sparse Serial Tests of Uniformity for Random
  Number Generators* (2002),
  [article](https://www.iro.umontreal.ca/~lecuyer/myftp/papers/serial.pdf).
- L'évaluation de PRNG par des simulations Monte-Carlo a des antécédents :
  P. D. Coddington, *Analysis of Random Number Generators Using Monte Carlo
  Simulation* (1993), [version révisée](https://arxiv.org/abs/cond-mat/9309017v2).

Ces références situent les outils ; elles n'attribuent pas aux auteurs cités les
témoins spécifiques de cette archive ni leur validation. L'examen bibliographique
n'est pas exhaustif. Les 27 déclarations comprennent des identités et des lemmes
auxiliaires ; elles ne représentent pas 27 découvertes indépendantes.

## Vérification et horodatage

Les modules font partie de la reconstruction complète par
`python3 scripts/verify.py`. Le catalogue expose chaque déclaration, et
`lean/Audit.lean` demande ses dépendances axiomatiques. Le
[reçu](../verification/latest.json) et les [rapports](../verification/axioms.txt)
identifient la version contrôlée.

Ces nouvelles sources ne sont couvertes par aucun des anciens reçus
Securaw/OpenTimestamps/Bitcoin conservés dans le dépôt. Leur date de publication
ne doit pas être confondue avec un horodatage Bitcoin ou une preuve de priorité.
