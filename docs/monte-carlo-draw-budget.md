# Nombre de simulations et gain certifié

[English](monte-carlo-draw-budget.en.md) · [Catalogue Lean](prng-tacm.md) · [Corrections](monte-carlo-controls.md) · [Reçu](../verification/latest.json)

Ces six modules contiennent **57 déclarations**. Ils relient une borne d'erreur
à un nombre entier de simulations, en tenant compte des dépendances et du coût.
Les outils mathématiques sont classiques. Leur formalisation dans ce projet
ne constitue pas une preuve d'originalité scientifique.

## 1. Ce que signifie « un tirage »

L'unité est une observation de l'estimateur : une trajectoire complète peut
consommer plusieurs nombres du PRNG. Le nombre d'observations, le nombre de
mots bruts générés et le temps de calcul sont trois quantités distinctes.

La loi jointe des observations est fournie explicitement. Les budgets et
coefficients sont fixés avant l'échantillon de production. Une estimation
empirique de variance, un arrêt choisi après observation ou un score de gap
ne satisfait pas automatiquement les hypothèses des théorèmes.

## 2. Borne exacte pour une moyenne dépendante

Pour une cible a et n > 0, Lean prouve l'identité finie :

```math
\mathbb E[(\bar X_n-a)^2]
=\frac1{n^2}\sum_i\sum_j\mathbb E[(X_i-a)(X_j-a)].
```

Si chaque somme de ligne est au plus A, alors l'erreur quadratique moyenne
(MSE) est au plus A/n. L'indépendance n'est pas requise. Avec des observations
sans biais, les termes croisés sont des covariances. Lorsque les termes hors
diagonale sont nuls et chaque MSE individuelle est au plus V, on retrouve V/n.

Notre correction Yᵢ = fᵢ − (ℓ/u)zᵢ donne aussi, sous les bornes de moments de
[CertifiedControl](../lean/PRNG/CertifiedControl.lean), la garantie :

```math
\operatorname{MSE}(\bar Y_n)
\le \frac{V-\ell^2/u+C}{n}.
```

Ici C majore chaque somme de termes croisés **après correction**. Le centrage
exact du contrôle conserve l'espérance ; les hypothèses de moments et de
covariance doivent porter sur la loi réelle retenue pour le modèle.

**Source :** [MeanSquareSampling](../lean/PRNG/MeanSquareSampling.lean).

## 3. Formule du budget entier

Si MSE ≤ A/n et si δ > 0 est la tolérance de MSE, le budget certifié est :

```math
n_\star(A,\delta)=\max\left(1,\left\lceil A/\delta\right\rceil\right).
```

Lean prouve la suffisance et la minimalité parmi les entiers positifs qui
satisfont **cette borne**. Il ne prouve pas que ce nombre est le minimum pour
l'erreur réelle, qui peut être bien inférieure à la borne. Pour A ≥ 0, le
surcoût d'arrondi est au plus une observation.

Pour conserver la même borne de précision A₀/N après passage à A₁ :

```math
M=\max\left(1,\left\lceil N\frac{A_1}{A_0}\right\rceil\right),
\qquad A_0>0,\ N>0.
```

Si A₁ ≤ A₀, Lean vérifie M ≤ N. L'économie est alors N − M. Pour des
réplications sans biais et non corrélées, avec V > 0 et un gain certifié G,
0 ≤ V − G ≤ V :

```math
M=\max\left(1,\left\lceil N(1-G/V)\right\rceil\right).
```

Le témoin exact V = 10, G = 9, N = 1000 donne M = 100 : 900 observations
économisées à borne de MSE égale. Ce sont des paramètres mathématiques,
pas un gain mesuré ou certifié pour un moteur de production.

Pour une garantie probabiliste, choisir δ = αε² donne
Pr(|moyenne − cible| ≥ ε) ≤ α par la borne de Chebyshev déjà formalisée.
Une tolérance de RMSE ε correspond simplement à δ = ε² ; elle ne signifie
pas à elle seule une probabilité d'échec de 5 %.

**Source :** [DrawBudget](../lean/PRNG/DrawBudget.lean).

## 4. Cas Markov : variance, dépendance et biais

La [borne géométrique existante](../lean/PRNG/VarianceBounds.lean) suppose
explicitement une identité de variance en somme pondérée de covariances,
des poids entre 0 et 1 et cₕ ≤ v r^(h+1), avec 0 ≤ r < 1. Elle fournit :

```math
A(v,r)=v\frac{1+r}{1-r},\qquad
\operatorname{Var}(\bar X_n)\le A(v,r)/n.
```

L'identité de variance et les bornes de covariance restent des prémisses sur
le processus considéré. Le module ne les déduit pas d'un gap calculé sur
quelques classes. Les bornes complètes par lignes de la section 2 fournissent
une autre voie, directement issue de la loi jointe finie.

Après une correction de gain marginal G, le budget compare
A₀ = A(V,r₀) à A₁ = A(V−G,r₁). Les deux taux doivent être justifiés pour
leurs observables respectives. S'ils sont égaux, le facteur de dépendance
s'annule dans le rapport. Sinon, il peut annuler le gain de variance.

| Exemple formel, N = 1000 | V avant | V après | r avant | r après | Budget M |
| --- | ---: | ---: | ---: | ---: | ---: |
| Même enveloppe de corrélation | 10 | 1 | 1/3 | 1/3 | 100 |
| Corrélation plus coûteuse | 10 | 1 | 1/3 | 9/10 | 950 |
| Gain marginal effacé | 10 | 1 | 1/3 | 19/20 | 1950 |

Ces trois résultats sont des calculs de budgets sous hypothèses ; ils ne
construisent pas trois générateurs réalisant ces paramètres.

Si le biais absolu est au plus B, Lean prouve qu'une enveloppe de variance
A/n conduit au budget n⋆(A,δ−B²), sous B² < δ. Aucune augmentation du budget
ne répare à elle seule l'absence de justification du biais.

**Source :** [MarkovDrawBudget](../lean/PRNG/MarkovDrawBudget.lean).

## 5. Calculer une transition au lieu de la simuler

Pour une loi d'état μ et un noyau conditionnel exact K, posons
g(x) = E[f(x,Y) | x]. La décomposition finie vérifiée est :

```math
\operatorname{MSE}(f)
=\operatorname{MSE}(g)+G,
\qquad
G=\mathbb E_\mu[\operatorname{Var}_{K(x)}(f(x,\cdot))]\ge0.
```

L'espérance est conservée et G donne exactement la variance retirée sur
une observation. Cela peut remplacer une simulation intérieure par une
intégration ou une somme finie. Le coût de cette opération doit être compté.
La formule de budget utilise des réplications non corrélées ; pour des
observations successives, il faut contrôler les covariances restantes.

**Source :** [ConditionalAveraging](../lean/PRNG/ConditionalAveraging.lean).

## 6. Contre-exemple à une économie déduite du seul gain marginal

Sur les quatre états 0, 1, 2, 3 de loi uniforme, Lean vérifie le noyau :

```math
K(i,j)=\frac1{40}+\frac9{10}\,\mathbf1_{j=3-i}.
```

Toutes ses entrées sont strictement positives. La loi uniforme est invariante
et les identités de balance détaillée sont vérifiées. L'observable
f = (2,0,0,−2) est remplacée par sa moyenne conditionnelle sur les classes
{0,1,2} et {3}, soit g = (2/3,2/3,2/3,−2).

| MSE pour la cible 0, espérances conservées | f | g |
| --- | ---: | ---: |
| Une observation | 2 | 4/3 |
| Moyenne de deux observations successives | 1/10 | 7/15 |

La baisse de variance marginale masque ici une augmentation de l'erreur de
la moyenne. Notre calcul de budget exige donc la covariance complète.
Ce témoin illustre un phénomène déjà étudié par Geyer ; aucune priorité
scientifique n'est revendiquée pour ce mécanisme ou pour ce témoin.

**Source :** [CoarseControlCounterexample](../lean/PRNG/CoarseControlCounterexample.lean).

## 7. Le gain doit couvrir le coût

Avec un coût initial c par observation, un surcoût h et une préparation de
coût S, la correction est moins coûteuse exactement lorsque :

```math
S+M(c+h)<Nc
\quad\Longleftrightarrow\quad
S+Mh<(N-M)c.
```

Une condition suffisante tient compte de l'arrondi en remplaçant M par
A/δ + 1. Pour les nombres bruts, il faut comparer N d₀ à Sᵣ + M d₁, où d₀
et d₁ sont les nombres de mots consommés par observation et Sᵣ ceux de la
préparation. La soustraction naturelle n'est utilisée que sous l'inégalité
garantissant une économie.

Ces résultats permettent d'accepter ou de refuser une optimisation avec
des paramètres certifiés. Ils ne modifient aucun moteur PRNG ni aucune API.
La correspondance entre le modèle probabiliste et les tirages, la correction des calculs flottants
et les coûts effectifs d'une implémentation demandent leur propre validation.

## Antériorités et statut

- Variables de contrôle et variance optimale : [Sandia, PyApprox](https://sandialabs.github.io/pyapprox/control_variate_analysis.html).
- Contrôles par martingales pour les processus de Markov : Henderson et Glynn,
  *Approximating Martingales for Variance Reduction in Markov Process Simulation*,
  2002, [notice et article des auteurs](https://web.stanford.edu/~glynn/papers/2002/HendersonG02.html).
- Conditionnement et dépendance : Geyer, *Conditioning in Markov Chain Monte Carlo*,
  1995, [résumé de l'éditeur](https://www.tandfonline.com/doi/abs/10.1080/10618600.1995.10474672).
- Une forme précise de conditionnement par le noyau de transition possède
  une garantie asymptotique sous réversibilité : McKeague et Wefelmeyer,
  *Markov chain Monte Carlo and Rao–Blackwellization*, 2000,
  [article des auteurs](https://www.columbia.edu/~im2131/ps/rao-black.pdf).

Les deux dernières références portent sur des opérateurs et des hypothèses
précis ; notre contre-exemple de projection par classes ne réfute pas le
théorème de McKeague et Wefelmeyer. Cette revue ciblée établit des antériorités,
pas une recherche exhaustive de priorité. Une contribution originale propre
aux générateurs du projet reste à démontrer.

Les six modules entrent dans la reconstruction complète de l'archive et
l'audit de chaque déclaration. Les nouveaux fichiers ne bénéficient d'aucune
des attestations d'horodatage historiques annexées aux anciennes sources.

Les dix résultats de [conditionnement du risque](risk-conditioning.md) inclus dans cette version relient ce budget aux probabilités de pertes et à l’objectif d’Expected Shortfall, avec un contre-exemple à la moyenne naïve de queue en présence d’atomes.
