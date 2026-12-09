# Estimer le risque avec moins de bruit

[Budgets entiers](monte-carlo-draw-budget.md) · [Source Lean](../lean/PRNG/RiskConditioning.lean) · [Expected Shortfall](../lean/PRNG/ExpectedShortfall.lean)

Les dix énoncés de `RiskConditioning` portent sur des lois finies et des noyaux
conditionnels exacts. Ils améliorent le calcul d'une mesure de risque sous
hypothèses ; ils ne réduisent pas le risque économique d'un portefeuille.

## Conserver la quantité de risque

Pour une perte L(X,Y), on peut calculer conditionnellement la probabilité
d'un événement E plutôt que simuler son indicatrice. Lean vérifie :

```math
\mathbb E_X[\mathbb P(E\mid X)]=\mathbb P(E).
```

Cela s'applique à L > t, L ≥ t et L ≤ t, en conservant la convention choisie.
Le gain de variance par observation pour l'indicatrice vaut exactement :

```math
G_E=\mathbb E_X[p_E(X)(1-p_E(X))],
\qquad p_E(X)=\mathbb P(E\mid X).
```

Il est égal à la variance conditionnelle retirée. Pour des réplications non
corrélées, le budget de simulations peut donc utiliser V−G_E. Pour une chaîne,
les covariances entre statistiques conditionnelles doivent aussi être bornées.
Une garantie point par point sur une CDF n'est pas à elle seule une garantie
sur le quantile choisi après observation des données.

## Expected Shortfall : conditionner la perte au-delà du seuil

Pour p < 1, l'objectif formalisé est :

```math
F_p(t)=t+\frac{\mathbb E[(L-t)_+]}{1-p}.
```

On remplace (L−t)₊ par sa moyenne conditionnelle, puis on moyenne sur X.
Lean prouve l'égalité de l'objectif pour tout seuil t. Les conditions de
quantile, avec les deux inégalités strictes/larges nécessaires aux atomes,
conservent donc le minimum qui définit l'Expected Shortfall.

Le gain de MSE pour estimer E[(L−t)₊] à seuil fixé est exactement
E[Var((L−t)₊ | X)]. Cela ne prouve pas une borne d'erreur pour un seuil ajusté
sur le même échantillon ni une implémentation numérique de la minimisation.

## Deux opérations qui sous-estiment le risque

Calculer d'abord la perte moyenne E[L|X], puis prendre sa VaR ou son ES,
change la distribution étudiée. Lean vérifie l'inégalité de convexité :

```math
(\mathbb E[L]-t)_+\le\mathbb E[(L-t)_+].
```

Il en déduit que remplacer la perte par sa moyenne conditionnelle peut
abaisser artificiellement l'objectif de risque. Notre procédé conditionne
**l'indicatrice ou la partie positive**, pas la perte utilisée comme nouvelle
distribution de référence.

Autre différence : avec une masse ponctuelle au quantile, l'ES n'est pas en
général la moyenne de toutes les pertes supérieures ou égales à la VaR.
Le témoin Lean prend L = 0 avec probabilité 9/10, L = 10 avec probabilité 1/10
et p = 17/20. La VaR est 0, l'ES correct vaut 20/3, tandis que
E[L | L ≥ 0] = 1. La [formule avec masse au quantile](../lean/PRNG/ExpectedShortfall.lean)
évite cette sous-estimation.

## Portée et utilisation

Ces identités peuvent servir à un moteur de crédit qui intègre exactement
les défauts conditionnellement aux facteurs communs. Le noyau conditionnel
doit être établi pour ce moteur. La présente preuve ne formalise ni une
copule gaussienne, ni une loi binomiale dérivée d'une implémentation, ni NumPy,
SciPy ou les arrondis flottants. Aucun résultat de benchmark n'est présenté
comme une preuve Lean et aucune API de production n'est modifiée ici.

La technique est classique. Voir Rockafellar et Uryasev (2002),
[*Conditional Value-at-Risk for General Loss Distributions*](https://sites.math.washington.edu/~rtr/papers/rtr187-CVaR2.pdf),
pour l'objectif de risque et les distributions avec atomes ; et Glasserman
(2007), [*Calculating portfolio credit risk*](https://business.columbia.edu/faculty/research/calculating-portfolio-credit-risk),
pour les modèles de défaut conditionnellement indépendants et les méthodes
de calcul de la distribution des pertes. Aucune priorité scientifique n'est
revendiquée pour ces principes.

## English scope

The ten Lean declarations preserve original loss-event probabilities and the
Expected Shortfall hinge objective under exact finite conditional integration.
The removed event variance is E[p(X)(1−p(X))]. Fixed-threshold hinge MSE gains
are exact; adaptive quantile error is not certified. Averaging losses before
measuring their risk changes the target distribution. With quantile atoms,
the inclusive tail mean can understate ES: the verified two-point example
gives 1 instead of 20/3. No Gaussian copula or deployed numerical implementation
is certified by these finite-law results.
