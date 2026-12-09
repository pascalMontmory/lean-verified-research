# PRNG et TACM — catalogue Lean

[Accueil](../../README.fr.md) · [English overview](../../README.md) · [Vérification](../../verification/latest.json)

317 théorèmes et lemmes. Les types Lean définissent les domaines et hypothèses exacts.

La [matrice TACM](../../docs/tacm-coverage.md) distingue les formules vérifiées et les parties restantes. Voir les [résultats Pallas, Threefry, χ² et radar](../../docs/prng-pallas-and-tests.md), les [extensions de diagnostic](../../docs/prng-research-extensions.md), les [corrections Monte Carlo conservant le flux brut](../../docs/monte-carlo-controls.md) et les [budgets de simulations avec dépendances et coût](../../docs/monte-carlo-draw-budget.md). Aucun générateur n’est certifié indépendant ou sûr par ce catalogue.

## Formules, diagnostics et estimation Monte Carlo

Les lois de probabilité de cette présentation sont **finies**. Les hypothèses
sur leurs moments ou leurs covariances doivent être établies pour chaque
application. Un score empirique ne les fournit pas automatiquement.

### Biais, variance et erreur quadratique

Pour une variable $F$ et une cible $a$ :

$$
\operatorname{MSE}(F,a)=\mathbb E[(F-a)^2]
=\operatorname{Var}(F)+(\mathbb E[F]-a)^2.
$$

Si $l\le F\le u$, et pour $\varepsilon>0$ :

$$
\operatorname{Var}(F)\le\frac{(u-l)^2}{4},\qquad
\Pr(|F-a|\ge\varepsilon)\le
\frac{\operatorname{MSE}(F,a)}{\varepsilon^2}.
$$

[Lean : mse_bias_variance](FiniteLaw.md) ·
[Lean : variance_bounded](FiniteLaw.md) ·
[Lean : chebyshev_mse](FiniteProbability.md).

### Comparer deux lois

Pour $l\le f\le u$, la distance en variation totale contrôle l'espérance :

$$
\operatorname{TV}(\mu,\nu)=\frac12\sum_x|\mu(x)-\nu(x)|,
\qquad
|\mathbb E_\mu f-\mathbb E_\nu f|
\le(u-l)\operatorname{TV}(\mu,\nu).
$$

Il s'agit des lois effectives, pas de leur seule estimation par histogramme.
[Lean : expectation_tv_bound](FiniteLaw.md).

### Moyennes dépendantes : conserver tous les termes croisés

Avec $n>0$ et $\bar X=n^{-1}\sum_iX_i$ sous une loi jointe finie :

$$
\operatorname{MSE}(\bar X,a)
=\frac1{n^2}\sum_{i,j}\mathbb E[(X_i-a)(X_j-a)].
$$

Si chaque somme complète de ligne est au plus $A$, alors :

$$
\sum_j\mathbb E[(X_i-a)(X_j-a)]\le A\quad\text{pour tout }i
\quad\Longrightarrow\quad
\operatorname{MSE}(\bar X,a)\le\frac An.
$$

[Lean : mse_double_sum](MeanSquareSampling.md) ·
[Lean : mse_row_bound](MeanSquareSampling.md).

### Correction sans changer la moyenne

Pour un coefficient fixé $b$, poser $F_b=F-bZ$,
$C=\mathbb E[(F-a)Z]$, $V=\mathbb E[Z^2]$. Alors :

$$
\operatorname{MSE}(F_b,a)=\operatorname{MSE}(F,a)-2bC+b^2V.
$$

Si $\mathbb E[Z]=0$, la moyenne est conservée. Avec des bornes justifiées
$0\le\ell\le C$, $V\le u$ et $u>0$, le choix $b=\ell/u$ donne :

$$
\operatorname{MSE}(F_{\ell/u},a)
\le\operatorname{MSE}(F,a)-\frac{\ell^2}{u}.
$$

[Lean : mse_expansion](CertifiedControl.md) ·
[Lean : preserves_mean](CertifiedControl.md) ·
[Lean : robust_gain](CertifiedControl.md).

### Budget entier de simulations

Pour une borne valide $\operatorname{MSE}\le A/n$ et une tolérance
quadratique $\delta>0$, le plus petit entier positif satisfaisant cette borne est :

$$
n_{\min}=\max\!\left(1,\left\lceil\frac A\delta\right\rceil\right).
$$

Pour égaler la tolérance certifiée $A_0/N$, avec $A_0>0$ et $N>0$ :

$$
M=\max\!\left(1,\left\lceil N\frac{A_1}{A_0}\right\rceil\right),
\qquad (N,A_0,A_1)=(1000,10,1)\Longrightarrow M=100.
$$

C'est un gain sur une borne d'erreur, pas une mesure de vitesse en production.
[Lean : required_le_iff](DrawBudget.md) ·
[Lean : match_budget_formula](DrawBudget.md) ·
[Lean : tenfold_example](DrawBudget.md).
Voir les [équations et conditions complètes](../../docs/monte-carlo-draw-budget.md).

### Conditionnement et risque

Pour la loi jointe construite avec un noyau conditionnel $K$, poser
$g(x)=\mathbb E[f(X,Y)\mid X=x]$. Lean prouve :

$$
\mathbb E[g(X)]=\mathbb E[f(X,Y)],\qquad
\operatorname{MSE}(f,a)=\operatorname{MSE}(g,a)
+\mathbb E\!\left[\operatorname{Var}(f\mid X)\right].
$$

[Lean : mean_preserved](ConditionalAveraging.md) ·
[Lean : mse_decomposition](ConditionalAveraging.md).

Pour le risque de perte $L$, le conditionnement conserve aussi l'objectif
d'Expected Shortfall, pour un niveau $0<p<1$ et tout seuil fixé $t$ :

$$
\Phi_p(t)=t+\frac{\mathbb E[(L-t)_+]}{1-p}
=t+\frac{\mathbb E\!\left[\mathbb E[(L-t)_+\mid X]\right]}{1-p}.
$$

On conditionne la perte au-delà du seuil ; remplacer $L$ par sa moyenne
conditionnelle avant d'appliquer la partie positive peut sous-estimer le risque.
[Lean : risk_objective_preserved](RiskConditioning.md) ·
[Lean : averaging_losses_underestimates](RiskConditioning.md).
Voir [la portée des preuves de risque](../../docs/risk-conditioning.md).

### Statistique de Pearson

Pour des effectifs attendus $e_i>0$ :

$$
X^2=\sum_i\frac{(c_i-e_i)^2}{e_i}\ge0,
\qquad X^2=0\ \Longleftrightarrow\ \forall i,\ c_i=e_i.
$$

Pour $q>0$ classes, $N\ne0$, $\sum_i c_i=N$ et $e_i=N/q$ :

$$
X^2=\frac qN\sum_i c_i^2-N.
$$

Ces identités ne certifient pas une p-valeur ni une loi asymptotique sous dépendance.
[Lean : nonneg](Pearson.md) · [Lean : zero_iff](Pearson.md) ·
[Lean : uniform_expansion](Pearson.md).

### Compteur et Threefry

Pour l'état $s_n=s_0+nd\pmod m$, avec $d$ inversible modulo $m$ :

$$
s_n=s_0\ \Longleftrightarrow\ m\mid n.
$$

Cela certifie la période de l'état, pas celle d'une projection de sortie.
[Lean : return_iff_dvd](Counter.md).

Pour chaque clé fixée, le bloc Threefry2x32 à 20 tours formalisé est injectif :

$$
B_k(x)=B_k(y)\ \Longrightarrow\ x=y.
$$

La réduction de deux mots par XOR ne l'est pas :

$$
0\mathbin{\mathrm{xor}}0=1\mathbin{\mathrm{xor}}1=0.
$$

[Lean : block20_injective](Threefry.md) ·
[Lean : xor_fold_collision](Threefry.md).
La compilation Pallas/JAX, le débit matériel et l'indépendance des sorties
ne sont pas établis par ces théorèmes. Voir [Pallas, Threefry et tests](../../docs/prng-pallas-and-tests.md).

## Lecture complète sans ouvrir les fichiers Lean

**317 déclarations dans 44 modules.** Chaque lien Markdown contient les énoncés et les preuves intégrales, avec la même empreinte que la source contrôlée.

| Module | Déclarations | Lecture Markdown | Source compilée |
| --- | ---: | --- | --- |
| Allocation | 5 | [Allocation.md](Allocation.md) | [Allocation.lean](Allocation.lean) |
| CalibrationIntervals | 5 | [CalibrationIntervals.md](CalibrationIntervals.md) | [CalibrationIntervals.lean](CalibrationIntervals.lean) |
| Counter | 8 | [Counter.md](Counter.md) | [Counter.lean](Counter.lean) |
| DiagnosticObstructions | 12 | [DiagnosticObstructions.md](DiagnosticObstructions.md) | [DiagnosticObstructions.lean](DiagnosticObstructions.lean) |
| Entropy | 5 | [Entropy.md](Entropy.md) | [Entropy.lean](Entropy.lean) |
| ExpectedShortfall | 11 | [ExpectedShortfall.md](ExpectedShortfall.md) | [ExpectedShortfall.lean](ExpectedShortfall.lean) |
| Feistel | 5 | [Feistel.md](Feistel.md) | [Feistel.lean](Feistel.lean) |
| FiniteDynamics | 7 | [FiniteDynamics.md](FiniteDynamics.md) | [FiniteDynamics.lean](FiniteDynamics.lean) |
| FiniteKernel | 5 | [FiniteKernel.md](FiniteKernel.md) | [FiniteKernel.lean](FiniteKernel.lean) |
| FiniteLaw | 15 | [FiniteLaw.md](FiniteLaw.md) | [FiniteLaw.lean](FiniteLaw.lean) |
| FiniteProbability | 6 | [FiniteProbability.md](FiniteProbability.md) | [FiniteProbability.lean](FiniteProbability.lean) |
| FiniteSupport | 7 | [FiniteSupport.md](FiniteSupport.md) | [FiniteSupport.lean](FiniteSupport.lean) |
| HistogramCounterexample | 10 | [HistogramCounterexample.md](HistogramCounterexample.md) | [HistogramCounterexample.lean](HistogramCounterexample.lean) |
| LCGRecovery | 5 | [LCGRecovery.md](LCGRecovery.md) | [LCGRecovery.lean](LCGRecovery.lean) |
| MixerCollision | 3 | [MixerCollision.md](MixerCollision.md) | [MixerCollision.lean](MixerCollision.lean) |
| MomentReduction | 3 | [MomentReduction.md](MomentReduction.md) | [MomentReduction.lean](MomentReduction.lean) |
| NonNormalChain | 6 | [NonNormalChain.md](NonNormalChain.md) | [NonNormalChain.lean](NonNormalChain.lean) |
| OverlapCovariance | 4 | [OverlapCovariance.md](OverlapCovariance.md) | [OverlapCovariance.lean](OverlapCovariance.lean) |
| ReplicatedEstimates | 10 | [ReplicatedEstimates.md](ReplicatedEstimates.md) | [ReplicatedEstimates.lean](ReplicatedEstimates.lean) |
| TimeBudget | 2 | [TimeBudget.md](TimeBudget.md) | [TimeBudget.lean](TimeBudget.lean) |
| TransitionFlow | 6 | [TransitionFlow.md](TransitionFlow.md) | [TransitionFlow.lean](TransitionFlow.lean) |
| VarianceBounds | 5 | [VarianceBounds.md](VarianceBounds.md) | [VarianceBounds.lean](VarianceBounds.lean) |
| LawOperations | 5 | [LawOperations.md](LawOperations.md) | [LawOperations.lean](LawOperations.lean) |
| FlowMSE | 7 | [FlowMSE.md](FlowMSE.md) | [FlowMSE.lean](FlowMSE.lean) |
| PallasArithmetic | 3 | [PallasArithmetic.md](PallasArithmetic.md) | [PallasArithmetic.lean](PallasArithmetic.lean) |
| MarkovOptimization | 4 | [MarkovOptimization.md](MarkovOptimization.md) | [MarkovOptimization.lean](MarkovOptimization.lean) |
| Threefry | 10 | [Threefry.md](Threefry.md) | [Threefry.lean](Threefry.lean) |
| WideMultiply | 4 | [WideMultiply.md](WideMultiply.md) | [WideMultiply.lean](WideMultiply.lean) |
| Pearson | 7 | [Pearson.md](Pearson.md) | [Pearson.lean](Pearson.lean) |
| RadarDiagnostics | 11 | [RadarDiagnostics.md](RadarDiagnostics.md) | [RadarDiagnostics.lean](RadarDiagnostics.lean) |
| DropoutIndex | 4 | [DropoutIndex.md](DropoutIndex.md) | [DropoutIndex.lean](DropoutIndex.lean) |
| LagBlindSpot | 12 | [LagBlindSpot.md](LagBlindSpot.md) | [LagBlindSpot.lean](LagBlindSpot.lean) |
| BenchmarkSpan | 9 | [BenchmarkSpan.md](BenchmarkSpan.md) | [BenchmarkSpan.lean](BenchmarkSpan.lean) |
| HistogramCamouflage | 6 | [HistogramCamouflage.md](HistogramCamouflage.md) | [HistogramCamouflage.lean](HistogramCamouflage.lean) |
| CertifiedControl | 15 | [CertifiedControl.md](CertifiedControl.md) | [CertifiedControl.lean](CertifiedControl.lean) |
| PredictableControl | 9 | [PredictableControl.md](PredictableControl.md) | [PredictableControl.lean](PredictableControl.lean) |
| KernelControlBias | 2 | [KernelControlBias.md](KernelControlBias.md) | [KernelControlBias.lean](KernelControlBias.lean) |
| ControlExamples | 7 | [ControlExamples.md](ControlExamples.md) | [ControlExamples.lean](ControlExamples.lean) |
| MeanSquareSampling | 7 | [MeanSquareSampling.md](MeanSquareSampling.md) | [MeanSquareSampling.lean](MeanSquareSampling.lean) |
| DrawBudget | 14 | [DrawBudget.md](DrawBudget.md) | [DrawBudget.lean](DrawBudget.lean) |
| MarkovDrawBudget | 10 | [MarkovDrawBudget.md](MarkovDrawBudget.md) | [MarkovDrawBudget.lean](MarkovDrawBudget.lean) |
| ConditionalAveraging | 7 | [ConditionalAveraging.md](ConditionalAveraging.md) | [ConditionalAveraging.lean](ConditionalAveraging.lean) |
| CoarseControlCounterexample | 9 | [CoarseControlCounterexample.md](CoarseControlCounterexample.md) | [CoarseControlCounterexample.lean](CoarseControlCounterexample.lean) |
| RiskConditioning | 10 | [RiskConditioning.md](RiskConditioning.md) | [RiskConditioning.lean](RiskConditioning.lean) |
