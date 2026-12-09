# PRNG et TACM — catalogue Lean

[Accueil](../README.fr.md) · [English overview](../README.md) · [Vérification](../verification/latest.json)

317 théorèmes et lemmes. Les types Lean définissent les domaines et hypothèses exacts.

La [matrice TACM](tacm-coverage.md) distingue les formules vérifiées et les parties restantes. Voir les [résultats Pallas, Threefry, χ² et radar](prng-pallas-and-tests.md), les [extensions de diagnostic](prng-research-extensions.md), les [corrections Monte Carlo conservant le flux brut](monte-carlo-controls.md) et les [budgets de simulations avec dépendances et coût](monte-carlo-draw-budget.md). Aucun générateur n’est certifié indépendant ou sûr par ce catalogue.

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

[Lean : mse_bias_variance](../lean/PRNG/FiniteLaw.lean#L116) ·
[Lean : variance_bounded](../lean/PRNG/FiniteLaw.lean#L133) ·
[Lean : chebyshev_mse](../lean/PRNG/FiniteProbability.lean#L41).

### Comparer deux lois

Pour $l\le f\le u$, la distance en variation totale contrôle l'espérance :

$$
\operatorname{TV}(\mu,\nu)=\frac12\sum_x|\mu(x)-\nu(x)|,
\qquad
|\mathbb E_\mu f-\mathbb E_\nu f|
\le(u-l)\operatorname{TV}(\mu,\nu).
$$

Il s'agit des lois effectives, pas de leur seule estimation par histogramme.
[Lean : expectation_tv_bound](../lean/PRNG/FiniteLaw.lean#L93).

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

[Lean : mse_double_sum](../lean/PRNG/MeanSquareSampling.lean#L30) ·
[Lean : mse_row_bound](../lean/PRNG/MeanSquareSampling.lean#L46).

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

[Lean : mse_expansion](../lean/PRNG/CertifiedControl.lean#L27) ·
[Lean : preserves_mean](../lean/PRNG/CertifiedControl.lean#L22) ·
[Lean : robust_gain](../lean/PRNG/CertifiedControl.lean#L66).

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
[Lean : required_le_iff](../lean/PRNG/DrawBudget.lean#L27) ·
[Lean : match_budget_formula](../lean/PRNG/DrawBudget.lean#L79) ·
[Lean : tenfold_example](../lean/PRNG/DrawBudget.lean#L123).
Voir les [équations et conditions complètes](monte-carlo-draw-budget.md).

### Conditionnement et risque

Pour la loi jointe construite avec un noyau conditionnel $K$, poser
$g(x)=\mathbb E[f(X,Y)\mid X=x]$. Lean prouve :

$$
\mathbb E[g(X)]=\mathbb E[f(X,Y)],\qquad
\operatorname{MSE}(f,a)=\operatorname{MSE}(g,a)
+\mathbb E\!\left[\operatorname{Var}(f\mid X)\right].
$$

[Lean : mean_preserved](../lean/PRNG/ConditionalAveraging.lean#L18) ·
[Lean : mse_decomposition](../lean/PRNG/ConditionalAveraging.lean#L28).

Pour le risque de perte $L$, le conditionnement conserve aussi l'objectif
d'Expected Shortfall, pour un niveau $0<p<1$ et tout seuil fixé $t$ :

$$
\Phi_p(t)=t+\frac{\mathbb E[(L-t)_+]}{1-p}
=t+\frac{\mathbb E\!\left[\mathbb E[(L-t)_+\mid X]\right]}{1-p}.
$$

On conditionne la perte au-delà du seuil ; remplacer $L$ par sa moyenne
conditionnelle avant d'appliquer la partie positive peut sous-estimer le risque.
[Lean : risk_objective_preserved](../lean/PRNG/RiskConditioning.lean#L23) ·
[Lean : averaging_losses_underestimates](../lean/PRNG/RiskConditioning.lean#L92).
Voir [la portée des preuves de risque](risk-conditioning.md).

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
[Lean : nonneg](../lean/PRNG/Pearson.lean#L12) · [Lean : zero_iff](../lean/PRNG/Pearson.lean#L15) ·
[Lean : uniform_expansion](../lean/PRNG/Pearson.lean#L38).

### Compteur et Threefry

Pour l'état $s_n=s_0+nd\pmod m$, avec $d$ inversible modulo $m$ :

$$
s_n=s_0\ \Longleftrightarrow\ m\mid n.
$$

Cela certifie la période de l'état, pas celle d'une projection de sortie.
[Lean : return_iff_dvd](../lean/PRNG/Counter.lean#L28).

Pour chaque clé fixée, le bloc Threefry2x32 à 20 tours formalisé est injectif :

$$
B_k(x)=B_k(y)\ \Longrightarrow\ x=y.
$$

La réduction de deux mots par XOR ne l'est pas :

$$
0\mathbin{\mathrm{xor}}0=1\mathbin{\mathrm{xor}}1=0.
$$

[Lean : block20_injective](../lean/PRNG/Threefry.lean#L99) ·
[Lean : xor_fold_collision](../lean/PRNG/Threefry.lean#L105).
La compilation Pallas/JAX, le débit matériel et l'indépendance des sorties
ne sont pas établis par ces théorèmes. Voir [Pallas, Threefry et tests](prng-pallas-and-tests.md).

## Catalogue exhaustif des preuves

Les formules ci-dessus donnent une lecture mathématique des résultats principaux. Le catalogue conserve les **317 déclarations**, leurs hypothèses exactes, leurs références et leurs limites. Il comprend aussi les lemmes intermédiaires et les contre-exemples. La notation de cette page ne remplace pas le type Lean.

<details>
<summary>Ouvrir les 317 déclarations et leurs sources Lean</summary>

## Allocation

Continuous positive allocation: square certificate, global lower bound, attained budget and objective. The variance objective, independence and unbiasedness are not inferred from diagnostic scores.

[Source intégrale](../lean/PRNG/Allocation.lean)

- [`PRNG.Allocation.allocation_budget_bound`](../lean/PRNG/Allocation.lean#L28)
- [`PRNG.Allocation.allocation_minimum_bound`](../lean/PRNG/Allocation.lean#L49)
- [`PRNG.Allocation.allocation_square_certificate`](../lean/PRNG/Allocation.lean#L19)
- [`PRNG.Allocation.optimal_budget`](../lean/PRNG/Allocation.lean#L63)
- [`PRNG.Allocation.optimal_objective`](../lean/PRNG/Allocation.lean#L77)

## BenchmarkSpan

Exact expansion of MSE for linear combinations of two workload errors; a sufficient 2x2 positive-semidefinite moment certificate and a conservative interval version. Explicit unbiased four-seed errors improve both separate benchmarks but worsen their sum. The criterion requires true moments or valid simultaneous bounds, not uncalibrated sample estimates.

[Source intégrale](../lean/PRNG/BenchmarkSpan.lean)

- [`PRNG.BenchmarkSpan.all_combinations_improve`](../lean/PRNG/BenchmarkSpan.lean#L52)
- [`PRNG.BenchmarkSpan.all_errors_unbiased`](../lean/PRNG/BenchmarkSpan.lean#L90)
- [`PRNG.BenchmarkSpan.both_benchmarks_improve`](../lean/PRNG/BenchmarkSpan.lean#L78)
- [`PRNG.BenchmarkSpan.modified_risk`](../lean/PRNG/BenchmarkSpan.lean#L73)
- [`PRNG.BenchmarkSpan.old_risk`](../lean/PRNG/BenchmarkSpan.lean#L68)
- [`PRNG.BenchmarkSpan.quadratic_certificate`](../lean/PRNG/BenchmarkSpan.lean#L24)
- [`PRNG.BenchmarkSpan.risk_expansion`](../lean/PRNG/BenchmarkSpan.lean#L14)
- [`PRNG.BenchmarkSpan.robust_quadratic_certificate`](../lean/PRNG/BenchmarkSpan.lean#L39)
- [`PRNG.BenchmarkSpan.sum_workload_worsens`](../lean/PRNG/BenchmarkSpan.lean#L84)

## CalibrationIntervals

Finite partition-of-[0,1] CDF identity for randomized discrete PIT. The actual atom probabilities and conditional independent uniform randomization must be supplied; no PRNG independence theorem.

[Source intégrale](../lean/PRNG/CalibrationIntervals.lean)

- [`PRNG.CalibrationIntervals.clippedMass_identity`](../lean/PRNG/CalibrationIntervals.lean#L23)
- [`PRNG.CalibrationIntervals.cumulative_partition`](../lean/PRNG/CalibrationIntervals.lean#L50)
- [`PRNG.CalibrationIntervals.intervalCDF_bounds`](../lean/PRNG/CalibrationIntervals.lean#L42)
- [`PRNG.CalibrationIntervals.randomized_pit_mixture`](../lean/PRNG/CalibrationIntervals.lean#L60)
- [`PRNG.CalibrationIntervals.weighted_intervalCDF`](../lean/PRNG/CalibrationIntervals.lean#L33)

## CertifiedControl

Finite-law control corrections preserve the mean when the control has exact mean zero. MSE expansion, conservative moment certificate, optimal coefficient for its quadratic upper bound, rounding tolerance, fallback to zero and a work-normalized variance criterion. Moment bounds and coefficient-error bounds are explicit hypotheses, not empirical estimates.

[Source intégrale](../lean/PRNG/CertifiedControl.lean)

- [`PRNG.CertifiedControl.centered_mse`](../lean/PRNG/CertifiedControl.lean#L46)
- [`PRNG.CertifiedControl.centering_error`](../lean/PRNG/CertifiedControl.lean#L90)
- [`PRNG.CertifiedControl.centering_error_bound`](../lean/PRNG/CertifiedControl.lean#L100)
- [`PRNG.CertifiedControl.cross_moment_target_independent`](../lean/PRNG/CertifiedControl.lean#L38)
- [`PRNG.CertifiedControl.expectation_corrected`](../lean/PRNG/CertifiedControl.lean#L17)
- [`PRNG.CertifiedControl.mse_expansion`](../lean/PRNG/CertifiedControl.lean#L27)
- [`PRNG.CertifiedControl.preserves_mean`](../lean/PRNG/CertifiedControl.lean#L22)
- [`PRNG.CertifiedControl.robust_gain`](../lean/PRNG/CertifiedControl.lean#L66)
- [`PRNG.CertifiedControl.robust_quadratic_bound`](../lean/PRNG/CertifiedControl.lean#L49)
- [`PRNG.CertifiedControl.robust_variance_gain`](../lean/PRNG/CertifiedControl.lean#L78)
- [`PRNG.CertifiedControl.robust_weight_minimizes`](../lean/PRNG/CertifiedControl.lean#L61)
- [`PRNG.CertifiedControl.robust_weight_optimal`](../lean/PRNG/CertifiedControl.lean#L56)
- [`PRNG.CertifiedControl.rounded_weight_gain`](../lean/PRNG/CertifiedControl.lean#L107)
- [`PRNG.CertifiedControl.safe_weight_nonincrease`](../lean/PRNG/CertifiedControl.lean#L125)
- [`PRNG.CertifiedControl.work_normalized_improvement`](../lean/PRNG/CertifiedControl.lean#L139)

## CoarseControlCounterexample

Exact four-state positive reversible kernel with invariant uniform law. Conditional averaging over two cells reduces marginal MSE from 2 to 4/3 but increases two-observation mean MSE from 1/10 to 7/15. This formal witness illustrates a known conditioning pitfall, not a novelty or production claim.

[Source intégrale](../lean/PRNG/CoarseControlCounterexample.lean)

- [`PRNG.CoarseControlCounterexample.detailed_balance`](../lean/PRNG/CoarseControlCounterexample.lean#L34)
- [`PRNG.CoarseControlCounterexample.flip_involution`](../lean/PRNG/CoarseControlCounterexample.lean#L21)
- [`PRNG.CoarseControlCounterexample.marginal_means_zero`](../lean/PRNG/CoarseControlCounterexample.lean#L46)
- [`PRNG.CoarseControlCounterexample.marginal_mse_reduction`](../lean/PRNG/CoarseControlCounterexample.lean#L51)
- [`PRNG.CoarseControlCounterexample.pair_means_zero`](../lean/PRNG/CoarseControlCounterexample.lean#L60)
- [`PRNG.CoarseControlCounterexample.pair_mse_increase`](../lean/PRNG/CoarseControlCounterexample.lean#L66)
- [`PRNG.CoarseControlCounterexample.projected_is_cell_mean`](../lean/PRNG/CoarseControlCounterexample.lean#L40)
- [`PRNG.CoarseControlCounterexample.transition_positive`](../lean/PRNG/CoarseControlCounterexample.lean#L24)
- [`PRNG.CoarseControlCounterexample.uniform_invariant`](../lean/PRNG/CoarseControlCounterexample.lean#L29)

## ConditionalAveraging

Classical finite conditional Monte Carlo: exact mean preservation, MSE and variance decomposition, nonnegative removed conditional variance, relation to an innovation control, and integer budget formula for uncorrelated replications. No automatic whole-chain variance reduction.

[Source intégrale](../lean/PRNG/ConditionalAveraging.lean)

- [`PRNG.ConditionalAveraging.conditional_budget_formula`](../lean/PRNG/ConditionalAveraging.lean#L58)
- [`PRNG.ConditionalAveraging.innovation_correction_eq`](../lean/PRNG/ConditionalAveraging.lean#L50)
- [`PRNG.ConditionalAveraging.mean_preserved`](../lean/PRNG/ConditionalAveraging.lean#L18)
- [`PRNG.ConditionalAveraging.mse_decomposition`](../lean/PRNG/ConditionalAveraging.lean#L28)
- [`PRNG.ConditionalAveraging.mse_nonincrease`](../lean/PRNG/ConditionalAveraging.lean#L43)
- [`PRNG.ConditionalAveraging.removed_variance_nonneg`](../lean/PRNG/ConditionalAveraging.lean#L23)
- [`PRNG.ConditionalAveraging.variance_decomposition`](../lean/PRNG/ConditionalAveraging.lean#L36)

## ControlExamples

Exact four-seed witnesses: a fixed control preserves mean zero and reduces variance from 10 to 1; conservative certified coefficients also reduce variance. A coefficient fitted to the corrected observation produces variance zero but changes the mean from 0 to -1. These are finite mathematical examples, not measured gains on a deployed generator.

[Source intégrale](../lean/PRNG/ControlExamples.lean)

- [`PRNG.ControlExamples.conservative_certificate`](../lean/PRNG/ControlExamples.lean#L37)
- [`PRNG.ControlExamples.corrected_identity`](../lean/PRNG/ControlExamples.lean#L22)
- [`PRNG.ControlExamples.exact_reduction_same_law`](../lean/PRNG/ControlExamples.lean#L26)
- [`PRNG.ControlExamples.overfit_bias_and_zero_variance`](../lean/PRNG/ControlExamples.lean#L56)
- [`PRNG.ControlExamples.overfit_constant`](../lean/PRNG/ControlExamples.lean#L53)
- [`PRNG.ControlExamples.target_mean`](../lean/PRNG/ControlExamples.lean#L12)
- [`PRNG.ControlExamples.target_variance`](../lean/PRNG/ControlExamples.lean#L16)

## Counter

Counter-mode state recurrence and exact return times modulo 2^64 for the actual odd lane step; lane reindexing and permutation of evaluated indices. Not the LCG V2.03 or an output-period theorem.

[Source intégrale](../lean/PRNG/Counter.lean)

- [`PRNG.Counter.evaluation_order`](../lean/PRNG/Counter.lean#L59)
- [`PRNG.Counter.lane_reindex`](../lean/PRNG/Counter.lean#L54)
- [`PRNG.Counter.montmory_counter_period`](../lean/PRNG/Counter.lean#L46)
- [`PRNG.Counter.montmory_step_odd`](../lean/PRNG/Counter.lean#L43)
- [`PRNG.Counter.odd_step_isUnit`](../lean/PRNG/Counter.lean#L39)
- [`PRNG.Counter.return_iff_dvd`](../lean/PRNG/Counter.lean#L28)
- [`PRNG.Counter.state_add`](../lean/PRNG/Counter.lean#L22)
- [`PRNG.Counter.state_recurrence`](../lean/PRNG/Counter.lean#L17)

## DiagnosticObstructions

Exact bridge-gap cancellation, failure of product-score domination, failure of high-bit additivity, persistence of historical maxima, and uniform pairs with non-independent triples in cycle 0011.

[Source intégrale](../lean/PRNG/DiagnosticObstructions.lean)

- [`PRNG.DiagnosticObstructions.bridge_gap_zero`](../lean/PRNG/DiagnosticObstructions.lean#L16)
- [`PRNG.DiagnosticObstructions.cycle_not_three_way_independent`](../lean/PRNG/DiagnosticObstructions.lean#L78)
- [`PRNG.DiagnosticObstructions.cycle_pairs_uniform`](../lean/PRNG/DiagnosticObstructions.lean#L71)
- [`PRNG.DiagnosticObstructions.cycle_period_four`](../lean/PRNG/DiagnosticObstructions.lean#L68)
- [`PRNG.DiagnosticObstructions.cycle_triple_zero_count`](../lean/PRNG/DiagnosticObstructions.lean#L75)
- [`PRNG.DiagnosticObstructions.cycle_zero_count`](../lean/PRNG/DiagnosticObstructions.lean#L73)
- [`PRNG.DiagnosticObstructions.high_bits_not_additive`](../lean/PRNG/DiagnosticObstructions.lean#L26)
- [`PRNG.DiagnosticObstructions.historicalMax_cannot_decay`](../lean/PRNG/DiagnosticObstructions.lean#L45)
- [`PRNG.DiagnosticObstructions.historicalMax_initial`](../lean/PRNG/DiagnosticObstructions.lean#L36)
- [`PRNG.DiagnosticObstructions.historicalMax_monotone`](../lean/PRNG/DiagnosticObstructions.lean#L42)
- [`PRNG.DiagnosticObstructions.historicalMax_step`](../lean/PRNG/DiagnosticObstructions.lean#L33)
- [`PRNG.DiagnosticObstructions.product_score_does_not_imply_componentwise_improvement`](../lean/PRNG/DiagnosticObstructions.lean#L22)

## DrawBudget

Minimal positive integer budget for a supplied A/n MSE envelope, rounding, equal-envelope sample savings, a failure-probability bound, and costs including setup and per-replicate raw draw counts. The budget is fixed before sampling. Equal envelopes do not imply equal unknown actual errors.

[Source intégrale](../lean/PRNG/DrawBudget.lean)

- [`PRNG.DrawBudget.gain_fraction_formula`](../lean/PRNG/DrawBudget.lean#L98)
- [`PRNG.DrawBudget.match_budget_formula`](../lean/PRNG/DrawBudget.lean#L79)
- [`PRNG.DrawBudget.match_budget_no_more`](../lean/PRNG/DrawBudget.lean#L92)
- [`PRNG.DrawBudget.match_budget_sufficient`](../lean/PRNG/DrawBudget.lean#L86)
- [`PRNG.DrawBudget.raw_draws_saved`](../lean/PRNG/DrawBudget.lean#L118)
- [`PRNG.DrawBudget.required_le_iff`](../lean/PRNG/DrawBudget.lean#L27)
- [`PRNG.DrawBudget.required_mse`](../lean/PRNG/DrawBudget.lean#L54)
- [`PRNG.DrawBudget.required_positive`](../lean/PRNG/DrawBudget.lean#L14)
- [`PRNG.DrawBudget.required_probability`](../lean/PRNG/DrawBudget.lean#L62)
- [`PRNG.DrawBudget.required_rounding_bound`](../lean/PRNG/DrawBudget.lean#L42)
- [`PRNG.DrawBudget.required_sufficient`](../lean/PRNG/DrawBudget.lean#L18)
- [`PRNG.DrawBudget.sufficient_work_gain`](../lean/PRNG/DrawBudget.lean#L110)
- [`PRNG.DrawBudget.tenfold_example`](../lean/PRNG/DrawBudget.lean#L123)
- [`PRNG.DrawBudget.work_improves_iff`](../lean/PRNG/DrawBudget.lean#L104)

## DropoutIndex

Injectivity of two-layer reserved word addresses, explicit no-wrap condition and reversibility of the digital XOR shift used in Sobol applications. No mask independence, key-splitting semantics, Gray-code recurrence or Sobol discrepancy theorem.

[Source intégrale](../lean/PRNG/DropoutIndex.lean)

- [`PRNG.DropoutIndex.digital_shift_injective`](../lean/PRNG/DropoutIndex.lean#L37)
- [`PRNG.DropoutIndex.digital_shift_inverse`](../lean/PRNG/DropoutIndex.lean#L32)
- [`PRNG.DropoutIndex.no_uint64_wrap`](../lean/PRNG/DropoutIndex.lean#L25)
- [`PRNG.DropoutIndex.reserved_address_injective`](../lean/PRNG/DropoutIndex.lean#L11)

## Entropy

Nonnegativity and log-cardinality upper bound for a finite marginal law, and normalized bounds for at least two bins. Not an entropy-rate or independence guarantee.

[Source intégrale](../lean/PRNG/Entropy.lean)

- [`PRNG.FiniteLaw.entropy_atom_bound`](../lean/PRNG/Entropy.lean#L29)
- [`PRNG.FiniteLaw.entropy_le_log_card`](../lean/PRNG/Entropy.lean#L45)
- [`PRNG.FiniteLaw.entropy_nonneg`](../lean/PRNG/Entropy.lean#L23)
- [`PRNG.FiniteLaw.mass_le_one`](../lean/PRNG/Entropy.lean#L14)
- [`PRNG.FiniteLaw.normalized_entropy_bounds`](../lean/PRNG/Entropy.lean#L57)

## ExpectedShortfall

Finite-law quantile inequalities imply global minimization of the hinge objective; atom-corrected formula, exact discrete example, Lipschitz hinge and stability under a specified finite coupling. No DKW or CLT.

[Source intégrale](../lean/PRNG/ExpectedShortfall.lean)

- [`PRNG.ExpectedShortfall.atom_corrected_formula`](../lean/PRNG/ExpectedShortfall.lean#L87)
- [`PRNG.ExpectedShortfall.atom_example_es`](../lean/PRNG/ExpectedShortfall.lean#L119)
- [`PRNG.ExpectedShortfall.atom_example_minimum`](../lean/PRNG/ExpectedShortfall.lean#L122)
- [`PRNG.ExpectedShortfall.atom_example_quantile`](../lean/PRNG/ExpectedShortfall.lean#L114)
- [`PRNG.ExpectedShortfall.conditional_tail_is_different`](../lean/PRNG/ExpectedShortfall.lean#L127)
- [`PRNG.ExpectedShortfall.coupled_es_bound`](../lean/PRNG/ExpectedShortfall.lean#L153)
- [`PRNG.ExpectedShortfall.coupled_objective_bound`](../lean/PRNG/ExpectedShortfall.lean#L133)
- [`PRNG.ExpectedShortfall.hinge_lipschitz`](../lean/PRNG/ExpectedShortfall.lean#L17)
- [`PRNG.ExpectedShortfall.hinge_lower_left`](../lean/PRNG/ExpectedShortfall.lean#L42)
- [`PRNG.ExpectedShortfall.hinge_lower_right`](../lean/PRNG/ExpectedShortfall.lean#L32)
- [`PRNG.ExpectedShortfall.quantile_minimizes`](../lean/PRNG/ExpectedShortfall.lean#L52)

## Feistel

Boolean-word XOR cancellation, explicit inverse, equivalence and bijectivity of three arbitrary Feistel rounds. Not verification of a C compiler or cryptographic security.

[Source intégrale](../lean/PRNG/Feistel.lean)

- [`PRNG.Feistel.backward_forward`](../lean/PRNG/Feistel.lean#L26)
- [`PRNG.Feistel.forward_backward`](../lean/PRNG/Feistel.lean#L30)
- [`PRNG.Feistel.round_bijective`](../lean/PRNG/Feistel.lean#L40)
- [`PRNG.Feistel.three_rounds_bijective`](../lean/PRNG/Feistel.lean#L43)
- [`PRNG.Feistel.xor_cancel`](../lean/PRNG/Feistel.lean#L15)

## FiniteDynamics

Dirac expectation and exact TV to uniform; expectation invariant under permutation; affine unit inverse/injectivity and V2.03 multiplier-unit certificate. Full LCG period is not proved here.

[Source intégrale](../lean/PRNG/FiniteDynamics.lean)

- [`PRNG.FiniteDynamics.affine_injective`](../lean/PRNG/FiniteDynamics.lean#L52)
- [`PRNG.FiniteDynamics.affine_inverse`](../lean/PRNG/FiniteDynamics.lean#L49)
- [`PRNG.FiniteDynamics.point_expectation`](../lean/PRNG/FiniteDynamics.lean#L15)
- [`PRNG.FiniteDynamics.point_tv_uniform`](../lean/PRNG/FiniteDynamics.lean#L18)
- [`PRNG.FiniteDynamics.uniform_permutation_expectation`](../lean/PRNG/FiniteDynamics.lean#L43)
- [`PRNG.FiniteDynamics.v203_constants`](../lean/PRNG/FiniteDynamics.lean#L61)
- [`PRNG.FiniteDynamics.v203_multiplier_unit`](../lean/PRNG/FiniteDynamics.lean#L58)

## FiniteKernel

Finite stochastic-kernel contraction, perturbation and hybrid-sum bounds. Construction of full path conditionals from an arbitrary block law remains outside this module.

[Source intégrale](../lean/PRNG/FiniteKernel.lean)

- [`PRNG.FiniteLaw.hybrid_error_sum`](../lean/PRNG/FiniteKernel.lean#L64)
- [`PRNG.FiniteLaw.hybrid_observable_bound`](../lean/PRNG/FiniteKernel.lean#L73)
- [`PRNG.FiniteLaw.kernel_l1_contraction`](../lean/PRNG/FiniteKernel.lean#L21)
- [`PRNG.FiniteLaw.tv_bind_kernel_change`](../lean/PRNG/FiniteKernel.lean#L42)
- [`PRNG.FiniteLaw.tv_bind_nonexpansive`](../lean/PRNG/FiniteKernel.lean#L33)

## FiniteLaw

Explicit normalized finite laws, expectation, total variation and its oscillation bound, bias-variance identity and Popoviciu bound. No implicit randomness or independence.

[Source intégrale](../lean/PRNG/FiniteLaw.lean)

- [`PRNG.FiniteLaw.centered_expectation_zero`](../lean/PRNG/FiniteLaw.lean#L112)
- [`PRNG.FiniteLaw.expectation_add`](../lean/PRNG/FiniteLaw.lean#L32)
- [`PRNG.FiniteLaw.expectation_bounds`](../lean/PRNG/FiniteLaw.lean#L48)
- [`PRNG.FiniteLaw.expectation_const`](../lean/PRNG/FiniteLaw.lean#L28)
- [`PRNG.FiniteLaw.expectation_difference_centered`](../lean/PRNG/FiniteLaw.lean#L78)
- [`PRNG.FiniteLaw.expectation_mono`](../lean/PRNG/FiniteLaw.lean#L44)
- [`PRNG.FiniteLaw.expectation_nonneg`](../lean/PRNG/FiniteLaw.lean#L40)
- [`PRNG.FiniteLaw.expectation_smul`](../lean/PRNG/FiniteLaw.lean#L36)
- [`PRNG.FiniteLaw.expectation_tv_bound`](../lean/PRNG/FiniteLaw.lean#L93)
- [`PRNG.FiniteLaw.mse_bias_variance`](../lean/PRNG/FiniteLaw.lean#L116)
- [`PRNG.FiniteLaw.tv_le_one`](../lean/PRNG/FiniteLaw.lean#L58)
- [`PRNG.FiniteLaw.tv_nonneg`](../lean/PRNG/FiniteLaw.lean#L55)
- [`PRNG.FiniteLaw.tv_triangle`](../lean/PRNG/FiniteLaw.lean#L69)
- [`PRNG.FiniteLaw.variance_bounded`](../lean/PRNG/FiniteLaw.lean#L133)
- [`PRNG.FiniteLaw.variance_nonneg`](../lean/PRNG/FiniteLaw.lean#L129)

## FiniteProbability

Finite-law Markov inequality, Chebyshev bound including bias, union bound and Bonferroni with supplied individual error probabilities. No Gaussian calibration or Hoeffding theorem.

[Source intégrale](../lean/PRNG/FiniteProbability.lean)

- [`PRNG.FiniteProbability.bonferroni`](../lean/PRNG/FiniteProbability.lean#L76)
- [`PRNG.FiniteProbability.chebyshev_mse`](../lean/PRNG/FiniteProbability.lean#L41)
- [`PRNG.FiniteProbability.markov_bound`](../lean/PRNG/FiniteProbability.lean#L27)
- [`PRNG.FiniteProbability.probability_le_one`](../lean/PRNG/FiniteProbability.lean#L20)
- [`PRNG.FiniteProbability.probability_nonneg`](../lean/PRNG/FiniteProbability.lean#L13)
- [`PRNG.FiniteProbability.union_bound`](../lean/PRNG/FiniteProbability.lean#L57)

## FiniteSupport

Finite image cardinality, uniform event mass, support-dependent TV lower bound, finite hash pigeonhole obstruction and pointwise finite-stream equality. No claim of an actual SHA collision.

[Source intégrale](../lean/PRNG/FiniteSupport.lean)

- [`PRNG.FiniteSupport.finite_stream_equality`](../lean/PRNG/FiniteSupport.lean#L65)
- [`PRNG.FiniteSupport.hash_collision`](../lean/PRNG/FiniteSupport.lean#L54)
- [`PRNG.FiniteSupport.image_card_le`](../lean/PRNG/FiniteSupport.lean#L17)
- [`PRNG.FiniteSupport.support_event`](../lean/PRNG/FiniteSupport.lean#L26)
- [`PRNG.FiniteSupport.support_tv_lower_bound`](../lean/PRNG/FiniteSupport.lean#L39)
- [`PRNG.FiniteSupport.truncated_output_collision`](../lean/PRNG/FiniteSupport.lean#L68)
- [`PRNG.FiniteSupport.uniform_event`](../lean/PRNG/FiniteSupport.lean#L21)

## FlowMSE

Full finite seed-law mean-bias and MSE guarantees using every marginal and every ordered off-diagonal time-pair total-variation distance to the reference product law. No Markov or stationarity assumption; diagnostics do not automatically bound these distances.

[Source intégrale](../lean/PRNG/FlowMSE.lean)

- [`PRNG.FlowMSE.cross_bound`](../lean/PRNG/FlowMSE.lean#L94)
- [`PRNG.FlowMSE.diagonal_bound`](../lean/PRNG/FlowMSE.lean#L76)
- [`PRNG.FlowMSE.marginal_bias`](../lean/PRNG/FlowMSE.lean#L43)
- [`PRNG.FlowMSE.mean_bias_bound`](../lean/PRNG/FlowMSE.lean#L50)
- [`PRNG.FlowMSE.mse_all_pairs_bound`](../lean/PRNG/FlowMSE.lean#L150)
- [`PRNG.FlowMSE.mse_expansion`](../lean/PRNG/FlowMSE.lean#L123)
- [`PRNG.FlowMSE.rectangle_product_bounds`](../lean/PRNG/FlowMSE.lean#L11)

## HistogramCamouflage

Total variation is invariant under bijective relabeling, including distance to the finite uniform law. An explicit four-state permutation reduces a normalized coarse Pearson discrepancy from 1 to 0 while full-state total variation stays 1/2. Neither statistical p-values nor a real PRNG implementation are certified.

[Source intégrale](../lean/PRNG/HistogramCamouflage.lean)

- [`PRNG.HistogramCamouflage.coarse_law_becomes_uniform`](../lean/PRNG/HistogramCamouflage.lean#L44)
- [`PRNG.HistogramCamouflage.coarse_pearson_before_after`](../lean/PRNG/HistogramCamouflage.lean#L56)
- [`PRNG.HistogramCamouflage.distance_uniform_invariant`](../lean/PRNG/HistogramCamouflage.lean#L31)
- [`PRNG.HistogramCamouflage.full_distance_stays_half`](../lean/PRNG/HistogramCamouflage.lean#L50)
- [`PRNG.HistogramCamouflage.tv_invariant`](../lean/PRNG/HistogramCamouflage.lean#L20)
- [`PRNG.HistogramCamouflage.uniform_invariant`](../lean/PRNG/HistogramCamouflage.lean#L26)

## HistogramCounterexample

Explicit three-seed law with estimator variance 1/24 and a positive-probability balanced histogram; exact transition counts/rows and polynomial giving gap 5/6. Refutes the historical universal chi-square/gap variance bound.

[Source intégrale](../lean/PRNG/HistogramCounterexample.lean)

- [`PRNG.HistogramCounterexample.balanced_seed_chiSquare_zero`](../lean/PRNG/HistogramCounterexample.lean#L45)
- [`PRNG.HistogramCounterexample.balanced_seed_counts`](../lean/PRNG/HistogramCounterexample.lean#L43)
- [`PRNG.HistogramCounterexample.balanced_seed_positive_probability`](../lean/PRNG/HistogramCounterexample.lean#L53)
- [`PRNG.HistogramCounterexample.balanced_transition_counts`](../lean/PRNG/HistogramCounterexample.lean#L60)
- [`PRNG.HistogramCounterexample.balanced_transition_gap`](../lean/PRNG/HistogramCounterexample.lean#L76)
- [`PRNG.HistogramCounterexample.balanced_transition_polynomial`](../lean/PRNG/HistogramCounterexample.lean#L73)
- [`PRNG.HistogramCounterexample.balanced_transition_rows`](../lean/PRNG/HistogramCounterexample.lean#L64)
- [`PRNG.HistogramCounterexample.estimates_exact`](../lean/PRNG/HistogramCounterexample.lean#L38)
- [`PRNG.HistogramCounterexample.historical_variance_bound_false`](../lean/PRNG/HistogramCounterexample.lean#L80)
- [`PRNG.HistogramCounterexample.seed_variance_exact`](../lean/PRNG/HistogramCounterexample.lean#L49)

## KernelControlBias

Exact bias identity and total-variation bound when an innovation is centered with an approximate conditional kernel. The underlying sampling law is unchanged. No empirical kernel-error bound or asymptotic approximation is supplied.

[Source intégrale](../lean/PRNG/KernelControlBias.lean)

- [`PRNG.KernelControlBias.conditional_bias_bound`](../lean/PRNG/KernelControlBias.lean#L28)
- [`PRNG.KernelControlBias.conditional_centering_bias`](../lean/PRNG/KernelControlBias.lean#L9)

## LCGRecovery

Kernel-evaluated exhaustive certificate for all 2047 low-bit differences and universal injectivity of two exact consecutive high-bit outputs for the V2.03 constants. Not the counter/Feistel engine.

[Source intégrale](../lean/PRNG/LCGRecovery.lean)

- [`PRNG.LCGRecovery.gap_certificate`](../lean/PRNG/LCGRecovery.lean#L29)
- [`PRNG.LCGRecovery.gap_certificate_parts`](../lean/PRNG/LCGRecovery.lean#L23)
- [`PRNG.LCGRecovery.minimum_witness`](../lean/PRNG/LCGRecovery.lean#L41)
- [`PRNG.LCGRecovery.ordered_collision_impossible`](../lean/PRNG/LCGRecovery.lean#L45)
- [`PRNG.LCGRecovery.two_outputs_injective`](../lean/PRNG/LCGRecovery.lean#L69)

## LagBlindSpot

Four equally likely two-bit seeds, repeated with period two. Exact uniform marginals and independent pair laws at every odd lag coexist with MSE and variance 1/8 for every positive even horizon. Lag two is a deterministic copy. This is a finite-law counterexample, not a measured defect in Montmory or Threefry.

[Source intégrale](../lean/PRNG/LagBlindSpot.lean)

- [`PRNG.LagBlindSpot.average_two_bits`](../lean/PRNG/LagBlindSpot.lean#L83)
- [`PRNG.LagBlindSpot.bit_parity`](../lean/PRNG/LagBlindSpot.lean#L40)
- [`PRNG.LagBlindSpot.every_odd_lag_pair_exact`](../lean/PRNG/LagBlindSpot.lean#L62)
- [`PRNG.LagBlindSpot.iid_variance_inflation`](../lean/PRNG/LagBlindSpot.lean#L105)
- [`PRNG.LagBlindSpot.lag_two_copy`](../lean/PRNG/LagBlindSpot.lean#L68)
- [`PRNG.LagBlindSpot.law_ext`](../lean/PRNG/LagBlindSpot.lean#L16)
- [`PRNG.LagBlindSpot.marginal_exact`](../lean/PRNG/LagBlindSpot.lean#L43)
- [`PRNG.LagBlindSpot.mean_exact`](../lean/PRNG/LagBlindSpot.lean#L90)
- [`PRNG.LagBlindSpot.mse_exact`](../lean/PRNG/LagBlindSpot.lean#L95)
- [`PRNG.LagBlindSpot.opposite_parity_pair_exact`](../lean/PRNG/LagBlindSpot.lean#L50)
- [`PRNG.LagBlindSpot.sum_even_horizon`](../lean/PRNG/LagBlindSpot.lean#L71)
- [`PRNG.LagBlindSpot.variance_exact`](../lean/PRNG/LagBlindSpot.lean#L100)

## LawOperations

Finite pushforward and product laws, with exact expectation identities. No assumption of generator independence is inserted.

[Source intégrale](../lean/PRNG/LawOperations.lean)

- [`PRNG.FiniteLaw.expectation_bind`](../lean/PRNG/LawOperations.lean#L31)
- [`PRNG.FiniteLaw.expectation_map`](../lean/PRNG/LawOperations.lean#L43)
- [`PRNG.FiniteLaw.expectation_point`](../lean/PRNG/LawOperations.lean#L26)
- [`PRNG.FiniteLaw.expectation_product`](../lean/PRNG/LawOperations.lean#L49)
- [`PRNG.FiniteLaw.expectation_sum`](../lean/PRNG/LawOperations.lean#L61)

## MarkovDrawBudget

Geometric covariance envelope connected to integer budgets, bias allowance and comparisons with distinct before/after covariance rates. Exact numerical parameter witnesses show that stronger dependence can erase a marginal variance gain. Empirical gaps are not covariance certificates.

[Source intégrale](../lean/PRNG/MarkovDrawBudget.lean)

- [`PRNG.MarkovDrawBudget.amplitude_nonneg`](../lean/PRNG/MarkovDrawBudget.lean#L13)
- [`PRNG.MarkovDrawBudget.amplitude_positive`](../lean/PRNG/MarkovDrawBudget.lean#L18)
- [`PRNG.MarkovDrawBudget.control_budget_formula`](../lean/PRNG/MarkovDrawBudget.lean#L52)
- [`PRNG.MarkovDrawBudget.corrected_budget_no_more`](../lean/PRNG/MarkovDrawBudget.lean#L70)
- [`PRNG.MarkovDrawBudget.correlation_erases_gain_example`](../lean/PRNG/MarkovDrawBudget.lean#L89)
- [`PRNG.MarkovDrawBudget.correlation_penalty_example`](../lean/PRNG/MarkovDrawBudget.lean#L83)
- [`PRNG.MarkovDrawBudget.geometric_variance_bound`](../lean/PRNG/MarkovDrawBudget.lean#L23)
- [`PRNG.MarkovDrawBudget.planned_mse_bound`](../lean/PRNG/MarkovDrawBudget.lean#L37)
- [`PRNG.MarkovDrawBudget.same_rate_example`](../lean/PRNG/MarkovDrawBudget.lean#L77)
- [`PRNG.MarkovDrawBudget.same_rate_gain_formula`](../lean/PRNG/MarkovDrawBudget.lean#L59)

## MarkovOptimization

Injective encoding of transition pairs and equality of finite histogram counts; uniform propagation identity; exact proof that appending negatives then truncating to the original length adds no antithetic samples. No floating-point/runtime guarantee.

[Source intégrale](../lean/PRNG/MarkovOptimization.lean)

- [`PRNG.MarkovOptimization.encoded_count_eq`](../lean/PRNG/MarkovOptimization.lean#L20)
- [`PRNG.MarkovOptimization.full_length_antithetic_noop`](../lean/PRNG/MarkovOptimization.lean#L39)
- [`PRNG.MarkovOptimization.pair_code_injective`](../lean/PRNG/MarkovOptimization.lean#L11)
- [`PRNG.MarkovOptimization.uniform_propagation_row_sum`](../lean/PRNG/MarkovOptimization.lean#L33)

## MeanSquareSampling

Exact finite joint-law MSE of an average, complete cross-moment row bounds, the uncorrelated special case, and the connection to conservative control corrections. No independence or covariance estimate is inferred from diagnostic scores.

[Source intégrale](../lean/PRNG/MeanSquareSampling.lean)

- [`PRNG.MeanSquareSampling.average_error`](../lean/PRNG/MeanSquareSampling.lean#L12)
- [`PRNG.MeanSquareSampling.average_preserves_mean`](../lean/PRNG/MeanSquareSampling.lean#L20)
- [`PRNG.MeanSquareSampling.mse_covariance_allowance`](../lean/PRNG/MeanSquareSampling.lean#L78)
- [`PRNG.MeanSquareSampling.mse_double_sum`](../lean/PRNG/MeanSquareSampling.lean#L30)
- [`PRNG.MeanSquareSampling.mse_row_bound`](../lean/PRNG/MeanSquareSampling.lean#L46)
- [`PRNG.MeanSquareSampling.mse_uncorrelated_bound`](../lean/PRNG/MeanSquareSampling.lean#L61)
- [`PRNG.MeanSquareSampling.robust_control_average`](../lean/PRNG/MeanSquareSampling.lean#L93)

## MixerCollision

Four concrete 64-bit inputs map to word 7 under the counter-engine final mixer; proves noninjectivity in the natural-number word model. Does not verify the full 2066-preimage mantissa count.

[Source intégrale](../lean/PRNG/MixerCollision.lean)

- [`PRNG.MixerCollision.distinct_word_inputs`](../lean/PRNG/MixerCollision.lean#L35)
- [`PRNG.MixerCollision.four_preimages`](../lean/PRNG/MixerCollision.lean#L24)
- [`PRNG.MixerCollision.mixer_not_injective`](../lean/PRNG/MixerCollision.lean#L30)

## MomentReduction

Exact second-moment identity and reduction of sample-variance and kurtosis formulas from stated joint moment identities. The derivation of those identities from IID replicates is not included.

[Source intégrale](../lean/PRNG/MomentReduction.lean)

- [`PRNG.MomentReduction.relative_variance_reduction`](../lean/PRNG/MomentReduction.lean#L49)
- [`PRNG.MomentReduction.sample_variance_moment_reduction`](../lean/PRNG/MomentReduction.lean#L16)
- [`PRNG.MomentReduction.variance_second_moment`](../lean/PRNG/MomentReduction.lean#L10)

## NonNormalChain

Four-state shift-and-fair-bit transition operator: two steps equal uniform averaging, while a centered observable is nonzero after one step. No separate spectral theorem is imported.

[Source intégrale](../lean/PRNG/NonNormalChain.lean)

- [`PRNG.NonNormalChain.average_preserved`](../lean/PRNG/NonNormalChain.lean#L22)
- [`PRNG.NonNormalChain.centered_two_steps`](../lean/PRNG/NonNormalChain.lean#L26)
- [`PRNG.NonNormalChain.firstBit_centered`](../lean/PRNG/NonNormalChain.lean#L29)
- [`PRNG.NonNormalChain.one_step_nonzero`](../lean/PRNG/NonNormalChain.lean#L31)
- [`PRNG.NonNormalChain.two_steps_average`](../lean/PRNG/NonNormalChain.lean#L17)
- [`PRNG.NonNormalChain.zero_factor_bound_false`](../lean/PRNG/NonNormalChain.lean#L34)

## OverlapCovariance

Four invariant-subspace identities for the written overlapping-pair covariance operator. The covariance derivation, eigenspace dimensions/completeness and limiting distribution are not formalized.

[Source intégrale](../lean/PRNG/OverlapCovariance.lean)

- [`PRNG.OverlapCovariance.antisymmetric_eigen_zero`](../lean/PRNG/OverlapCovariance.lean#L24)
- [`PRNG.OverlapCovariance.constant_eigen_zero`](../lean/PRNG/OverlapCovariance.lean#L16)
- [`PRNG.OverlapCovariance.doubly_centered_eigen_one`](../lean/PRNG/OverlapCovariance.lean#L44)
- [`PRNG.OverlapCovariance.symmetric_eigen_two`](../lean/PRNG/OverlapCovariance.lean#L34)

## PallasArithmetic

Exact specialized carry for x*(1+2*(x mod 2)), x<2^32, and injectivity of tiled addresses. Natural-number model; no JAX/XLA or native TPU execution proof.

[Source intégrale](../lean/PRNG/PallasArithmetic.lean)

- [`PRNG.PallasArithmetic.specialized_high_bound`](../lean/PRNG/PallasArithmetic.lean#L22)
- [`PRNG.PallasArithmetic.specialized_product_exact`](../lean/PRNG/PallasArithmetic.lean#L13)
- [`PRNG.PallasArithmetic.tiled_index_injective`](../lean/PRNG/PallasArithmetic.lean#L29)

## Pearson

Pearson statistic nonnegativity, zero characterization with strictly positive expectations, expansions, frequency scaling and empirical L1 discrepancy bound. Expected statistic q-1 is conditional on explicit count moments. No chi-square convergence, p-value calibration or unknown stream-law bound.

[Source intégrale](../lean/PRNG/Pearson.lean)

- [`PRNG.Pearson.expansion`](../lean/PRNG/Pearson.lean#L29)
- [`PRNG.Pearson.expectation_from_count_moments`](../lean/PRNG/Pearson.lean#L62)
- [`PRNG.Pearson.frequency_identity`](../lean/PRNG/Pearson.lean#L49)
- [`PRNG.Pearson.l1_squared_le_uniform_pearson`](../lean/PRNG/Pearson.lean#L84)
- [`PRNG.Pearson.nonneg`](../lean/PRNG/Pearson.lean#L12)
- [`PRNG.Pearson.uniform_expansion`](../lean/PRNG/Pearson.lean#L38)
- [`PRNG.Pearson.zero_iff`](../lean/PRNG/Pearson.lean#L15)

## PredictableControl

Exact conditional kernels give centered innovations and unbiased corrections with coefficients determined by the conditioning state. Independent-pilot and finite-path mean-preservation results, a one-transition conditional MSE bound, and preservation of the raw-trace pushforward by a postprocessing interface. No claim that a fitted Markov matrix is exact, that successive PRNG outputs are independent, or that local gains imply a whole-path variance gain.

[Source intégrale](../lean/PRNG/PredictableControl.lean)

- [`PRNG.PredictableControl.conditional_mse_gain`](../lean/PRNG/PredictableControl.lean#L64)
- [`PRNG.PredictableControl.expectation_joint`](../lean/PRNG/PredictableControl.lean#L18)
- [`PRNG.PredictableControl.independent_pilot_preserves_mean`](../lean/PRNG/PredictableControl.lean#L49)
- [`PRNG.PredictableControl.innovation_centered`](../lean/PRNG/PredictableControl.lean#L29)
- [`PRNG.PredictableControl.path_control_zero`](../lean/PRNG/PredictableControl.lean#L87)
- [`PRNG.PredictableControl.path_preserves_mean`](../lean/PRNG/PredictableControl.lean#L101)
- [`PRNG.PredictableControl.predictable_control_zero`](../lean/PRNG/PredictableControl.lean#L33)
- [`PRNG.PredictableControl.predictable_preserves_mean`](../lean/PRNG/PredictableControl.lean#L40)
- [`PRNG.PredictableControl.raw_trace_law_preserved`](../lean/PRNG/PredictableControl.lean#L114)

## RadarDiagnostics

Finite real correlation energy, Cauchy-Schwarz, scaling and PSLR/absolute-amplitude ISLR bounds. The ratio upper bounds require explicit sidelobe bounds. Includes the algebraic fs-squared difference between periodogram scales; no FFT, spectral-density normalization or radar/sonar performance certification.

[Source intégrale](../lean/PRNG/RadarDiagnostics.lean)

- [`PRNG.RadarDiagnostics.correlation_cauchy_schwarz`](../lean/PRNG/RadarDiagnostics.lean#L25)
- [`PRNG.RadarDiagnostics.correlation_scale`](../lean/PRNG/RadarDiagnostics.lean#L29)
- [`PRNG.RadarDiagnostics.energy_nonneg`](../lean/PRNG/RadarDiagnostics.lean#L22)
- [`PRNG.RadarDiagnostics.islr_nonneg`](../lean/PRNG/RadarDiagnostics.lean#L44)
- [`PRNG.RadarDiagnostics.peak_nonneg`](../lean/PRNG/RadarDiagnostics.lean#L37)
- [`PRNG.RadarDiagnostics.periodogram_scale_relation`](../lean/PRNG/RadarDiagnostics.lean#L69)
- [`PRNG.RadarDiagnostics.pslr_le_islr`](../lean/PRNG/RadarDiagnostics.lean#L47)
- [`PRNG.RadarDiagnostics.pslr_nonneg`](../lean/PRNG/RadarDiagnostics.lean#L41)
- [`PRNG.RadarDiagnostics.ratio_bounds`](../lean/PRNG/RadarDiagnostics.lean#L54)
- [`PRNG.RadarDiagnostics.zero_energy_convention`](../lean/PRNG/RadarDiagnostics.lean#L65)
- [`PRNG.RadarDiagnostics.zero_lag_energy`](../lean/PRNG/RadarDiagnostics.lean#L19)

## ReplicatedEstimates

Exact descriptive mean, sample-variance and MSE formulas, affine transformation and bias invisible to variance. Replicates need not be Gaussian or independent for these identities.

[Source intégrale](../lean/PRNG/ReplicatedEstimates.lean)

- [`PRNG.ReplicatedEstimates.centered_sum_zero`](../lean/PRNG/ReplicatedEstimates.lean#L35)
- [`PRNG.ReplicatedEstimates.constant_mse`](../lean/PRNG/ReplicatedEstimates.lean#L101)
- [`PRNG.ReplicatedEstimates.constant_variance_zero`](../lean/PRNG/ReplicatedEstimates.lean#L96)
- [`PRNG.ReplicatedEstimates.mean_affine`](../lean/PRNG/ReplicatedEstimates.lean#L27)
- [`PRNG.ReplicatedEstimates.mse_variance_bias`](../lean/PRNG/ReplicatedEstimates.lean#L84)
- [`PRNG.ReplicatedEstimates.sampleVariance_affine`](../lean/PRNG/ReplicatedEstimates.lean#L49)
- [`PRNG.ReplicatedEstimates.sampleVariance_nonneg`](../lean/PRNG/ReplicatedEstimates.lean#L42)
- [`PRNG.ReplicatedEstimates.sampleVariance_shift`](../lean/PRNG/ReplicatedEstimates.lean#L63)
- [`PRNG.ReplicatedEstimates.squared_error_decomposition`](../lean/PRNG/ReplicatedEstimates.lean#L68)
- [`PRNG.ReplicatedEstimates.zero_variance_positive_mse`](../lean/PRNG/ReplicatedEstimates.lean#L107)

## RiskConditioning

Conditional integration preserves the original loss-event probabilities and Expected Shortfall hinge objective, including quantile atoms. Exact conditional MSE gains for fixed-threshold statistics and event-variance formula. Averaging losses before measuring risk can understate risk; an inclusive-tail-mean counterexample is verified. No Gaussian copula, floating-point implementation or adaptive quantile-error theorem is certified.

[Source intégrale](../lean/PRNG/RiskConditioning.lean)

- [`PRNG.RiskConditioning.averaging_losses_underestimates`](../lean/PRNG/RiskConditioning.lean#L92)
- [`PRNG.RiskConditioning.collapsed_loss_risk_example`](../lean/PRNG/RiskConditioning.lean#L100)
- [`PRNG.RiskConditioning.conditional_event_probability`](../lean/PRNG/RiskConditioning.lean#L11)
- [`PRNG.RiskConditioning.conditional_quantile_minimizes`](../lean/PRNG/RiskConditioning.lean#L30)
- [`PRNG.RiskConditioning.event_removed_variance`](../lean/PRNG/RiskConditioning.lean#L68)
- [`PRNG.RiskConditioning.event_variance`](../lean/PRNG/RiskConditioning.lean#L49)
- [`PRNG.RiskConditioning.hinge_of_mean_le`](../lean/PRNG/RiskConditioning.lean#L80)
- [`PRNG.RiskConditioning.inclusive_tail_is_different`](../lean/PRNG/RiskConditioning.lean#L109)
- [`PRNG.RiskConditioning.risk_objective_preserved`](../lean/PRNG/RiskConditioning.lean#L23)
- [`PRNG.RiskConditioning.tail_mse_gain`](../lean/PRNG/RiskConditioning.lean#L42)

## Threefry

BitVec32 inverse of the ARX mix for the archived rotations, injectivity of key additions and of the 20-round 64-bit block with explicit subkeys. The 32-bit XOR fold has a collision; block injectivity does not certify the folded PRNG or cryptographic quality. Threefry is credited to Random123.

[Source intégrale](../lean/PRNG/Threefry.lean)

- [`PRNG.Threefry.add_key_injective`](../lean/PRNG/Threefry.lean#L64)
- [`PRNG.Threefry.block20_injective`](../lean/PRNG/Threefry.lean#L99)
- [`PRNG.Threefry.group_mix_injective`](../lean/PRNG/Threefry.lean#L78)
- [`PRNG.Threefry.mix_injective`](../lean/PRNG/Threefry.lean#L56)
- [`PRNG.Threefry.rotate_inverse_general`](../lean/PRNG/Threefry.lean#L21)
- [`PRNG.Threefry.rotation_inverse`](../lean/PRNG/Threefry.lean#L40)
- [`PRNG.Threefry.stages_injective`](../lean/PRNG/Threefry.lean#L89)
- [`PRNG.Threefry.unmix_mix`](../lean/PRNG/Threefry.lean#L53)
- [`PRNG.Threefry.xor_cancel`](../lean/PRNG/Threefry.lean#L14)
- [`PRNG.Threefry.xor_fold_collision`](../lean/PRNG/Threefry.lean#L105)

## TimeBudget

Exact telescoping sum and finite upper bound for alpha/[t(t+1)] error budgets. Pointwise concentration and infinite-time probability arguments are not derived.

[Source intégrale](../lean/PRNG/TimeBudget.lean)

- [`PRNG.TimeBudget.finite_budget_bound`](../lean/PRNG/TimeBudget.lean#L20)
- [`PRNG.TimeBudget.telescoping_budget`](../lean/PRNG/TimeBudget.lean#L9)

## TransitionFlow

Empirical transition row/column counts, endpoint cancellation, coordinate and total-variation bounds. This identity is not evidence of stochastic mixing.

[Source intégrale](../lean/PRNG/TransitionFlow.lean)

- [`PRNG.TransitionFlow.column_sum`](../lean/PRNG/TransitionFlow.lean#L31)
- [`PRNG.TransitionFlow.endpoint_coordinate_bound`](../lean/PRNG/TransitionFlow.lean#L49)
- [`PRNG.TransitionFlow.endpoint_identity`](../lean/PRNG/TransitionFlow.lean#L39)
- [`PRNG.TransitionFlow.endpoint_l1_bound`](../lean/PRNG/TransitionFlow.lean#L54)
- [`PRNG.TransitionFlow.normalized_flow_bound`](../lean/PRNG/TransitionFlow.lean#L64)
- [`PRNG.TransitionFlow.row_sum`](../lean/PRNG/TransitionFlow.lean#L23)

## VarianceBounds

Finite weighted geometric sums and the variance bound derived from an explicit covariance identity and decay assumptions. Establishing these from a genuine chain or an operator norm is outside this module.

[Source intégrale](../lean/PRNG/VarianceBounds.lean)

- [`PRNG.VarianceBounds.covariance_variance_bound`](../lean/PRNG/VarianceBounds.lean#L37)
- [`PRNG.VarianceBounds.gap_rewrite`](../lean/PRNG/VarianceBounds.lean#L58)
- [`PRNG.VarianceBounds.geometric_bound`](../lean/PRNG/VarianceBounds.lean#L20)
- [`PRNG.VarianceBounds.geometric_identity`](../lean/PRNG/VarianceBounds.lean#L12)
- [`PRNG.VarianceBounds.weighted_geometric_bound`](../lean/PRNG/VarianceBounds.lean#L27)

## WideMultiply

Exact natural-number decomposition of portable 16-bit partial products, high-word quotient and bounds on t/u for 16-bit limbs. No whole-program compiler equivalence.

[Source intégrale](../lean/PRNG/WideMultiply.lean)

- [`PRNG.WideMultiply.high_eq_quotient`](../lean/PRNG/WideMultiply.lean#L26)
- [`PRNG.WideMultiply.intermediate_bounds`](../lean/PRNG/WideMultiply.lean#L32)
- [`PRNG.WideMultiply.low_part_bound`](../lean/PRNG/WideMultiply.lean#L23)
- [`PRNG.WideMultiply.partial_product_decomposition`](../lean/PRNG/WideMultiply.lean#L12)

</details>
