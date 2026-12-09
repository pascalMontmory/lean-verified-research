# Premiers jumeaux filtrés — transfert exact

[Accueil](../README.fr.md) · [English overview](../README.md) · [Vérification](../verification/latest.json)

50 théorèmes. Les types Lean définissent les domaines et hypothèses exacts.

50 théorèmes retrouvés dans une branche locale des travaux du 2 novembre 2026, repris sans modification mathématique. Aucune preuve de l’infinitude des premiers jumeaux, de Hardy–Littlewood, de Collatz ou de la constante 0,107983974916. Le corollaire utilisant Inselmann conserve explicitement `InselmannLowerInput` comme hypothèse.

## Crible, comptage et limites conditionnelles

### Un crible fini exact

Pour $z\ge2$, $z<n$ et $n+2\le z^2$ :

$$
\begin{aligned}
&n\text{ et }n+2\text{ sont premiers}\\
&\quad\Longleftrightarrow\quad
\forall q\le z\text{ premier},\quad q\nmid n\ \text{et}\ q\nmid(n+2).
\end{aligned}
$$

La borne $n+2\le z^2$ est une hypothèse essentielle du crible exact.
[Lean : twin_iff_survives](../lean/Transfer/Basic.lean#L31).

### Erreur de reconstruction pondérée

Sur un ensemble fini, si $|a_j-\tilde a_j|\le\varepsilon$ pour tout $j$ :

$$
\left|\sum_jw_ja_j-\sum_jw_j\tilde a_j\right|
\le\varepsilon\sum_j|w_j|.
$$

[Lean : reconstruction_error](../lean/Transfer/Basic.lean#L115).

### Un temps de coupure fixé donne un support fini

Pour la convention accélérée $T(n)=n/2$ si $n$ est pair et
$T(n)=(3n+1)/2$ sinon, atteindre $[0,B]$ en $t$ étapes implique :

$$
n\le B\,2^t.
$$

Ainsi, un filtre imposant un temps d'entrée au plus $H$ a au plus $B2^H$
entiers admissibles, et son comptage de jumeaux $N_H(X)$ satisfait :

$$
\lim_{X\to\infty}\frac{N_H(X)\log^2X}{X}=0.
$$

[Lean : firstHit_start_bound](../lean/Transfer/SparseThreshold.lean#L36) ·
[Lean : boundedRawFilter_normalized_zero](../lean/Transfer/SparseThreshold.lean#L187).

Les résultats à temps non borné demandent des hypothèses supplémentaires
sur les orbites ou leurs exceptions. Aucun de ces théorèmes ne démontre
l'infinitude des nombres premiers jumeaux.

## Catalogue exhaustif des preuves

Les formules ci-dessus donnent une lecture mathématique des résultats principaux. Le catalogue conserve les **50 déclarations**, leurs hypothèses exactes, leurs références et leurs limites. Il comprend aussi les lemmes intermédiaires et les contre-exemples. La notation de cette page ne remplace pas le type Lean.

<details>
<summary>Ouvrir les 50 déclarations et leurs sources Lean</summary>

## Basic

Exact finite prime sieve, twin-prime counting, separation and reconstruction identities; residue injectivity and counterexample to reconstructing joint counts from local marginals.

[Source intégrale](../lean/Transfer/Basic.lean)

- [`TwinTransfer.conditional_coefficient`](../lean/Transfer/Basic.lean#L165)
- [`TwinTransfer.different_joint_counts`](../lean/Transfer/Basic.lean#L160)
- [`TwinTransfer.filtered_twin_count_eq_sieve`](../lean/Transfer/Basic.lean#L47)
- [`TwinTransfer.prime_of_no_small_prime_divisor`](../lean/Transfer/Basic.lean#L21)
- [`TwinTransfer.prod_indicators`](../lean/Transfer/Basic.lean#L62)
- [`TwinTransfer.reconstruction_error`](../lean/Transfer/Basic.lean#L115)
- [`TwinTransfer.residue_summary_card`](../lean/Transfer/Basic.lean#L138)
- [`TwinTransfer.residue_summary_injective`](../lean/Transfer/Basic.lean#L131)
- [`TwinTransfer.same_local_marginals`](../lean/Transfer/Basic.lean#L154)
- [`TwinTransfer.sum_by_summary`](../lean/Transfer/Basic.lean#L73)
- [`TwinTransfer.twin_iff_survives`](../lean/Transfer/Basic.lean#L31)
- [`TwinTransfer.two_block_separation`](../lean/Transfer/Basic.lean#L84)

## CollatzCutoff

Finite decision horizon and equivalence of the rational raw Collatz score with a logarithmic score. No assumption of the full Collatz conjecture.

[Source intégrale](../lean/Transfer/CollatzCutoff.lean)

- [`TwinTransfer.firstHit_time_pos`](../lean/Transfer/CollatzCutoff.lean#L42)
- [`TwinTransfer.integer_score_iff_log_score`](../lean/Transfer/CollatzCutoff.lean#L50)
- [`TwinTransfer.rawFilter_iff_bounded`](../lean/Transfer/CollatzCutoff.lean#L31)
- [`TwinTransfer.score_time_bound`](../lean/Transfer/CollatzCutoff.lean#L22)

## Interpolation

Exact counting polynomial, degree, primality link, interpolation uniqueness and a missing joint-term counterexample.

[Source intégrale](../lean/Transfer/Interpolation.lean)

- [`TwinTransfer.interpolation_missing_joint_term`](../lean/Transfer/Interpolation.lean#L100)
- [`TwinTransfer.interpolation_unique`](../lean/Transfer/Interpolation.lean#L83)
- [`TwinTransfer.sample_polynomials`](../lean/Transfer/Interpolation.lean#L75)
- [`TwinTransfer.sievePolynomial_degree`](../lean/Transfer/Interpolation.lean#L46)
- [`TwinTransfer.sievePolynomial_eval_one`](../lean/Transfer/Interpolation.lean#L54)
- [`TwinTransfer.sievePolynomial_eval_zero`](../lean/Transfer/Interpolation.lean#L34)
- [`TwinTransfer.sievePolynomial_eval_zero_twins`](../lean/Transfer/Interpolation.lean#L60)
- [`TwinTransfer.survival_on_primeTests`](../lean/Transfer/Interpolation.lean#L20)
- [`TwinTransfer.violationCount_eq_zero`](../lean/Transfer/Interpolation.lean#L29)

## Limits

Uniform cutoff-transfer and truncation-error statements under their explicit approximation and limit hypotheses.

[Source intégrale](../lean/Transfer/Limits.lean)

- [`TwinTransfer.cutoff_error_bound`](../lean/Transfer/Limits.lean#L40)
- [`TwinTransfer.uniform_cutoff_transfer`](../lean/Transfer/Limits.lean#L10)

## SparseThreshold

Fixed-horizon support bounds, zero normalized limits and conditional power-saving consequences. The Inselmann source theorem remains an explicit hypothesis, not a proved Lean result here.

[Source intégrale](../lean/Transfer/SparseThreshold.lean)

- [`TwinTransfer.boundedRawFilter_count_le`](../lean/Transfer/SparseThreshold.lean#L49)
- [`TwinTransfer.boundedRawFilter_normalized_zero`](../lean/Transfer/SparseThreshold.lean#L187)
- [`TwinTransfer.boundedRawFilter_support`](../lean/Transfer/SparseThreshold.lean#L43)
- [`TwinTransfer.collatzStep_pos`](../lean/Transfer/SparseThreshold.lean#L16)
- [`TwinTransfer.count_le_small_add_exceptions`](../lean/Transfer/SparseThreshold.lean#L107)
- [`TwinTransfer.criticalScore_bounds`](../lean/Transfer/SparseThreshold.lean#L149)
- [`TwinTransfer.fast_hit_log_bound`](../lean/Transfer/SparseThreshold.lean#L68)
- [`TwinTransfer.firstHit_start_bound`](../lean/Transfer/SparseThreshold.lean#L36)
- [`TwinTransfer.iterate_collatz_pos`](../lean/Transfer/SparseThreshold.lean#L20)
- [`TwinTransfer.le_twice_collatzStep`](../lean/Transfer/SparseThreshold.lean#L10)
- [`TwinTransfer.log_sq_div_rpow_tendsto_zero`](../lean/Transfer/SparseThreshold.lean#L159)
- [`TwinTransfer.natural_power_bound_negligible`](../lean/Transfer/SparseThreshold.lean#L177)
- [`TwinTransfer.negligible_of_exception_bound`](../lean/Transfer/SparseThreshold.lean#L132)
- [`TwinTransfer.orbitLower_of_multiplicative`](../lean/Transfer/SparseThreshold.lean#L253)
- [`TwinTransfer.power_saving_negligible`](../lean/Transfer/SparseThreshold.lean#L164)
- [`TwinTransfer.rawFilter_log_bound`](../lean/Transfer/SparseThreshold.lean#L96)
- [`TwinTransfer.raw_twins_negligible_from_orbit_input`](../lean/Transfer/SparseThreshold.lean#L300)
- [`TwinTransfer.raw_twins_zero_from_inselmann`](../lean/Transfer/SparseThreshold.lean#L289)
- [`TwinTransfer.raw_twins_zero_of_power_exceptions`](../lean/Transfer/SparseThreshold.lean#L203)
- [`TwinTransfer.sparseOrbitLower_of_inselmann_input`](../lean/Transfer/SparseThreshold.lean#L272)
- [`TwinTransfer.sqrt_three_log_rate`](../lean/Transfer/SparseThreshold.lean#L246)
- [`TwinTransfer.start_le_iterate_scale`](../lean/Transfer/SparseThreshold.lean#L28)
- [`TwinTransfer.supercritical_raw_twins_zero`](../lean/Transfer/SparseThreshold.lean#L228)

</details>
