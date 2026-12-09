# Obstructions de complexité

[Accueil](../README.fr.md) · [English overview](../README.md) · [Vérification](../verification/latest.json)

62 théorèmes. Les formules, domaines et hypothèses exacts figurent dans les déclarations Lean liées ci-dessous.

Les descriptions de portée sont des aides de lecture. Le contrôle Lean porte sur le type exact de chaque théorème. Les numéros d’équations renvoient à leur contexte scientifique, sans certifier intégralement les publications sources.

Ce dossier vérifie des identités algébriques finies et des obstructions à des schémas restreints de test d’identité polynomiale. Il ne démontre ni P≠NP, ni VP≠VNP, ni des bornes inférieures générales pour les circuits.

## Identités exactes et obstructions

### Volumes binomiaux

Pour des entiers naturels, poser $V(s,r)=\sum_{i=0}^r\binom si$.
Le module démontre :

$$
\sum_{m=0}^R\binom{s+1}{m+1}V(s,m)=V(s,R)V(s,R+1),
$$

$$
\sum_{j=0}^R\binom sj V(s+1,j)=V(s,R)^2.
$$

[Lean : weightedVolume](../lean/Complexity/QuotaBallBinomialIdentity.lean#L31) ·
[Lean : weightedSquare](../lean/Complexity/QuotaBallBinomialIdentity.lean#L46).

### Obstruction à une reconstruction par projections

Sur un corps, pour des matrices de dimensions compatibles :

$$
Hu=0\quad\Longrightarrow\quad H(uv^{\mathsf T})G^{\mathsf T}=0.
$$

C'est le calcul de rang un formalisé. L'existence d'un vecteur dense $u$
dans un noyau commun et les conclusions complètes de complexité ne sont
pas cachées dans cette implication.
[Lean : rank_one_product](../lean/Complexity/SparseZeroCutoff.lean#L23) ·
[Lean : left_sketch_zero](../lean/Complexity/SparseZeroCutoff.lean#L28).

### Contribution locale à un seuil

Pour $r,t\in\mathbb N$, définir
$c(r,t)=\frac18\mathbf1_{r\le t}+\frac14\mathbf1_{r\le t+1}-\frac38\mathbf1_{r\le t+2}$.
Alors :

$$
c(r,t)=\begin{cases}
-3/8,&r=t+2,\\
-1/8,&r=t+1,\\
0,&\text{sinon},
\end{cases}
\qquad |c(r,t)|\le\frac38.
$$

[Lean : pair_local_cases](../lean/Complexity/PairBlockThreshold.lean#L41) ·
[Lean : abs_pair_local_le](../lean/Complexity/PairBlockThreshold.lean#L83).

Ces résultats sont des étapes algébriques et des contre-exemples précisément
délimités. Ils ne constituent pas une preuve de $\mathrm P\ne\mathrm{NP}$.

## Catalogue exhaustif des preuves

Les formules ci-dessus donnent une lecture mathématique des résultats principaux. Le catalogue conserve les **62 déclarations**, leurs hypothèses exactes, leurs références et leurs limites. Il comprend aussi les lemmes intermédiaires et les contre-exemples. La notation de cette page ne remplace pas le type Lean.

<details>
<summary>Ouvrir les 62 déclarations et leurs sources Lean</summary>

## AdaptiveBranchCounterexample

[Source intégrale](../lean/Complexity/AdaptiveBranchCounterexample.lean)

- [`AdaptiveBranchCounterexample.adaptive_transcripts_differ_on_pair`](../lean/Complexity/AdaptiveBranchCounterexample.lean#L32)
- [`AdaptiveBranchCounterexample.frozen_branch_agreement_does_not_imply_adaptive_agreement`](../lean/Complexity/AdaptiveBranchCounterexample.lean#L36)
- [`AdaptiveBranchCounterexample.frozen_branch_map_agrees_on_pair`](../lean/Complexity/AdaptiveBranchCounterexample.lean#L28)

## AffineBallQuotaObstruction

[Source intégrale](../lean/Complexity/AffineBallQuotaObstruction.lean)

- [`AffineBallQuotaObstruction.quota_pair_forces_midpoint_and_flip`](../lean/Complexity/AffineBallQuotaObstruction.lean#L14)

## CenteredVersatileLift

[Source intégrale](../lean/Complexity/CenteredVersatileLift.lean)

- [`CenteredVersatileLift.balanced_zero_count`](../lean/Complexity/CenteredVersatileLift.lean#L15)
- [`CenteredVersatileLift.centered_sign_covariance_factor`](../lean/Complexity/CenteredVersatileLift.lean#L40)
- [`CenteredVersatileLift.centered_sign_high`](../lean/Complexity/CenteredVersatileLift.lean#L35)
- [`CenteredVersatileLift.centered_sign_low`](../lean/Complexity/CenteredVersatileLift.lean#L31)
- [`CenteredVersatileLift.high_fiber_phase_mean`](../lean/Complexity/CenteredVersatileLift.lean#L25)
- [`CenteredVersatileLift.low_fiber_phase_mean`](../lean/Complexity/CenteredVersatileLift.lean#L20)

## DirectionObstruction

[Source intégrale](../lean/Complexity/DirectionObstruction.lean)

- [`DirectionObstruction.annihilating_coefficients`](../lean/Complexity/DirectionObstruction.lean#L90)
- [`DirectionObstruction.compressed_test_not_complete`](../lean/Complexity/DirectionObstruction.lean#L73)
- [`DirectionObstruction.gradient_on_axis`](../lean/Complexity/DirectionObstruction.lean#L38)
- [`DirectionObstruction.hessian_times_ones_zero`](../lean/Complexity/DirectionObstruction.lean#L43)
- [`DirectionObstruction.mixed_second_derivative_detects`](../lean/Complexity/DirectionObstruction.lean#L54)
- [`DirectionObstruction.witness_at_one`](../lean/Complexity/DirectionObstruction.lean#L20)
- [`DirectionObstruction.witness_degree_le_three`](../lean/Complexity/DirectionObstruction.lean#L59)
- [`DirectionObstruction.witness_nonzero`](../lean/Complexity/DirectionObstruction.lean#L27)
- [`DirectionObstruction.witness_on_axis`](../lean/Complexity/DirectionObstruction.lean#L34)

## LocalTreeLogOverhead

[Source intégrale](../lean/Complexity/LocalTreeLogOverhead.lean)

- [`LocalTreeLogOverhead.log_div_rpow_tendsto_zero`](../lean/Complexity/LocalTreeLogOverhead.lean#L17)
- [`LocalTreeLogOverhead.rpow_tendsto_atTop`](../lean/Complexity/LocalTreeLogOverhead.lean#L22)

## MedianAffineWalshQuota

[Source intégrale](../lean/Complexity/MedianAffineWalshQuota.lean)

- [`MedianAffineWalshQuota.loss_le_gap`](../lean/Complexity/MedianAffineWalshQuota.lean#L53)
- [`MedianAffineWalshQuota.loss_le_one`](../lean/Complexity/MedianAffineWalshQuota.lean#L102)
- [`MedianAffineWalshQuota.loss_nonneg`](../lean/Complexity/MedianAffineWalshQuota.lean#L47)
- [`MedianAffineWalshQuota.oddDenom_ge_seven`](../lean/Complexity/MedianAffineWalshQuota.lean#L38)
- [`MedianAffineWalshQuota.oddDenom_pos`](../lean/Complexity/MedianAffineWalshQuota.lean#L43)
- [`MedianAffineWalshQuota.oddDenom_succ`](../lean/Complexity/MedianAffineWalshQuota.lean#L34)
- [`MedianAffineWalshQuota.partialLoss_lt_one_seventh`](../lean/Complexity/MedianAffineWalshQuota.lean#L86)
- [`MedianAffineWalshQuota.product_ge_one_sub_sum`](../lean/Complexity/MedianAffineWalshQuota.lean#L116)
- [`MedianAffineWalshQuota.product_le_one`](../lean/Complexity/MedianAffineWalshQuota.lean#L160)
- [`MedianAffineWalshQuota.product_nonneg`](../lean/Complexity/MedianAffineWalshQuota.lean#L154)
- [`MedianAffineWalshQuota.ratioLowerBound_gt_three_fifths`](../lean/Complexity/MedianAffineWalshQuota.lean#L142)
- [`MedianAffineWalshQuota.ratioLowerBound_lt_one`](../lean/Complexity/MedianAffineWalshQuota.lean#L176)
- [`MedianAffineWalshQuota.telescoping_sum`](../lean/Complexity/MedianAffineWalshQuota.lean#L76)

## PairBlockThreshold

[Source intégrale](../lean/Complexity/PairBlockThreshold.lean)

- [`PairBlockThreshold.abs_pair_local_le`](../lean/Complexity/PairBlockThreshold.lean#L83)
- [`PairBlockThreshold.pair_local_cases`](../lean/Complexity/PairBlockThreshold.lean#L41)
- [`PairBlockThreshold.prod_sub_pow_eq_centered_expansion`](../lean/Complexity/PairBlockThreshold.lean#L24)

## QuadraticTreeGranularity

[Source intégrale](../lean/Complexity/QuadraticTreeGranularity.lean)

- [`QuadraticTreeGranularity.coefficient_lower_bound`](../lean/Complexity/QuadraticTreeGranularity.lean#L26)
- [`QuadraticTreeGranularity.gran_div_pow`](../lean/Complexity/QuadraticTreeGranularity.lean#L73)
- [`QuadraticTreeGranularity.gran_int_mul`](../lean/Complexity/QuadraticTreeGranularity.lean#L45)
- [`QuadraticTreeGranularity.gran_normalized_weighted_sum`](../lean/Complexity/QuadraticTreeGranularity.lean#L87)
- [`QuadraticTreeGranularity.gran_sum`](../lean/Complexity/QuadraticTreeGranularity.lean#L54)
- [`QuadraticTreeGranularity.gran_tree_sum`](../lean/Complexity/QuadraticTreeGranularity.lean#L99)
- [`QuadraticTreeGranularity.gran_weaken`](../lean/Complexity/QuadraticTreeGranularity.lean#L33)

## QuotaBallBinomialIdentity

[Source intégrale](../lean/Complexity/QuotaBallBinomialIdentity.lean)

- [`QuotaBallBinomialIdentity.V_next_row`](../lean/Complexity/QuotaBallBinomialIdentity.lean#L16)
- [`QuotaBallBinomialIdentity.V_succ`](../lean/Complexity/QuotaBallBinomialIdentity.lean#L12)
- [`QuotaBallBinomialIdentity.V_zero`](../lean/Complexity/QuotaBallBinomialIdentity.lean#L9)
- [`QuotaBallBinomialIdentity.weightedSquare`](../lean/Complexity/QuotaBallBinomialIdentity.lean#L46)
- [`QuotaBallBinomialIdentity.weightedVolume`](../lean/Complexity/QuotaBallBinomialIdentity.lean#L31)

## SparseZeroCutoff

[Source intégrale](../lean/Complexity/SparseZeroCutoff.lean)

- [`SparseZeroCutoff.left_sketch_zero`](../lean/Complexity/SparseZeroCutoff.lean#L28)
- [`SparseZeroCutoff.rank_one_product`](../lean/Complexity/SparseZeroCutoff.lean#L23)

## ThresholdAbelSummation

[Source intégrale](../lean/Complexity/ThresholdAbelSummation.lean)

- [`ThresholdAbelSummation.abel_identity`](../lean/Complexity/ThresholdAbelSummation.lean#L25)
- [`ThresholdAbelSummation.abs_weighted_sum_le_boundary`](../lean/Complexity/ThresholdAbelSummation.lean#L46)
- [`ThresholdAbelSummation.prefixSum_succ`](../lean/Complexity/ThresholdAbelSummation.lean#L20)
- [`ThresholdAbelSummation.sum_weight_differences`](../lean/Complexity/ThresholdAbelSummation.lean#L36)

## ThresholdQuadraticRankBound

[Source intégrale](../lean/Complexity/ThresholdQuadraticRankBound.lean)

- [`ThresholdQuadraticRankBound.bit_covariance_bound`](../lean/Complexity/ThresholdQuadraticRankBound.lean#L56)
- [`ThresholdQuadraticRankBound.flat_spectrum_sum_bound`](../lean/Complexity/ThresholdQuadraticRankBound.lean#L25)

## TransferEncodingObstructions

[Source intégrale](../lean/Complexity/TransferEncodingObstructions.lean)

- [`TransferEncodingObstructions.edge_tagging_breaks_cancellation`](../lean/Complexity/TransferEncodingObstructions.lean#L19)
- [`TransferEncodingObstructions.mixed_length_expression_not_identically_zero`](../lean/Complexity/TransferEncodingObstructions.lean#L30)
- [`TransferEncodingObstructions.mixed_lengths_cancel_at_one`](../lean/Complexity/TransferEncodingObstructions.lean#L24)
- [`TransferEncodingObstructions.mixed_lengths_nonzero_at_two`](../lean/Complexity/TransferEncodingObstructions.lean#L27)
- [`TransferEncodingObstructions.scalar_path_cancellation`](../lean/Complexity/TransferEncodingObstructions.lean#L14)

</details>
