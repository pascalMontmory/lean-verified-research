# PRNG et TACM — catalogue Lean

[Accueil](../README.fr.md) · [English overview](../README.md) · [Vérification](../verification/latest.json)

145 théorèmes. Les types Lean définissent les domaines et hypothèses exacts.

Ce catalogue porte uniquement sur les énoncés Lean ci-dessous. La [matrice de couverture TACM](tacm-coverage.md) distingue les formules vérifiées, les contre-exemples et les parties encore non formalisées. Il ne certifie aucun PRNG comme aléatoire, indépendant ou sûr.

## Allocation

Continuous positive allocation: square certificate, global lower bound, attained budget and objective. The variance objective, independence and unbiasedness are not inferred from diagnostic scores.

[Source intégrale](../lean/PRNG/Allocation.lean)

- [`PRNG.Allocation.allocation_budget_bound`](../lean/PRNG/Allocation.lean#L28)
- [`PRNG.Allocation.allocation_minimum_bound`](../lean/PRNG/Allocation.lean#L49)
- [`PRNG.Allocation.allocation_square_certificate`](../lean/PRNG/Allocation.lean#L19)
- [`PRNG.Allocation.optimal_budget`](../lean/PRNG/Allocation.lean#L63)
- [`PRNG.Allocation.optimal_objective`](../lean/PRNG/Allocation.lean#L77)

## CalibrationIntervals

Finite partition-of-[0,1] CDF identity for randomized discrete PIT. The actual atom probabilities and conditional independent uniform randomization must be supplied; no PRNG independence theorem.

[Source intégrale](../lean/PRNG/CalibrationIntervals.lean)

- [`PRNG.CalibrationIntervals.clippedMass_identity`](../lean/PRNG/CalibrationIntervals.lean#L23)
- [`PRNG.CalibrationIntervals.cumulative_partition`](../lean/PRNG/CalibrationIntervals.lean#L50)
- [`PRNG.CalibrationIntervals.intervalCDF_bounds`](../lean/PRNG/CalibrationIntervals.lean#L42)
- [`PRNG.CalibrationIntervals.randomized_pit_mixture`](../lean/PRNG/CalibrationIntervals.lean#L60)
- [`PRNG.CalibrationIntervals.weighted_intervalCDF`](../lean/PRNG/CalibrationIntervals.lean#L33)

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

## LCGRecovery

Kernel-evaluated exhaustive certificate for all 2047 low-bit differences and universal injectivity of two exact consecutive high-bit outputs for the V2.03 constants. Not the counter/Feistel engine.

[Source intégrale](../lean/PRNG/LCGRecovery.lean)

- [`PRNG.LCGRecovery.gap_certificate`](../lean/PRNG/LCGRecovery.lean#L29)
- [`PRNG.LCGRecovery.gap_certificate_parts`](../lean/PRNG/LCGRecovery.lean#L23)
- [`PRNG.LCGRecovery.minimum_witness`](../lean/PRNG/LCGRecovery.lean#L41)
- [`PRNG.LCGRecovery.ordered_collision_impossible`](../lean/PRNG/LCGRecovery.lean#L45)
- [`PRNG.LCGRecovery.two_outputs_injective`](../lean/PRNG/LCGRecovery.lean#L69)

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
