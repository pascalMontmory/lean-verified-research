# Collatz–Montmory — catalogue Lean

[Accueil](../README.fr.md) · [Portée détaillée](collatz-montmory-scope.md) · [English](collatz-montmory-scope.en.md) · [Vérification](../verification/latest.json)

57 théorèmes et lemmes. Les domaines et hypothèses exacts sont ceux des types Lean. Aucune convergence globale de Collatz ni valeur numérique de C_Montmory n’est affirmée.

## ArithmeticMemory

Exact affine memory identity 2^k*T^k(n)=3^s*n+Q, with s and Q computed along the actual half-step orbit. Congruence, necessary coefficient crossing for descent, and the bound n<=Q/(2^k-3^s) on a non-descending trajectory when the denominator is positive. No logarithmic enclosure or external computational theorem is imported.

[Source intégrale](../lean/CollatzMontmory/ArithmeticMemory.lean)

- [`CollatzMontmory.descent_iff_affine`](../lean/CollatzMontmory/ArithmeticMemory.lean#L50)
- [`CollatzMontmory.descent_requires_crossing`](../lean/CollatzMontmory/ArithmeticMemory.lean#L64)
- [`CollatzMontmory.halfStep_affine`](../lean/CollatzMontmory/ArithmeticMemory.lean#L24)
- [`CollatzMontmory.no_descent_before_crossing`](../lean/CollatzMontmory/ArithmeticMemory.lean#L56)
- [`CollatzMontmory.non_descent_start_bound`](../lean/CollatzMontmory/ArithmeticMemory.lean#L70)
- [`CollatzMontmory.parityCount_le`](../lean/CollatzMontmory/ArithmeticMemory.lean#L17)
- [`CollatzMontmory.trajectory_affine`](../lean/CollatzMontmory/ArithmeticMemory.lean#L29)
- [`CollatzMontmory.trajectory_congruence`](../lean/CollatzMontmory/ArithmeticMemory.lean#L45)

## BoundCertificates

Ordinary Lean-kernel evaluation verifies that every start 1..89 reaches 1 in at most 73 half-step T iterations; start 73 attains that bound. An orbit entering <=89 at time k reaches 1 by k+73. The assertion that all starts enter <=89 is not assumed or proved.

[Source intégrale](../lean/CollatzMontmory/BoundCertificates.lean)

- [`CollatzMontmory.below89_certificate`](../lean/CollatzMontmory/BoundCertificates.lean#L28)
- [`CollatzMontmory.below89_firstHit`](../lean/CollatzMontmory/BoundCertificates.lean#L31)
- [`CollatzMontmory.bound89_sharp`](../lean/CollatzMontmory/BoundCertificates.lean#L42)
- [`CollatzMontmory.bound89_transfer`](../lean/CollatzMontmory/BoundCertificates.lean#L49)
- [`CollatzMontmory.reachesWithin_iff`](../lean/CollatzMontmory/BoundCertificates.lean#L12)

## BoundChange

Uniqueness, existence from a reachability witness, monotonicity, concatenation and suffix identities for first entrances below nested bounds. Exact score corrections, a nonnegative remainder bounded by L*d^2/t^3 under L>=0,t>0,d>=0, and pair-score min/max bounds. No assumption that every orbit reaches a bound.

[Source intégrale](../lean/CollatzMontmory/BoundChange.lean)

- [`CollatzMontmory.firstHit_at_zero`](../lean/CollatzMontmory/BoundChange.lean#L19)
- [`CollatzMontmory.firstHit_bound_order`](../lean/CollatzMontmory/BoundChange.lean#L33)
- [`CollatzMontmory.firstHit_concat`](../lean/CollatzMontmory/BoundChange.lean#L40)
- [`CollatzMontmory.firstHit_correction_bound`](../lean/CollatzMontmory/BoundChange.lean#L71)
- [`CollatzMontmory.firstHit_decomposition`](../lean/CollatzMontmory/BoundChange.lean#L55)
- [`CollatzMontmory.firstHit_entrance_bounds`](../lean/CollatzMontmory/BoundChange.lean#L29)
- [`CollatzMontmory.firstHit_of_reachable`](../lean/CollatzMontmory/BoundChange.lean#L22)
- [`CollatzMontmory.firstHit_suffix`](../lean/CollatzMontmory/BoundChange.lean#L60)
- [`CollatzMontmory.firstHit_unique`](../lean/CollatzMontmory/BoundChange.lean#L12)
- [`CollatzMontmory.orbit_add`](../lean/CollatzMontmory/BoundChange.lean#L8)
- [`CollatzMontmory.pair_score_bounds`](../lean/CollatzMontmory/BoundChange.lean#L103)
- [`CollatzMontmory.score_correction`](../lean/CollatzMontmory/BoundChange.lean#L77)
- [`CollatzMontmory.score_remainder`](../lean/CollatzMontmory/BoundChange.lean#L86)
- [`CollatzMontmory.score_remainder_bounds`](../lean/CollatzMontmory/BoundChange.lean#L91)
- [`CollatzMontmory.score_scaling`](../lean/CollatzMontmory/BoundChange.lean#L82)

## FilteredNormalization

Finite filtered twin-count bounds; a normalized-limit product theorem conditional on both stated limits and eventual nonzero base counts; relative-density bounds; exact Hardy-Littlewood local-factor algebra and uniform finite-product reduction. No proof of the existence or numerical value of C_Montmory, Hardy-Littlewood, or infinitely many twin primes.

[Source intégrale](../lean/CollatzMontmory/FilteredNormalization.lean)

- [`CollatzMontmory.conditional_normalized_limit`](../lean/CollatzMontmory/FilteredNormalization.lean#L22)
- [`CollatzMontmory.filtered_count_bounds`](../lean/CollatzMontmory/FilteredNormalization.lean#L9)
- [`CollatzMontmory.local_HL_factor`](../lean/CollatzMontmory/FilteredNormalization.lean#L43)
- [`CollatzMontmory.relative_limit_bounds`](../lean/CollatzMontmory/FilteredNormalization.lean#L31)
- [`CollatzMontmory.uniform_mixed_product`](../lean/CollatzMontmory/FilteredNormalization.lean#L50)

## OddDynamics

Total removal of powers of two, positive odd outputs, exact factorization and odd-only Collatz map U(n); nondivisibility by three and a sufficient descent condition. Positive half-step T trajectories. No global convergence.

[Source intégrale](../lean/CollatzMontmory/OddDynamics.lean)

- [`CollatzMontmory.halfStep_orbit_positive`](../lean/CollatzMontmory/OddDynamics.lean#L108)
- [`CollatzMontmory.halfStep_positive`](../lean/CollatzMontmory/OddDynamics.lean#L103)
- [`CollatzMontmory.oddStep_descends`](../lean/CollatzMontmory/OddDynamics.lean#L94)
- [`CollatzMontmory.oddStep_not_dvd_three`](../lean/CollatzMontmory/OddDynamics.lean#L84)
- [`CollatzMontmory.oddStep_of_factor`](../lean/CollatzMontmory/OddDynamics.lean#L78)
- [`CollatzMontmory.oddStep_pos_odd`](../lean/CollatzMontmory/OddDynamics.lean#L63)
- [`CollatzMontmory.oddStep_power_factor`](../lean/CollatzMontmory/OddDynamics.lean#L66)
- [`CollatzMontmory.stripTwos_factor`](../lean/CollatzMontmory/OddDynamics.lean#L46)
- [`CollatzMontmory.stripTwos_le`](../lean/CollatzMontmory/OddDynamics.lean#L23)
- [`CollatzMontmory.stripTwos_odd`](../lean/CollatzMontmory/OddDynamics.lean#L32)
- [`CollatzMontmory.stripTwos_pos_odd`](../lean/CollatzMontmory/OddDynamics.lean#L13)
- [`CollatzMontmory.stripTwos_pow_mul`](../lean/CollatzMontmory/OddDynamics.lean#L36)

## Rebounds

Exact rising and halving blocks tied to half-step Collatz iterates, their composition and affine descent criterion. The odd-only map is proved to be the first subsequent odd value of the half-step orbit. Universal descents for n=1 mod 4 with n>1 and n=3 mod 16. No primality inference or global descent.

[Source intégrale](../lean/CollatzMontmory/Rebounds.lean)

- [`CollatzMontmory.descent_mod_four`](../lean/CollatzMontmory/Rebounds.lean#L112)
- [`CollatzMontmory.descent_mod_sixteen`](../lean/CollatzMontmory/Rebounds.lean#L117)
- [`CollatzMontmory.halving_block`](../lean/CollatzMontmory/Rebounds.lean#L46)
- [`CollatzMontmory.oddStep_is_first_odd`](../lean/CollatzMontmory/Rebounds.lean#L82)
- [`CollatzMontmory.odd_factor_orbit`](../lean/CollatzMontmory/Rebounds.lean#L57)
- [`CollatzMontmory.peak_even`](../lean/CollatzMontmory/Rebounds.lean#L37)
- [`CollatzMontmory.peak_value`](../lean/CollatzMontmory/Rebounds.lean#L33)
- [`CollatzMontmory.rebound_affine_identity`](../lean/CollatzMontmory/Rebounds.lean#L97)
- [`CollatzMontmory.rebound_block`](../lean/CollatzMontmory/Rebounds.lean#L89)
- [`CollatzMontmory.rebound_descent_iff`](../lean/CollatzMontmory/Rebounds.lean#L106)
- [`CollatzMontmory.rising_block`](../lean/CollatzMontmory/Rebounds.lean#L8)
- [`CollatzMontmory.rising_prefix_odd`](../lean/CollatzMontmory/Rebounds.lean#L24)
