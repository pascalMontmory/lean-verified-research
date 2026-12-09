# TACM: three extensions checked in Lean

[Version française détaillée](prng-research-extensions.md) · [Theorem catalogue](prng-tacm.md) · [Verification receipt](../verification/latest.json)

This update adds **27 declarations in three modules** to Pascal Montmory's PRNG
and Monte Carlo diagnostic project. It provides exact finite counterexamples and
a sufficient certificate for comparing workload errors. It does not establish
that any existing PRNG implementation is superior.

![Analytical illustration of the three results](figures/prng-research-extensions.svg)

[PDF figure](figures/prng-research-extensions.pdf). These are analytical
illustrations of the formal models, not measured PRNG performance. The central
panel uses coefficients $a=\cos\theta$, $b=\sin\theta$, so the 45° point is the
normalized sum. The optional [rendering script](../tools/prng_research_figure.py)
uses Python and Matplotlib; it is not part of the proof checker.

## Independent pairs at all odd lags do not ensure decreasing MSE

Draw two independent fair bits $A,B$ once, then repeat $A,B,A,B,\ldots$.
Every output is fair. At any fixed time and every odd lag, the two-output law is
exactly the product of two fair Bernoulli laws. Yet, for every positive integer
$m$, the average over $N = 2m$ outputs is $(A+B)/2$, and:

```math
\mathbb E[\bar X_{2m}]=1/2,\qquad
\operatorname{MSE}(\bar X_{2m};1/2)=\operatorname{Var}(\bar X_{2m})=1/8.
```

The MSE is $m$ times the IID reference $1/(4N)$. Lag two detects an exact copy.
The statement concerns population pair laws over the four equally likely seeds;
it does not assert that every realized trajectory passes empirical serial tests.
It also does not assume pairwise independence at even lags.

Source: [LagBlindSpot.lean](../lean/PRNG/LagBlindSpot.lean), especially
`every_odd_lag_pair_exact`, `lag_two_copy`, `mse_exact`, and
`iid_variance_inflation`.

## Certify combinations using cross-moments

For two workload errors on a finite seed law, write
$R(a,b)=\mathbb E[(ae_0+be_1)^2]$. Define the old-minus-new second-moment differences
$A=\Delta\mathbb E[e_0^2]$, $B=\Delta\mathbb E[e_0e_1]$, and $C=\Delta\mathbb E[e_1^2]$. Lean proves:

```math
A\ge0,\ C\ge0,\ AC-B^2\ge0
\quad\Longrightarrow\quad
R_{\mathrm{new}}(a,b)\le R_{\mathrm{old}}(a,b)
\quad\text{for all real }a,b.
```

These are uncentered error moments, so bias is included. Normality and
independence between the two errors are not required. The interpretation as
combinations of integrands requires a linear estimator, such as a Monte Carlo
average on the same stream.

Conservative bounds also suffice: $0\le\underline A\le A$, $0\le\underline C\le C$,
$\vert B\vert \le\overline B$, and $\overline B^2\le\underline A\,\underline C$. The construction of valid
simultaneous bounds from sampled data is outside this formalization. Raw sample
moments do not automatically certify the underlying population moments.

The exact counterexample compares errors $(U,V)$ with $(3U/4,3U/4)$, where $U,V$
are independent uniform signs. All errors are unbiased:

| Workload | Old MSE | New MSE |
| --- | ---: | ---: |
| First | 1 | 9/16 |
| Second | 1 | 9/16 |
| Sum | 2 | 9/4 |

Source: [BenchmarkSpan.lean](../lean/PRNG/BenchmarkSpan.lean), especially
`all_combinations_improve`, `robust_quadratic_certificate`,
`both_benchmarks_improve`, and `sum_workload_worsens`.
The certificate concerns the span of the two specified errors, not all
integrands, horizons, or seed models. The witness is an error model, not an
implementation claim about Montmory or Threefry.

## A permutation can perfect a coarse histogram without reducing full TV

Lean proves invariance of total variation under bijective relabeling, including
distance to a finite uniform law. Consider the distribution $(1/2,1/2,0,0)$ on
four values, with bins $\{0,1\}$ and $\{2,3\}$. Swapping outputs $1$ and $2$ gives:

| Quantity | Before | After |
| --- | --- | --- |
| Full law | $(1/2,1/2,0,0)$ | $(1/2,0,1/2,0)$ |
| Two-bin law | $(1,0)$ | $(1/2,1/2)$ |
| Normalized coarse Pearson discrepancy | 1 | 0 |
| TV to the uniform four-value law | 1/2 | 1/2 |

Pearson here means $\sum_i(p_i-q_i)^2/q_i$ on exact probabilities, not a p-value.
The result concerns a fixed bijection of the entire output space. It does not
cover transformations using additional randomness or state, and does not imply
that bijective mixers are useless for other criteria.

Source: [HistogramCamouflage.lean](../lean/PRNG/HistogramCamouflage.lean),
especially `distance_uniform_invariant` and `coarse_pearson_before_after`.

## Contribution and verification scope

These formal developments were added to this project on 9 December 2026.
The originating manuscript studies seed-conditioned replicated estimator
variances and their calibration; its exact source is indexed in the
[provenance record](../provenance/prng-tacm-sources.json). These proofs do not
verify the entire manuscript, its experiments, or its asymptotic calibration.

The mathematical tools are classical. Positive-semidefinite matrix criteria are
covered by [Boyd and Vandenberghe, *Convex Optimization*](https://web.stanford.edu/~boyd/cvxbook/).
Total-variation invariance is covered by [Devroye and Lugosi, chapter 5](https://luc.devroye.org/webbooktable.html).
Serial PRNG tests have an established literature, including
[L'Ecuyer, Simard and Wegenkittl (2002)](https://www.iro.umontreal.ca/~lecuyer/myftp/papers/serial.pdf).
Using Monte Carlo simulations to evaluate PRNGs also predates this project;
see [Coddington (1993), revised version](https://arxiv.org/abs/cond-mat/9309017v2).
These references do not imply that their authors supplied or endorsed the
specific witnesses here. The bibliography is not an exhaustive priority search;
no worldwide novelty is claimed.

All 27 declarations, including supporting lemmas, enter the complete Lean
rebuild and axiom audit. Run `python3 scripts/verify.py` after installing the
pinned dependencies. The [receipt](../verification/latest.json) records the
checked source hashes and axiom dependencies. These new files have no coverage
under the historical Securaw/OpenTimestamps/Bitcoin receipts preserved in this
repository.
