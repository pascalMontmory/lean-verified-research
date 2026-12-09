# Certified simulation budgets

[Français and full equations](monte-carlo-draw-budget.md) · [Lean catalogue](prng-tacm.md) · [Verification](../verification/latest.json)

Six modules add **57 declarations** connecting finite-law MSE bounds to
integer simulation counts, dependence, bias and cost. The mathematical tools
are classical; formalization here does not establish scientific novelty.

## The budget

Given a justified envelope $\operatorname{MSE}\le A/n$ and squared-error
tolerance $\delta>0$, Lean proves that the smallest positive integer
satisfying that envelope is:

$$
n_{\min}=\max\!\left(1,\left\lceil\frac A\delta\right\rceil\right).
$$

To match the old certified tolerance $A_0/N$, use:

```math
M=\max(1,\lceil N A_1/A_0\rceil),\qquad N>0,\ A_0>0.
```

This compares error bounds, not unknown actual errors. With unbiased,
uncorrelated replications, variance $V$ and certified gain $G$, the ratio is
$(V-G)/V$. $V=10$, $G=9$ and $N=1000$ yield $M=100$ in an exact Lean example.
This is not a measured or certified production speedup.

For dependent observations, [MeanSquareSampling](../lean/PRNG/MeanSquareSampling.lean)
derives the exact MSE double sum from the actual finite joint law:

$$
\operatorname{MSE}(\bar X,a)
=\frac1{n^2}\sum_{i,j}\mathbb E[(X_i-a)(X_j-a)].
$$

A bound $A$ on every complete cross-moment row yields $A/n$.
Its control-correction theorem combines the existing gain $\ell^2/u$
with an explicit allowance for the corrected
off-diagonal moments. Independence is never inferred from PRNG diagnostics.

[DrawBudget](../lean/PRNG/DrawBudget.lean) proves sufficiency, minimality for
the envelope, rounding and a probability guarantee: choosing $\delta=\alpha\varepsilon^2$ gives
$\Pr(|\mathrm{error}|\ge\varepsilon)\le\alpha$ by Chebyshev. Budgets are fixed before production sampling;
data-dependent stopping is outside these results.

## Markov dependence and conditional integration

[MarkovDrawBudget](../lean/PRNG/MarkovDrawBudget.lean) connects the existing
geometric covariance bound to the amplitude

$$
A(v,r)=v\frac{1+r}{1-r},\qquad 0\le r<1.
$$

The
variance identity, weights and covariance envelope are explicit premises,
not consequences of a fitted spectral gap. Before/after rates can differ.
Exact parameter examples with $N=1000$, old $v=10$, new $v=1$ and old $r=1/3$
give budgets $100$, $950$ and $1950$ for new $r=1/3$, $9/10$ and $19/20$ respectively.
They illustrate envelope arithmetic, not constructed production generators.

If the absolute bias is bounded by $B$ and $B^2<\delta$, the variance budget uses
$\delta-B^2$. A measured mean or variance alone does not provide these bounds.

[ConditionalAveraging](../lean/PRNG/ConditionalAveraging.lean) proves the
classical finite conditional Monte Carlo decomposition, with $X$ the conditioning state:

$$
\operatorname{MSE}(f,a)=\operatorname{MSE}(\mathbb E[f\mid X],a)
+\mathbb E[\operatorname{Var}(f\mid X)].
$$

The removed conditional variance
is nonnegative and the mean is preserved. Exact conditional integration can
replace inner simulation when its computational cost is acceptable. A
one-observation gain does not imply a whole-chain gain.

## An exact failed route

[CoarseControlCounterexample](../lean/PRNG/CoarseControlCounterexample.lean)
constructs the four-state kernel

$$
K(i,j)=\frac1{40}+\frac9{10}\mathbf1_{j=3-i}.
$$

Lean checks
strictly positive entries, uniform invariance and detailed balance. Projecting
$f=(2,0,0,-2)$ onto the partition $\{0,1,2\}$, $\{3\}$ gives its exact conditional
mean $g=(2/3,2/3,2/3,-2)$.

| MSE for target zero; all relevant means remain zero | f | g |
| --- | ---: | ---: |
| One observation | 2 | 4/3 |
| Average of two consecutive observations | 1/10 | 7/15 |

Thus marginal improvement alone can produce a worse chain average. This
illustrates a known conditioning pitfall and motivates the covariance checks.
No novelty priority is claimed for either the mechanism or this witness.

## Work and raw draws

With baseline cost $c$, per-observation overhead $h$ and setup cost $S$, the exact
criterion is:

$$
S+M(c+h)<Nc\quad\Longleftrightarrow\quad S+Mh<(N-M)c.
$$

A sufficient condition includes the ceiling overhead. Raw PRNG counts instead compare
$Nd_0$ with $d_{\mathrm{setup}}+Md_1$. An observation can be a whole path, so fewer
observations do not automatically mean fewer raw words or lower runtime.

No deployed PRNG or API is modified or certified by these files. Floating-point
correctness, actual population moments and implementation costs remain to be
established for each application. Historical timestamp receipts do not cover
these new modules.

## Prior work

Control variates are classical: [Sandia, PyApprox](https://sandialabs.github.io/pyapprox/control_variate_analysis.html).
Markov martingale controls have established antecedents, including Henderson
and Glynn (2002), [paper and author summary](https://web.stanford.edu/~glynn/papers/2002/HendersonG02.html).
Geyer (1995), [Conditioning in Markov Chain Monte Carlo](https://www.tandfonline.com/doi/abs/10.1080/10618600.1995.10474672),
already explains that conditioning need not improve dependent averages.
McKeague and Wefelmeyer (2000), [Markov chain Monte Carlo and Rao–Blackwellization](https://www.columbia.edu/~im2131/ps/rao-black.pdf),
prove an asymptotic improvement for a specific transition-kernel operator under
reversibility. Our cell projection is a different operator and does not refute
their theorem. This targeted review is not an exhaustive novelty search.

The ten [risk-conditioning results](risk-conditioning.md) included in this release preserve loss-event probabilities and the Expected Shortfall objective, and exhibit an inclusive-tail-mean error when a quantile has an atom.
