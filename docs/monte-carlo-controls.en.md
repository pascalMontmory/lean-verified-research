# Monte Carlo corrections that retain the raw PRNG stream

[Detailed French account](monte-carlo-controls.md) · [Lean catalogue](prng-tacm.md) · [Verification receipt](../verification/latest.json)

Four modules add **33 theorem and lemma declarations**. They optimize an
expectation estimator under the same sampling law. They do not modify a PRNG,
certify a deployed API or establish a universal performance improvement.

## A conservative gain certificate

For $F_b=F-bZ$ and a fixed real coefficient, Lean proves:

$$
\mathbb E[F_b]=\mathbb E[F]-b\mathbb E[Z],\qquad
\operatorname{MSE}(F_b,a)=\operatorname{MSE}(F,a)-2bC+b^2V,
$$

where $C=\mathbb E[(F-a)Z]$, $V=\mathbb E[Z^2]$.
If $\mathbb E[Z]=0$, the mean is preserved and $C=\mathbb E[FZ]$ is independent of the unknown
target. This preserves unbiasedness when the original estimator is unbiased;
it does not repair an existing generator or model bias.

Given valid bounds $0\le \ell \le C$, $V\le u$, $u>0$, choosing $b=\ell /u$ guarantees
$\operatorname{MSE}(F_b,a)\le\operatorname{MSE}(F,a)-\ell^2/u$. The same bound holds for variance when the control
is centered. This weight minimizes the conservative quadratic upper bound,
not necessarily the actual variance with unknown moments. `safeWeight` falls
back to zero when its sign conditions fail. Empirical moments are not silently
treated as certified bounds.

For a fixed implemented coefficient $b\ge 0$ with `|b-ℓ/u|≤ε`, the upper bound
becomes $\operatorname{MSE}(F,a)-\ell^2/u+u\varepsilon^2$. This covers coefficient error in real arithmetic,
not the complete floating-point implementation.

The work-normalized certificate says: if `B≤A-G`, $c>0$, $h\ge 0$ and
$Ah<G(c+h)$, then $B(c+h)<Ac$. It compares variance times cost; it measures
no runtime and does not prove a $1/N$ variance law.

Source: [CertifiedControl](../lean/PRNG/CertifiedControl.lean).

## Conditional controls and finite paths

For an actual conditional kernel $K$, the innovation
$Z(x,y)=g(x,y)-\mathbb E_{K(x)}[g(x,Y)]$ has conditional mean zero. A coefficient depending
on $x$, which may encode the whole past, preserves the expectation. No
stationarity assumption is needed. An independent-pilot theorem explicitly
requires a product law; distinct seeds do not establish that independence.

Lean also proves zero mean for sums of such corrections along a finite path
with the stated transition laws. A conditional one-transition MSE improvement
does not imply a whole-path variance improvement. The aggregate correction
requires its own moment certificate, including cross-time dependence.

The raw-trace projection lemma concerns a formal interface that attaches an
estimate while retaining the complete raw trace. It is not a source audit of
an external API. A corrected mean is not a replacement loss distribution for
VaR or other quantiles.

Source: [PredictableControl](../lean/PRNG/PredictableControl.lean).

## Kernel error and counterexamples

If centering uses $L$ while transitions follow $K$, the bias is exactly
$\mathbb E[b(X)(\mathbb E_Lg-\mathbb E_Kg)]$. For $l(x)\le g(x,y)\le r(x)$, its magnitude is bounded by
$\mathbb E[\vert b(X)\vert (r(X)-l(X))\operatorname{TV}(L(X),K(X))]$. Neither an empirical transition matrix
nor an uncalibrated error estimate establishes this bound's hypotheses.

Source: [KernelControlBias](../lean/PRNG/KernelControlBias.lean).

Exact four-seed examples use independent signs $U,V$. $F=3U+V$ has mean zero
and variance 10; subtracting $3U$ retains mean zero and reduces variance to 1.
The conservative bounds $\ell =u=2$ give a certified variance of at most 8 with
coefficient 1. These are mathematical witnesses, not measured engine gains.

A failed adaptive choice is also verified: $F=Z=U$, $b=U+1$ produces constant
`-1`. Its variance is zero but its expectation changes from 0 to -1.

Source: [ControlExamples](../lean/PRNG/ControlExamples.lean).

Control variates and martingale controls are classical; see
[PyApprox's analysis](https://sandialabs.github.io/pyapprox/control_variate_analysis.html)
and [Henderson–Glynn (2002)](https://web.stanford.edu/~glynn/papers/2002/HendersonG02.html).
The contribution here is a formal certificate package with explicit centering,
moment, coefficient-error, cost and kernel-error conditions. No worldwide
priority is asserted. Historical Securaw/OTS/Bitcoin receipts do not cover the
new modules. Implementation experiments are separate from the Lean proofs.
