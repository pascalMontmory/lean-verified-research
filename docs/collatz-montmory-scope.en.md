# Collatz–Montmory: verified maps, rebounds and bounds

[Detailed French account](collatz-montmory-scope.md) · [57-declaration catalogue](collatz-montmory.md) · [Verification receipt](../verification/latest.json)

Six new modules formalize exact parts of the archived Collatz–Montmory work.
They do not certify every statement in the originating manuscripts. All
assumptions remain explicit in the Lean theorem types.

## The two iteration conventions

Time bounds use $T(n)=n/2$ for even $n$, and $T(n)=(3n+1)/2$ for odd $n$.
The odd-only map $U$ removes all powers of two from $3n+1$. A terminating
recursive definition computes this odd part. Lean proves that, for an odd
start, $U(n)$ is the first subsequent odd value of the $T$ orbit, including
evenness of every intermediate value.

The proofs also establish positivity, exact power-of-two factorization,
nondivisibility of $U(n)$ by three, and descent for $n>1$ when at least two
powers of two are removed. Neither map is asserted to decrease at every step.

## An exact finite certificate for bound 89

Every start in **1 through 89 reaches 1 within 73 iterations of $T$**. Start 73
first reaches 1 at step 73, so this uniform bound is attained. If a positive
orbit first enters the set $n\le 89$ at step $k$, it reaches 1 by step $k+73$.
The assertion that every orbit enters that set is neither assumed nor proved.

These are ordinary Lean-kernel evaluations using `decide`, linked by a theorem
to the mathematical reachability predicate. They do not rely on Python data or
unchecked native evaluation. The number 73 counts $T$ iterations, not odd-only
jumps and not steps of the unaccelerated $3n+1$ convention.

Source: [BoundCertificates](../lean/CollatzMontmory/BoundCertificates.lean).

## Other exact results

| Family | Verified content |
| --- | --- |
| [BoundChange](../lean/CollatzMontmory/BoundChange.lean) | First-hit uniqueness, existence from a reachability witness, monotonicity in the bound, concatenation and suffix identities. Score corrections and min/max bounds for pair scores. |
| [Rebounds](../lean/CollatzMontmory/Rebounds.lean) | Rising and halving blocks tied to actual $T$ iterates, their composition, an exact descent criterion, and universal descents in two specified residue classes. |
| [ArithmeticMemory](../lean/CollatzMontmory/ArithmeticMemory.lean) | The affine memory formula along actual trajectories, its congruence, necessary coefficient crossing for descent, and an upper bound on a non-descending start when the coefficient has crossed. |
| [FilteredNormalization](../lean/CollatzMontmory/FilteredNormalization.lean) | Finite filtered-count bounds, a conditional limit-product theorem, relative-density bounds, a local Hardy–Littlewood algebraic identity and uniform finite-product reduction. |

For $n+1=2^\ell u$, the block formula is
$T^j(n)+1=3^j2^{\ell-j}u$ for $0\le j\le \ell$. If additionally
$3^\ell u=2^d m+1$, then $T^{\ell+d}(n)=m$ and
$2^{\ell+d}m+2^\ell=3^\ell(n+1)$. To interpret these as maximal rising and falling
blocks, use positive $\ell ,d$ and odd $u,m$. The identities themselves have the
weaker hypotheses stated in their types.

The certified residue-class descents are $T^{2}(n)<n$ for $n>1$, $n\equiv1\pmod4$,
and $T^{4}(n)<n$ for $n\equiv3\pmod{16}$. These classes do not cover every odd integer.

With $\varepsilon_k=T^k(n)\bmod2$, the memory recurrence is
$s_{0}=Q_{0}=0$, $s_{k+1}=s_k+\varepsilon_k$, $Q_{k+1}=3^{\varepsilon_k}Q_k+\varepsilon_k2^k$. Lean proves:

$$
2^kT^k(n)=3^{s_k}n+Q_k.
$$

If $3^{s_k}<2^k$ but $T^k(n)\ge n$, then:

$$
n\le\left\lfloor\frac{Q_k}{2^k-3^{s_k}}\right\rfloor.
$$

This trajectory-dependent necessary condition does not
eliminate every candidate or guarantee that coefficient crossing occurs.

For scores, the exact correction is
$\frac{L}{t+\Delta}-\frac Lt=-\frac{L\Delta}{t(t+\Delta)}$, with nonzero denominators. Under $L\ge 0$, $t>0$,
$\Delta \ge 0$, the first-order remainder is nonnegative and at most $L\Delta^2/t^3$.
The specialization $L=\log_2 n$ requires its corresponding hypotheses.

## What remains outside the verification

The limit normalization says: if $N/P\to\rho$, $P/A\to H$, and $P$ is eventually
nonzero, then $N/A\to\rho H$. Reading $H=2C_2$, $A(x)=x/(\log x)^2$ does not prove either
input limit. The proposed numerical value or existence of $C_{\mathrm{Montmory}}$ is not
established. This filtered coefficient is distinct from the twin-prime series
$M$ in the Montmory/Riemann area.

No proof is asserted of global Collatz convergence, a unique fundamental role
for 89, limiting entrance/score laws, or decorrelation from twin primality.
The earlier [Farey module](montmory-riemann.md#collatzfarey) proves integer
identities and bounds; the large stopping-time transfer involving external
computations and logarithmic enclosures remains outside the complete Lean proof.

These are formalizations of classical arithmetic, not claims of mathematical
priority. See [Bernstein–Lagarias](https://websites.umich.edu/lagarias/doc/bernstein.pdf)
for the convention and parity coding, and
[Rozier–Terracol, version 5](https://arxiv.org/abs/2502.00948v5) for related
coefficient/stopping-time research. Those papers are not imported as axioms.

Run `python3 scripts/verify.py` with the pinned dependencies to rebuild the
proofs and audit their axioms. The [source index](../provenance/collatz-montmory-sources.json)
identifies the inspected manuscripts separately. Historical Securaw/OTS/Bitcoin
receipts do not cover these new files.
