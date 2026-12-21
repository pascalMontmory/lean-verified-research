# Verified Lean Research

**1316 theorems · 186 modules · 14 research areas**

[Français](README.fr.md) · [Verification report](verification/latest.json) · [Timestamp evidence](timestamps/README.md) · [Citation](CITATION.cff)

A versioned collection of mathematical statements and proofs developed in
Pascal Montmory’s research projects. Each published theorem was recompiled with
Lean 4.8.0 and audited for its axiom dependencies on **17 December 2026**.

The statements, domains and hypotheses in the Lean sources define the exact
scope of each result. Formal verification alone does not establish physical
validity, experimental confirmation, financial profitability or originality.

**Research note · 21 December 2026** — [Positive radial minima of three exponentials](docs/radial-minima/positive-radial-minima.pdf) · [Source and SymPy checks](docs/radial-minima/). This note is separate from the Lean catalogue.

**16 December 2026 supplement** — [Twenty-seven additional Lean theorems on expected and worst-case costs, cost transfer, logarithmic growth and optimal bounds](docs/ecdlp-obstructions.md) have a [separate verification report](supplements/ecdlp/verification/latest.json). They are outside the main collection.

## Verification status

| Check | Result and evidence |
| --- | --- |
| Project compilation | **186 / 186 modules passed**, in a fresh build directory — [log](verification/build.log) |
| Theorem audit | **1316 / 1316 passed** — [axiom reports](verification/axioms.txt) |
| Allowed axioms | Only `propext`, `Classical.choice` and `Quot.sound` |
| Lean | `4.8.0`, compiler commit `df668f00e6c0` |
| Mathlib | Pinned to `b5eba595428809e96f3ed113bc7ba776c5f801ac` |
| Reproducibility | [Verification procedure](docs/reproduction.md) · [GitHub Actions](https://github.com/pascalMontmory/lean-verified-research/actions/workflows/verify.yml) |

The verifier rejects `sorry`, `admit`, `native_decide`, added axioms, missing
theorem reports and source changes during verification. The full receipt records
source hashes, dependency revisions, compiler identity and per-theorem axioms.

## Research catalogue

| Area | Theorems | Catalogue and exact scope |
| --- | ---: | --- |
| Janus | 320 | [Statements and sources](docs/janus.md) |
| Schwarzschild–Hilbert | 77 | [Statements and sources](docs/schwarzschild-hilbert.md) |
| EnincaMath | 52 | [Statements and sources](docs/enincamath.md) |
| EnincaFinance | 54 | [Statements and sources](docs/eninca-finance.md) |
| EnincaVortex | 245 | [Statements and sources](docs/enincavortex.md) |
| Open contributions | 1 | [Statements and sources](docs/open-contributions.md) |
| Arithmetic series — Montmory/Riemann research | 30 | [Statements and sources](docs/montmory-riemann.md) |
| Spectral certificates | 25 | [Statements and sources](docs/spectral-transfer.md) |
| Complexity obstructions | 62 | [Statements and sources](docs/complexity.md) |
| Exact binary algebra | 9 | [Statements and sources](docs/binary-linear-algebra.md) |
| Filtered twin-prime transfer | 50 | [Statements and sources](docs/filtered-twin-primes.md) |
| PRNG, TACM and Monte Carlo | 317 | [Statements and sources](docs/prng-tacm.md) · [Coverage and remaining gaps](docs/tacm-coverage.md) |
| Collatz–Montmory: dynamics, bounds and conditional normalization | 57 | [Statements](docs/collatz-montmory.md) · [Exact scope](docs/collatz-montmory-scope.en.md) |
| ECDLP algebra and compression obstructions | 17 | [Statements and exact scope](docs/ecdlp-obstructions.md) |

The catalogues link every theorem to its source declaration. They retain the
original scope notes in English within a French navigation framework. Definitions
and supporting lemmas are included. The theorem count is an inventory count,
not a count of discoveries or a measure of mathematical significance.

Every project page now displays its main equations in mathematical notation, with hypotheses and direct proof links. The complete declaration catalogues remain available in expandable sections. [Every source folder has a Markdown guide, and every Lean file has a complete Markdown companion](lean/README.md), so readers can inspect statements and proofs without opening `.lean` files. The [verifier](scripts/README.md), [logs and receipt](verification/README.md) are also readable as Markdown. See [statement fidelity, witnesses and verification limits](docs/proof-scope.md).

**Research supplement** · [Circulation, latent heat and saturation](supplements/enincavortex/README.md) includes 143 separately checked Lean statements across six studies. These counts are separate from the tagged collection.

[Inlet vortex models, equations and Lean checks](supplements/enincavortex/coupled/README.md) · [One-page summary in French](supplements/enincavortex/coupled/ami-1.pdf). Independent research supplement.

## Vortex boundary conditions

The [77 additional results](docs/enincavortex.md) include a moving-boundary comparison with unequal tangential speeds and a fixed-wall model with equal tangential speeds despite differences in energy and pressure. The two models have different assumptions.

## Jeans time and vortex models

[Seven Jeans time results](docs/janus.md) quantify the density contrast required for a tenfold reduction in time. [Eighty-six vortex results](docs/enincavortex.md) cover caloric closure, dry intake and axial speed under prescribed conversion. The effect on tangential speed in a real intake vortex remains open.

## Janus update and recovered ECDLP lemmas

The 10 December update imports 39 integrated Janus declarations: matter cross-variation underdetermination, off-axis cylindrical transport, and a conditional radial scalar exchange law. The matter examples are explicitly defined audit models; they do not establish the full Janus theory. Seventeen recovered ECDLP algebra and obstruction lemmas are also included, without claiming a cryptanalytic speedup. [Janus formulas](docs/janus.md) · [ECDLP scope](docs/ecdlp-obstructions.md).

## Certified Monte Carlo draw budgets

[Six modules](docs/monte-carlo-draw-budget.en.md) add 57 declarations: integer sample budgets from finite MSE envelopes, complete covariance checks, bias and cost allowances, conditional integration of loss probabilities and Expected Shortfall, and an exact four-state counterexample to inferring whole-chain gains from marginal variance reduction. Classical prior work is identified; no scientific novelty or production speedup is claimed.

## Monte Carlo estimation with unchanged raw draws

[Four modules](docs/monte-carlo-controls.en.md) add 33 declarations: conservative control-variate gains, coefficient-error tolerance, conditional and finite-path mean preservation, kernel-error bias bounds, a work-normalized variance criterion and exact counterexamples. These optimize an estimator under explicit hypotheses; they do not certify a production implementation or change the PRNG.

## New Collatz formalizations

[Six modules](docs/collatz-montmory-scope.en.md) add 57 declarations on the odd-only map, exact rebound blocks, stopping-bound corrections, affine trajectory memory and conditional filtered-count normalization. Lean checks that every start from 1 through 89 reaches 1 within 73 half-step iterations, with equality at start 73. Global convergence and the proposed numerical value of C_Montmory are outside the verified claims.

## New PRNG diagnostic results

[Three proof-backed extensions](docs/prng-research-extensions.en.md) add 27 declarations: an odd-lag blind spot with non-decaying Monte Carlo error, a certificate for every linear combination of two workload errors, and a histogram-improving permutation that preserves full-state total variation. These are new formal developments in this project, using classical mathematics; no worldwide novelty or real-engine superiority is asserted.

## Reproduce the verification

Install Lean through Elan and Python 3.10 or later, then run:

```sh
git clone https://github.com/pascalMontmory/lean-verified-research.git
cd lean-verified-research/lean
lake exe cache get
cd ..
python3 scripts/verify.py
python3 timestamps/check_integrity.py
```

The toolchain and dependency revisions are fixed in `lean/lean-toolchain` and
`lean/lake-manifest.json`. The verifier rebuilds all project modules from source
in a new directory. It uses pinned compiled dependencies; it does not rebuild
Lean or all of Mathlib from scratch. See the [offline procedure and trust scope](docs/reproduction.md).

## Securaw, OpenTimestamps and Bitcoin

The [release manifest](timestamps/releases/v2026.12.17/manifest.json) has an [OpenTimestamps receipt](timestamps/releases/v2026.12.17/manifest.json.ots). Bitcoin confirmation requires separate verification.

Existing manifests, certificates and `.ots` receipts are preserved with their
original bytes. Their correspondence with the public files is independently
checkable using SHA-256. Bitcoin receipts were checked against both Blockstream
and Mempool on 9 December 2026.

| Evidence | Coverage |
| --- | --- |
| Four direct manifest OTS receipts | Historical versions concerning two Janus theorems |
| One Securaw batch with a TimeChain block OTS receipt | A manifest listing 540 theorems; 88 public files match its recorded hashes |

For the batch, OTS commits to the **TimeChain block hash**. The association between
that block and the scientific manifest is attested by Securaw. It is not a direct
OTS commitment to the manifest. The additional 776 theorems are not covered by
that historical batch.

The [evidence index and verification instructions](timestamps/README.md) state
exactly what each receipt covers. Timestamps establish commitments to content;
they do not verify mathematical correctness or establish scientific priority.

## Scope of the Riemann and Andrica work

The arithmetic-series files contain elementary results on twin-prime series,
arithmetic identities and related obstructions. Spectral certificates address
limitations of inference from finite data. **This collection makes no claim to
prove the Riemann Hypothesis or its extended version.** Claims from separate
unverified manuscripts are not included as results of this archive.

The Andrica work located during this audit contains written arguments, integer
certificates and exhaustive checks up to 10⁸, but no Lean/Coq verification was
identified. It is excluded from this collection. No proof of the full Andrica
conjecture is asserted. Likewise, the complexity results do not resolve P versus NP.

## Provenance, citation and contributions

This publication is coordinated by **Pascal Montmory**. AI-assisted development,
prior mathematical and physical sources, and existing credits are documented in
[ATTRIBUTION.md](ATTRIBUTION.md). Original code is licensed under
[Apache-2.0](LICENSE); original documentation under
[CC BY 4.0](LICENSES/CC-BY-4.0.txt). See [licensing scope](LICENSING.md)
for Markdown source copies, third-party material and historical records.

[Source provenance](provenance/source-files.json) records imported revisions and
file hashes. Historical Git dates are metadata, not independent public timestamp
attestations. The initial archive was published on 9 December 2026; this snapshot is dated 17 December 2026 without backdating.

Use [CITATION.cff](CITATION.cff) and include the version or commit consulted when
citing a result. This snapshot is tagged `v2026.12.17`; the initial snapshot remains at `v2026.12.09`.
See [CONTRIBUTING.md](CONTRIBUTING.md) for proof and documentation requirements.

| Directory | Contents |
| --- | --- |
| `lean/` | Statements, proofs, complete axiom audit and pinned dependencies |
| `docs/` | Theorem catalogues, scope notes and reproduction guide |
| `verification/` | Compilation logs, axiom reports and verification receipts |
| `provenance/` | Source revisions and publication manifest |
| `timestamps/` | Existing Securaw/OTS evidence and verification tools |
| `scripts/` | Reproducible project verification |
