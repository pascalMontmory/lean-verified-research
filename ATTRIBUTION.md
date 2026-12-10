# Attribution et droits

Publication et coordination de cette collection : **Pascal Montmory**
(compte GitHub `pascalMontmory`). Les formalismes ont été développés avec
assistance d’outils d’intelligence artificielle. Les sources conservent leurs
noms, commentaires, hypothèses et identifiants scientifiques.

Les équations et théories antérieures restent attribuées à leurs auteurs.
Les travaux Janus auditent notamment les publications de Jean-Pierre Petit
et de ses coauteurs, dont l’article EPJC 84:1226 (2024),
DOI [10.1140/epjc/s10052-024-13569-w](https://doi.org/10.1140/epjc/s10052-024-13569-w).
Les commentaires et catalogues précisent les équations et pages concernées.
Les travaux Schwarzschild–Hilbert, les calculs de fluides, les identités
financières et les obstructions mathématiques ne sont pas présentés comme
l’invention des théories dont ils dépendent.

Lean et Mathlib ainsi que leurs dépendances restent soumis à leurs propres
licences. Leurs sources ne sont pas redistribuées dans cette collection.
Les références et révisions sont dans le manifeste Lake.

Le volet PRNG/TACM reprend des résultats classiques de probabilité finie,
d’entropie, de variance, d’allocation et de risque. La formulation de
l’Expected Shortfall par minimisation avec atomes est attribuée à
[Rockafellar et Uryasev](https://sites.math.washington.edu/~rtr/papers/rtr187-CVaR2.pdf).
Les propriétés spécifiques aux constantes des moteurs et les contre-exemples
restent limités aux modèles formels indiqués. Les [sources mathématiques
inspectées](provenance/prng-tacm-sources.json) sont distinguées des nouvelles
preuves Lean. Aucun avis ni soutien des auteurs cités n’est revendiqué.

Les anciens certificats horodatés conservent leur crédit original « Eninca » :
leurs octets ne sont pas modifiés pour changer une attribution ou une date.
La publication présente n’affirme aucune antériorité scientifique nouvelle
sur la seule base d’un nom de projet, d’un commit ou d’un horodatage.

Le code original est publié sous [Apache-2.0](LICENSE), et la documentation
originale sous [CC BY 4.0](LICENSES/CC-BY-4.0.txt). Le [périmètre des licences](LICENSING.md)
précise les copies Markdown et les exclusions : dépendances, contenus tiers
et pièces historiques conservent leurs droits et crédits préexistants.

The Threefry2x32 constants and 20-round design are credited to Salmon, Moraes, Dror and Shaw, *Parallel Random Numbers: As Easy as 1, 2, 3* (2011), [Random123 paper](https://www.thesalmons.org/john/random123/papers/random123sc11.pdf). The archived Pallas port and Montmory arithmetic optimization are separate from that original algorithm. The new Lean proofs certify the stated word/arithmetic model.

Pearson's statistic and Cauchy–Schwarz are classical results. The radar module follows the archive's explicit absolute-amplitude ISLR convention. The Sobol-related lemma is only invertibility of a digital XOR shift; no credit for inventing Sobol sequences or Threefry is claimed.

The workload-span certificate uses classical positive-semidefinite quadratic forms; the permutation result uses classical total-variation invariance. The finite witnesses and their Lean development are presented as additions to this project, without a worldwide priority claim. References and exact scope are in [PRNG research extensions](docs/prng-research-extensions.md).

The Collatz–Montmory modules formalize classical parity and affine-memory identities, finite first-hit certificates, and conditional normalizations. They do not establish mathematical priority or a numerical Montmory constant. [Scope and references](docs/collatz-montmory-scope.en.md) distinguish the half-step and odd-only maps and identify the unformalized claims.

Control variates, conditional-mean-zero innovations and martingale controls are classical. The new formal certificate package makes conservative moment bounds, coefficient error, runtime cost and kernel mismatch explicit. [Scope and references](docs/monte-carlo-controls.en.md) identify these antecedents and distinguish mathematical witnesses from implementation experiments.

The [integer simulation budgets](docs/monte-carlo-draw-budget.en.md) formalize classical finite-MSE and conditioning arguments. Geyer (1995) supplies a clear antecedent for conditioning that worsens dependent averages; McKeague and Wefelmeyer (2000) study a different transition-kernel operator with an asymptotic guarantee. The four-state witness in this archive makes no scientific-priority claim.


The ECDLP modules retain the original mathematical source bytes and their
scope restrictions. Cooley–Tukey factorization, convolution and Semaev's
polynomial are prior mathematics; this archive claims neither their invention
nor a full ECDLP algorithm or speedup. [The public guide](docs/ecdlp-obstructions.md)
separates exact algebraic lemmas from unformalized algorithmic claims.

The 10 December Janus additions include explicitly constructed matter audit
models. They are not attributed to the published Janus matter model. Their
counterexamples and conditional radial exchange law retain that distinction
in the [Janus guide](docs/janus.md).
