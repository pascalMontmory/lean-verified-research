# Positive radial minima of three exponentials

**Pascal Montmory · Research note · 21 December 2026 · v1.1**

[Read the three-page PDF](positive-radial-minima.pdf) · [LaTeX source](note.tex) · [Symbolic checks](check.py)

**[Original interpolation argument · Argument d’origine en français](origin/)**

Equations (4) and (5) adapt Section 3 of Pascal Montmory’s working note *Stabiliser simultanément un couplage et un vide positif*, dated 20 September 2026. The general stability interval, the curvature parametrization and the comparison with Eq. (4.23) were developed on 21 December 2026. The date on the manuscript does not establish public priority.

When can three decaying exponentials of alternating sign produce a positive local minimum? Two weighted geometric means give sharp thresholds for arbitrary distinct positive slopes. A third quantity, the ratio of curvature to energy at the minimum, parametrizes the entire allowed interval in a fixed coordinate.

For slopes 18, 21 and 24, the result recovers Eq. (4.23) of [De Luca, Silverstein and Torroba](https://arxiv.org/abs/2612.30255v1). In the coordinate $s=\log\rho$, setting $t=U''(S)/U(S)$ at the minimum gives

$$
\frac{AC}{B^2}=\frac{49}{192}-\frac{1}{192}\left(\frac{t}{t+432}\right)^2.
$$

The note concerns one radial direction. It does not address flux quantization or the full stability problem. This unrefereed note is separate from the Lean catalogue. OpenAI Codex assisted with the derivation, writing and checks.

## Reproduction

From this directory, with Python 3, SymPy (tested with 1.11.1) and TeX Live including PGFPlots, run

```sh
python3 check.py
pdflatex -halt-on-error -jobname=positive-radial-minima note.tex
pdflatex -halt-on-error -jobname=positive-radial-minima note.tex
```

The script verifies the moment identities, invariant, logarithmic derivative, equally spaced specialization, limits and worked example. The inequalities and existence argument are proved in the text.

## Résumé

Deux inégalités caractérisent l’existence d’un minimum local positif de courbure strictement positive pour trois exponentielles décroissantes de signes alternés. Leur spécialisation redonne la fenêtre radiale de l’équation (4.23) de De Luca, Silverstein et Torroba. Cette note en anglais est indépendante du catalogue de preuves Lean.
