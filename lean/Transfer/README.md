# Premiers jumeaux filtrés — transfert exact

[Accueil](../../README.fr.md) · [English overview](../../README.md) · [Vérification](../../verification/latest.json)

50 théorèmes. Les types Lean définissent les domaines et hypothèses exacts.

50 théorèmes retrouvés dans une branche locale des travaux du 2 novembre 2026, repris sans modification mathématique. Aucune preuve de l’infinitude des premiers jumeaux, de Hardy–Littlewood, de Collatz ou de la constante 0,107983974916. Le corollaire utilisant Inselmann conserve explicitement `InselmannLowerInput` comme hypothèse.

## Crible, comptage et limites conditionnelles

### Un crible fini exact

Pour $z\ge2$, $z<n$ et $n+2\le z^2$ :

$$
\begin{aligned}
&n\text{ et }n+2\text{ sont premiers}\\
&\quad\Longleftrightarrow\quad
\forall q\le z\text{ premier},\quad q\nmid n\ \text{et}\ q\nmid(n+2).
\end{aligned}
$$

La borne $n+2\le z^2$ est une hypothèse essentielle du crible exact.
[Lean : twin_iff_survives](Basic.md).

### Erreur de reconstruction pondérée

Sur un ensemble fini, si $|a_j-\tilde a_j|\le\varepsilon$ pour tout $j$ :

$$
\left|\sum_jw_ja_j-\sum_jw_j\tilde a_j\right|
\le\varepsilon\sum_j|w_j|.
$$

[Lean : reconstruction_error](Basic.md).

### Un temps de coupure fixé donne un support fini

Pour la convention accélérée $T(n)=n/2$ si $n$ est pair et
$T(n)=(3n+1)/2$ sinon, atteindre $[0,B]$ en $t$ étapes implique :

$$
n\le B\,2^t.
$$

Ainsi, un filtre imposant un temps d'entrée au plus $H$ a au plus $B2^H$
entiers admissibles, et son comptage de jumeaux $N_H(X)$ satisfait :

$$
\lim_{X\to\infty}\frac{N_H(X)\log^2X}{X}=0.
$$

[Lean : firstHit_start_bound](SparseThreshold.md) ·
[Lean : boundedRawFilter_normalized_zero](SparseThreshold.md).

Les résultats à temps non borné demandent des hypothèses supplémentaires
sur les orbites ou leurs exceptions. Aucun de ces théorèmes ne démontre
l'infinitude des nombres premiers jumeaux.

## Lecture complète sans ouvrir les fichiers Lean

**50 déclarations dans 5 modules.** Chaque lien Markdown contient les énoncés et les preuves intégrales, avec la même empreinte que la source contrôlée.

| Module | Déclarations | Lecture Markdown | Source compilée |
| --- | ---: | --- | --- |
| Basic | 12 | [Basic.md](Basic.md) | [Basic.lean](Basic.lean) |
| CollatzCutoff | 4 | [CollatzCutoff.md](CollatzCutoff.md) | [CollatzCutoff.lean](CollatzCutoff.lean) |
| Interpolation | 9 | [Interpolation.md](Interpolation.md) | [Interpolation.lean](Interpolation.lean) |
| Limits | 2 | [Limits.md](Limits.md) | [Limits.lean](Limits.lean) |
| SparseThreshold | 23 | [SparseThreshold.md](SparseThreshold.md) | [SparseThreshold.lean](SparseThreshold.lean) |
