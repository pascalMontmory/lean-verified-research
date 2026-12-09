# Obstructions de complexité

[Accueil](../../README.fr.md) · [English overview](../../README.md) · [Vérification](../../verification/latest.json)

62 théorèmes. Les formules, domaines et hypothèses exacts figurent dans les déclarations Lean liées ci-dessous.

Les descriptions de portée sont des aides de lecture. Le contrôle Lean porte sur le type exact de chaque théorème. Les numéros d’équations renvoient à leur contexte scientifique, sans certifier intégralement les publications sources.

Ce dossier vérifie des identités algébriques finies et des obstructions à des schémas restreints de test d’identité polynomiale. Il ne démontre ni P≠NP, ni VP≠VNP, ni des bornes inférieures générales pour les circuits.

## Identités exactes et obstructions

### Volumes binomiaux

Pour des entiers naturels, poser $V(s,r)=\sum_{i=0}^r\binom si$.
Le module démontre :

$$
\sum_{m=0}^R\binom{s+1}{m+1}V(s,m)=V(s,R)V(s,R+1),
$$

$$
\sum_{j=0}^R\binom sj V(s+1,j)=V(s,R)^2.
$$

[Lean : weightedVolume](QuotaBallBinomialIdentity.md) ·
[Lean : weightedSquare](QuotaBallBinomialIdentity.md).

### Obstruction à une reconstruction par projections

Sur un corps, pour des matrices de dimensions compatibles :

$$
Hu=0\quad\Longrightarrow\quad H(uv^{\mathsf T})G^{\mathsf T}=0.
$$

C'est le calcul de rang un formalisé. L'existence d'un vecteur dense $u$
dans un noyau commun et les conclusions complètes de complexité ne sont
pas cachées dans cette implication.
[Lean : rank_one_product](SparseZeroCutoff.md) ·
[Lean : left_sketch_zero](SparseZeroCutoff.md).

### Contribution locale à un seuil

Pour $r,t\in\mathbb N$, définir
$c(r,t)=\frac18\mathbf1_{r\le t}+\frac14\mathbf1_{r\le t+1}-\frac38\mathbf1_{r\le t+2}$.
Alors :

$$
c(r,t)=\begin{cases}
-3/8,&r=t+2,\\
-1/8,&r=t+1,\\
0,&\text{sinon},
\end{cases}
\qquad |c(r,t)|\le\frac38.
$$

[Lean : pair_local_cases](PairBlockThreshold.md) ·
[Lean : abs_pair_local_le](PairBlockThreshold.md).

Ces résultats sont des étapes algébriques et des contre-exemples précisément
délimités. Ils ne constituent pas une preuve de $\mathrm P\ne\mathrm{NP}$.

## Lecture complète sans ouvrir les fichiers Lean

**62 déclarations dans 13 modules.** Chaque lien Markdown contient les énoncés et les preuves intégrales, avec la même empreinte que la source contrôlée.

| Module | Déclarations | Lecture Markdown | Source compilée |
| --- | ---: | --- | --- |
| AdaptiveBranchCounterexample | 3 | [AdaptiveBranchCounterexample.md](AdaptiveBranchCounterexample.md) | [AdaptiveBranchCounterexample.lean](AdaptiveBranchCounterexample.lean) |
| AffineBallQuotaObstruction | 1 | [AffineBallQuotaObstruction.md](AffineBallQuotaObstruction.md) | [AffineBallQuotaObstruction.lean](AffineBallQuotaObstruction.lean) |
| CenteredVersatileLift | 6 | [CenteredVersatileLift.md](CenteredVersatileLift.md) | [CenteredVersatileLift.lean](CenteredVersatileLift.lean) |
| DirectionObstruction | 9 | [DirectionObstruction.md](DirectionObstruction.md) | [DirectionObstruction.lean](DirectionObstruction.lean) |
| LocalTreeLogOverhead | 2 | [LocalTreeLogOverhead.md](LocalTreeLogOverhead.md) | [LocalTreeLogOverhead.lean](LocalTreeLogOverhead.lean) |
| MedianAffineWalshQuota | 13 | [MedianAffineWalshQuota.md](MedianAffineWalshQuota.md) | [MedianAffineWalshQuota.lean](MedianAffineWalshQuota.lean) |
| PairBlockThreshold | 3 | [PairBlockThreshold.md](PairBlockThreshold.md) | [PairBlockThreshold.lean](PairBlockThreshold.lean) |
| QuadraticTreeGranularity | 7 | [QuadraticTreeGranularity.md](QuadraticTreeGranularity.md) | [QuadraticTreeGranularity.lean](QuadraticTreeGranularity.lean) |
| QuotaBallBinomialIdentity | 5 | [QuotaBallBinomialIdentity.md](QuotaBallBinomialIdentity.md) | [QuotaBallBinomialIdentity.lean](QuotaBallBinomialIdentity.lean) |
| SparseZeroCutoff | 2 | [SparseZeroCutoff.md](SparseZeroCutoff.md) | [SparseZeroCutoff.lean](SparseZeroCutoff.lean) |
| ThresholdAbelSummation | 4 | [ThresholdAbelSummation.md](ThresholdAbelSummation.md) | [ThresholdAbelSummation.lean](ThresholdAbelSummation.lean) |
| ThresholdQuadraticRankBound | 2 | [ThresholdQuadraticRankBound.md](ThresholdQuadraticRankBound.md) | [ThresholdQuadraticRankBound.lean](ThresholdQuadraticRankBound.lean) |
| TransferEncodingObstructions | 5 | [TransferEncodingObstructions.md](TransferEncodingObstructions.md) | [TransferEncodingObstructions.lean](TransferEncodingObstructions.lean) |
