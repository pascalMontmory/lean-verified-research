# EnincaMath

[Accueil](../../README.fr.md) · [English overview](../../README.md) · [Vérification](../../verification/latest.json)

52 théorèmes. Les formules, domaines et hypothèses exacts figurent dans les déclarations Lean liées ci-dessous.

Les descriptions de portée sont des aides de lecture. Le contrôle Lean porte sur le type exact de chaque théorème. Les numéros d’équations renvoient à leur contexte scientifique, sans certifier intégralement les publications sources.

## Résultats en notation mathématique

### Contrôler un facteur positif

Soit $Q>0$, continue sur le segment entre $u$ et $v$, dérivable à l'intérieur.
Si $\beta\ge0$ et $|Q'/Q|\le\beta$ sur cet intérieur, alors :

$$
\left|\log\frac{Q(v)}{Q(u)}\right|\le\beta|v-u|,
\qquad
e^{-\beta|v-u|}\le\frac{Q(v)}{Q(u)}\le e^{\beta|v-u|}.
$$

La borne logarithmique est une hypothèse sur la dérivée ; les bornes
exponentielles sont les conclusions. Aucune dérivée aux extrémités n'est requise.
[Lean : positive_weight_multiplicative_control](PositiveWeightControl.md).

### Écart relatif et écart absolu

Sous les mêmes hypothèses :

$$
\left|\frac{Q(v)}{Q(u)}-1\right|\le e^{\beta|v-u|}-1,
\qquad
|Q(v)-Q(u)|\le Q(u)\bigl(e^{\beta|v-u|}-1\bigr).
$$

Ces inégalités peuvent contrôler une approximation par un poids constant
une fois leurs hypothèses établies dans le programme utilisateur.
[Lean : positive_weight_deviation_control](PositiveWeightDeviation.md).

### Une borne terminale strictement non atteinte

Soient $h,\eta>0$, $D(0)=0$ et $D$ une fonction $\eta$-lipschitzienne
sur $[0,h]$. Supposons $D$ dérivable en $h$ et $|D(t)|\le\eta h$
dans un voisinage ouvert de $h$. Alors :

$$
|D(h)|<\eta h.
$$

La borne dans un voisinage de l'extrémité est nécessaire à cet énoncé ;
une borne sur le seul segment n'a pas la même portée.
[Lean : g2_support_strict_terminal](GlobalAmplitudeThreshold.md).

Les constructions de profils, d'atteinte et de supremum du catalogue ont leurs
propres hypothèses. Ces résultats d'analyse ne valident pas implicitement
une équation physique qui les réutilise.

## Lecture complète sans ouvrir les fichiers Lean

**52 déclarations dans 13 modules.** Chaque lien Markdown contient les énoncés et les preuves intégrales, avec la même empreinte que la source contrôlée.

| Module | Déclarations | Lecture Markdown | Source compilée |
| --- | ---: | --- | --- |
| PrescribedKAttainment | 4 | [PrescribedKAttainment.md](PrescribedKAttainment.md) | [PrescribedKAttainment.lean](PrescribedKAttainment.lean) |
| GlobalAmplitudeThreshold | 3 | [GlobalAmplitudeThreshold.md](GlobalAmplitudeThreshold.md) | [GlobalAmplitudeThreshold.lean](GlobalAmplitudeThreshold.lean) |
| StrictEnergyBound | 1 | [StrictEnergyBound.md](StrictEnergyBound.md) | [StrictEnergyBound.lean](StrictEnergyBound.lean) |
| GlobalC1Profile | 7 | [GlobalC1Profile.md](GlobalC1Profile.md) | [GlobalC1Profile.lean](GlobalC1Profile.lean) |
| GlobalProfileBounds | 3 | [GlobalProfileBounds.md](GlobalProfileBounds.md) | [GlobalProfileBounds.lean](GlobalProfileBounds.lean) |
| EffectiveProfile | 11 | [EffectiveProfile.md](EffectiveProfile.md) | [EffectiveProfile.lean](EffectiveProfile.lean) |
| EffectiveProfileSignedBounds | 1 | [EffectiveProfileSignedBounds.md](EffectiveProfileSignedBounds.md) | [EffectiveProfileSignedBounds.lean](EffectiveProfileSignedBounds.lean) |
| TerminalEnergyGap | 3 | [TerminalEnergyGap.md](TerminalEnergyGap.md) | [TerminalEnergyGap.lean](TerminalEnergyGap.lean) |
| TerminalSupremum | 8 | [TerminalSupremum.md](TerminalSupremum.md) | [TerminalSupremum.lean](TerminalSupremum.lean) |
| PositiveWeightControl | 2 | [PositiveWeightControl.md](PositiveWeightControl.md) | [PositiveWeightControl.lean](PositiveWeightControl.lean) |
| PositiveWeightDeviation | 1 | [PositiveWeightDeviation.md](PositiveWeightDeviation.md) | [PositiveWeightDeviation.lean](PositiveWeightDeviation.lean) |
| SuperthresholdAttainment | 7 | [SuperthresholdAttainment.md](SuperthresholdAttainment.md) | [SuperthresholdAttainment.lean](SuperthresholdAttainment.lean) |
| SuperthresholdBound | 1 | [SuperthresholdBound.md](SuperthresholdBound.md) | [SuperthresholdBound.lean](SuperthresholdBound.lean) |
