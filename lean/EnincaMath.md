# EnincaMath — source et preuves en Markdown

[Source Lean](EnincaMath.lean) · [Reçu de vérification](../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `bbe6864d2e843e0b3f03b06f2b60ad81a144be0d59b24b8fc73a4e2d1cf855f1`.
- Déclarations de ce fichier dans le catalogue : **0**.
- Recompilation et audit du projet terminés : `2026-12-09T23:31:54.892339+00:00`.

Ce fichier est un point d'entrée, une configuration ou le pilote d'audit ; il n'ajoute pas de déclaration au compteur.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import EnincaMath.PrescribedKAttainment
import EnincaMath.GlobalAmplitudeThreshold
import EnincaMath.StrictEnergyBound
import EnincaMath.GlobalC1Profile
import EnincaMath.GlobalProfileBounds
import EnincaMath.EffectiveProfile
import EnincaMath.EffectiveProfileSignedBounds
import EnincaMath.TerminalEnergyGap
import EnincaMath.TerminalSupremum
import EnincaMath.PositiveWeightControl
import EnincaMath.PositiveWeightDeviation
import EnincaMath.SuperthresholdAttainment
import EnincaMath.SuperthresholdBound
````
