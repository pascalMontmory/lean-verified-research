# EnincaVortex — source et preuves en Markdown

[Source Lean](EnincaVortex.lean) · [Reçu de vérification](../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `aa16365b9db1b7609f3b44b42946971c5eb8fe0e8b9a29875ff9386751465bef`.
- Déclarations de ce fichier dans le catalogue : **0**.
- Recompilation et audit du projet terminés : `2026-12-12T01:00:57.680202+00:00`.

Ce fichier est un point d'entrée, une configuration ou le pilote d'audit ; il n'ajoute pas de déclaration au compteur.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import EnincaVortex.RadialComparison
import EnincaVortex.BaroclinicGeometry
import EnincaVortex.SpeciesBalance
import EnincaVortex.EnthalpyTransport
import EnincaVortex.EnergyEnthalpy
import EnincaVortex.TemperatureEquivalence
import EnincaVortex.CaloricPhase
import EnincaVortex.CaloricTemperature
import EnincaVortex.IsochoricEquivalence
import EnincaVortex.IsochoricOracle
import EnincaVortex.DryAdmission
import EnincaVortex.DryPressureCompatibility
import EnincaVortex.AnnularAdmission
import EnincaVortex.LatentMechanical
````
