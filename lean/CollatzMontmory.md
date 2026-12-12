# CollatzMontmory — source et preuves en Markdown

[Source Lean](CollatzMontmory.lean) · [Reçu de vérification](../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `fe8728ba1b0e0e904fdd63d6eb7c3887f50e1404ab71e9ea9b219977042bea5b`.
- Déclarations de ce fichier dans le catalogue : **0**.
- Recompilation et audit du projet terminés : `2026-12-12T01:00:57.680202+00:00`.

Ce fichier est un point d'entrée, une configuration ou le pilote d'audit ; il n'ajoute pas de déclaration au compteur.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import CollatzMontmory.ArithmeticMemory
import CollatzMontmory.BoundCertificates
import CollatzMontmory.BoundChange
import CollatzMontmory.FilteredNormalization
import CollatzMontmory.OddDynamics
import CollatzMontmory.Rebounds
````
