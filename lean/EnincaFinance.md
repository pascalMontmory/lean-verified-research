# EnincaFinance — source et preuves en Markdown

[Source Lean](EnincaFinance.lean) · [Reçu de vérification](../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `2d5d31d3029ec5fa7d75753a6e5818a60aa4391fe419ec09642727e8c0776899`.
- Déclarations de ce fichier dans le catalogue : **0**.
- Recompilation et audit du projet terminés : `2026-12-09T23:31:54.892339+00:00`.

Ce fichier est un point d'entrée, une configuration ou le pilote d'audit ; il n'ajoute pas de déclaration au compteur.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import EnincaFinance.SpotLedger
import EnincaFinance.NetFee
import EnincaFinance.Reservation
import EnincaFinance.ReservationCapacity
import EnincaFinance.IdentifiedReservation
import EnincaFinance.ReservationOwnership
import EnincaFinance.FullRelease
import EnincaFinance.FullReleaseChecks
````
