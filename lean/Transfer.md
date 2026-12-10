# Transfer — source et preuves en Markdown

[Source Lean](Transfer.lean) · [Reçu de vérification](../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `7cb8bb65a87386dd74ea613edd63cc88e0ed3879999b5b00acc4966994137ab1`.
- Déclarations de ce fichier dans le catalogue : **0**.
- Recompilation et audit du projet terminés : `2026-12-10T12:54:57.365017+00:00`.

Ce fichier est un point d'entrée, une configuration ou le pilote d'audit ; il n'ajoute pas de déclaration au compteur.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Transfer.Basic
import Transfer.Limits
import Transfer.SparseThreshold
import Transfer.CollatzCutoff
import Transfer.Interpolation
````
