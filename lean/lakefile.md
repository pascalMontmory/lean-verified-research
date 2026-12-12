# lakefile — source et preuves en Markdown

[Source Lean](lakefile.lean) · [Reçu de vérification](../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `1a76d505f41bdb9135c489482e0685a5ec422478bfb70f1af2a2f415f96b6e36`.
- Déclarations de ce fichier dans le catalogue : **0**.
- Recompilation et audit du projet terminés : `2026-12-12T01:00:57.680202+00:00`.

Ce fichier est un point d'entrée, une configuration ou le pilote d'audit ; il n'ajoute pas de déclaration au compteur.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Lake
open Lake DSL

package «lean-verified-research» where

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
  "b5eba595428809e96f3ed113bc7ba776c5f801ac"

@[default_target]
lean_lib JanusAudit where

@[default_target]
lean_lib SchwarzschildHilbert where

@[default_target]
lean_lib EnincaMath where

@[default_target]
lean_lib EnincaFinance where

@[default_target]
lean_lib EnincaVortex where

@[default_target]
lean_lib OpenContributions where

@[default_target]
lean_lib Montmory where

@[default_target]
lean_lib SpectralTransfer where

@[default_target]
lean_lib Complexity where

@[default_target]
lean_lib Exact where

@[default_target]
lean_lib Transfer where

@[default_target]
lean_lib PRNG where

@[default_target]
lean_lib CollatzMontmory where

@[default_target]
lean_lib ECDLP where
````
