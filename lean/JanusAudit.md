# JanusAudit — source et preuves en Markdown

[Source Lean](JanusAudit.lean) · [Reçu de vérification](../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `83800623aaea6a73613195a4c85285a56c0aa8e7e5538021342e8fb662df2c46`.
- Déclarations de ce fichier dans le catalogue : **0**.
- Recompilation et audit du projet terminés : `2026-12-12T01:00:57.680202+00:00`.

Ce fichier est un point d'entrée, une configuration ou le pilote d'audit ; il n'ajoute pas de déclaration au compteur.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import JanusAudit.Lorentz
import JanusAudit.MomentumAction
import JanusAudit.ChargeConjugation
import JanusAudit.FLRW
import JanusAudit.FLRWVolume
import JanusAudit.FLRWNegativeVolume
import JanusAudit.Acceleration
import JanusAudit.TOVComparison
import JanusAudit.GeometricMass
import JanusAudit.Hydrostatic
import JanusAudit.StaticMetrics
import JanusAudit.WeightedConservation
import JanusAudit.FirstIntegral
import JanusAudit.TimeChange
import JanusAudit.DustConstraints
import JanusAudit.FLRWCurvature

import JanusAudit.FLRWLocal
import JanusAudit.FLRWRegularity
import JanusAudit.FLRWRicci22
import JanusAudit.FLRWRicci22Witness

import JanusAudit.FLRWDivergence
import JanusAudit.StaticEinstein
import JanusAudit.StaticRadialEinstein
import JanusAudit.StaticEinsteinWitness
import JanusAudit.FLRWRicciCompletion
import JanusAudit.FLRWEinstein
import JanusAudit.FLRWEinsteinDivergence
import JanusAudit.FLRWIndexContraction
import JanusAudit.StaticMassCentral
import JanusAudit.HilbertVolume
import JanusAudit.LinkedVariationTests
import JanusAudit.LinkedVariationLocalization
import JanusAudit.HilbertComponents
import JanusAudit.HilbertIntegral
import JanusAudit.HilbertCompact
import JanusAudit.HilbertCoordinates
import JanusAudit.HilbertRelative
import JanusAudit.KineticLocal
import JanusAudit.PressureEquivariance
import JanusAudit.HilbertBiVolume
import JanusAudit.KineticNormalization
import JanusAudit.KineticGaussian
import JanusAudit.KineticMeasure

import JanusAudit.StaticDivergence
import JanusAudit.MatterCrossVariation
import JanusAudit.KineticCylindrical
import JanusAudit.ScalarRadialExchange
import JanusAudit.JeansTimes
````
