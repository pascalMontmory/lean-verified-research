# PRNG — source et preuves en Markdown

[Source Lean](PRNG.lean) · [Reçu de vérification](../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `24be6721909199cb23d7bbd5f408620a1557f9e6b41dad485937f61e50bc0545`.
- Déclarations de ce fichier dans le catalogue : **0**.
- Recompilation et audit du projet terminés : `2026-12-09T23:31:54.892339+00:00`.

Ce fichier est un point d'entrée, une configuration ou le pilote d'audit ; il n'ajoute pas de déclaration au compteur.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import PRNG.Allocation
import PRNG.BenchmarkSpan
import PRNG.CalibrationIntervals
import PRNG.CertifiedControl
import PRNG.CoarseControlCounterexample
import PRNG.ConditionalAveraging
import PRNG.ControlExamples
import PRNG.Counter
import PRNG.DiagnosticObstructions
import PRNG.DrawBudget
import PRNG.DropoutIndex
import PRNG.Entropy
import PRNG.ExpectedShortfall
import PRNG.Feistel
import PRNG.FiniteDynamics
import PRNG.FiniteKernel
import PRNG.FiniteLaw
import PRNG.FiniteProbability
import PRNG.FiniteSupport
import PRNG.FlowMSE
import PRNG.HistogramCamouflage
import PRNG.HistogramCounterexample
import PRNG.KernelControlBias
import PRNG.LCGRecovery
import PRNG.LagBlindSpot
import PRNG.LawOperations
import PRNG.MarkovDrawBudget
import PRNG.MarkovOptimization
import PRNG.MeanSquareSampling
import PRNG.MixerCollision
import PRNG.MomentReduction
import PRNG.NonNormalChain
import PRNG.OverlapCovariance
import PRNG.PallasArithmetic
import PRNG.Pearson
import PRNG.PredictableControl
import PRNG.RadarDiagnostics
import PRNG.ReplicatedEstimates
import PRNG.RiskConditioning
import PRNG.Threefry
import PRNG.TimeBudget
import PRNG.TransitionFlow
import PRNG.VarianceBounds
import PRNG.WideMultiply
````
