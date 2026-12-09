# TACM — couverture des formules et limites de la formalisation

[Accueil](../README.fr.md) · [Catalogue des 317 énoncés PRNG/TACM](prng-tacm.md) · [Sources](../provenance/prng-tacm-sources.json)

**État du 9 décembre 2026 : audit des familles retrouvées, formalisation partielle du corpus complet.**
Les 317 théorèmes et lemmes PRNG/TACM publiés sont contrôlés par Lean. Ce nombre
ne signifie pas que les 19 familles TACM 2.0, les 23 sections v1.1 ou les
15 formules v1.0b sont intégralement démontrées en Lean. Plusieurs anciennes
garanties sont fausses ; d’autres nécessitent encore une formalisation
probabiliste. Cette page ne les transforme pas en résultats vérifiés.

The published Lean statements are verified individually. The full historical
TACM theory is **not** fully formalized. The tables separate complete finite
results, partial formalizations, checked obstructions and unformalized claims.
Statistical laws, independence, implementation correctness and empirical validity
do not follow from algebraic identities alone.

Le périmètre comprend les notes TACM v1.0b/v1.1, l’audit corrigé TACM 2.0
daté du 21 octobre 2026, les formules de calibration du manuscrit PRNG/HAL
et les propriétés P1–P7 du moteur à compteur. Les sources et empreintes
sont recensées séparément. « Toutes » désigne ici les familles retrouvées
dans ce corpus identifié, sans prétendre couvrir des archives inaccessibles.

## Comment lire les statuts

- **Vérifié** : le résultat indiqué possède une preuve Lean, dans le domaine indiqué.
- **Partiel** : seules les étapes nommées sont formalisées ; le reste reste explicitement hors preuve.
- **Réfuté** : un contre-exemple Lean invalide la garantie générale indiquée.
- **Non formalisé** : aucune preuve Lean de cette affirmation n’est publiée ici.
- **Descriptif** : définition, score ou choix opérationnel ; ce statut ne constitue pas une garantie statistique.

Les paramètres d’un théorème sont des hypothèses à établir, pas des faits
automatiquement vrais d’un PRNG. Par exemple, `covariance_variance_bound`
suppose une identité de variance et une décroissance des covariances.
`sample_variance_moment_reduction` suppose les identités de moments nécessaires.
Lean vérifie les déductions ; ces fichiers ne démontrent pas les hypothèses
à partir des sorties d’un générateur.

## Les 19 familles corrigées TACM 2.0

| Famille | Résultat Lean publié | Limite restante |
| --- | --- | --- |
| T1 — Loi de seeds et support fini | **Partiel.** [Cardinal de l’image, masse uniforme d’un événement, borne TV par le support](../lean/PRNG/FiniteSupport.lean) ; [borne d’entropie marginale](../lean/PRNG/Entropy.lean). | Inégalité d’entropie sous une application déterministe, entropie conditionnelle et instanciation complète aux blocs du moteur non formalisées. |
| T2 — Prototype affine V2.03 | **Partiel.** [Constantes, multiplicateur inversible, inverse affine](../lean/PRNG/FiniteDynamics.lean) ; [contre-exemple à l’additivité des bits hauts](../lean/PRNG/DiagnosticObstructions.lean). | Période complète du LCG et des bits hauts, uniformité de la projection et moments de la grille non formalisés. Le théorème de période du fichier Counter concerne un autre moteur. |
| T3 — Récupération avec deux sorties | **Vérifié dans le modèle entier.** [Certificat exhaustif des 2 047 différences et injectivité de la paire de sorties](../lean/PRNG/LCGRecovery.lean). | Paramètres V2.03 fixés, sorties exactes et consécutives. Pas de preuve de correspondance avec du code compilé ; pas de transfert à CTACM ou au moteur Feistel. |
| T4 — Invariance et projection | **Partiel.** [Espérance sous permutation et TV exacte d’un Dirac à l’uniforme](../lean/PRNG/FiniteDynamics.lean). | Loi stationnaire des classes, critère général de projection markovienne et argument d’entropie des blocs non formalisés. |
| T5 — Flux empiriques | **Vérifié pour les comptages.** [Sommes de lignes/colonnes, identité des extrémités, borne TV normalisée](../lean/PRNG/TransitionFlow.lean) ; [bridge_gap identiquement nul](../lean/PRNG/DiagnosticObstructions.lean). | La quasi-invariance de ces comptages ne prouve aucun mélange du flux. Une matrice normalisée avec complétion des lignes vides n’est pas construite dans Lean. |
| T6 — Mémoire cachée et non-normalité | **Certificats finis vérifiés.** [Cycle 0011 : paires uniformes et défaut d’indépendance des triplets](../lean/PRNG/DiagnosticObstructions.lean) ; [opérateur à quatre états, moyenne en deux pas mais pas en un](../lean/PRNG/NonNormalChain.lean). | Pas de développement général des processus conditionnels ni de formalisation séparée du spectre de cet opérateur. |
| T7 — Approximation markovienne | **Partiel.** [Contraction des noyaux, perturbation, somme des erreurs entre lois intermédiaires, borne sur les observables](../lean/PRNG/FiniteKernel.lean). | Construction des lois de chemins et démonstration que les défauts conditionnels du texte donnent les hypothèses de chaque étape non formalisées. |
| T8 — Variance sous dépendance contrôlée | **Partiel.** [Somme géométrique pondérée et borne issue d’une identité/décroissance des covariances](../lean/PRNG/VarianceBounds.lean), [Popoviciu](../lean/PRNG/FiniteLaw.lean), [Chebyshev avec biais](../lean/PRNG/FiniteProbability.lean). | Le [budget entier sous enveloppe justifiée](monte-carlo-draw-budget.md) est désormais formalisé. La déduction de cette enveloppe depuis une chaîne stationnaire, une contraction L² ou de Dobrushin et une identification spectrale réversible reste à établir. |
| T9 — Biais et MSE via les lois du flux | **Vérifié pour un espace fini de seeds et de sorties.** [Construction des marginales et lois de paires](../lean/PRNG/LawOperations.lean), [biais, développement exact de MSE et borne utilisant toutes les paires](../lean/PRNG/FlowMSE.lean). | Les distances TV doivent être établies sur les vraies lois ; un histogramme observé ne les fournit pas. Extension aux sorties continues et terme de diamètre des bacs non formalisés. |
| T10 — Paires chevauchantes | **Partiel.** [Quatre identités de sous-espaces pour l’opérateur de covariance écrit](../lean/PRNG/OverlapCovariance.lean). | Dérivation de cette covariance, dimensions et complétude, TCL, loi limite en mélange de χ² et espérance finie non formalisés. Aucune loi asymptotique n’est présentée comme une loi exacte à taille finie. |
| T11 — Variance d’une variance | **Partiel.** [Réduction algébrique depuis les identités de moments explicitement supposées](../lean/PRNG/MomentReduction.lean) ; [identités descriptives des réplications](../lean/PRNG/ReplicatedEstimates.lean). | Déduction des moments depuis l’indépendance IID et lois continues non formalisées. |
| T12 — Calibration et biais invisible | **Partiel.** [Invariance de la variance par translation, MSE et biais, exemple de variance nulle](../lean/PRNG/ReplicatedEstimates.lean) ; [identité CDF d’un mélange d’intervalles pour le PIT discret randomisé](../lean/PRNG/CalibrationIntervals.lean). | Loi χ² gaussienne, intégrale de l’inverse de variance, construction probabiliste complète du PIT et indépendance de l’uniforme auxiliaire non formalisées. |
| T13 — Garanties de réplications | **Partiel.** [Markov, Chebyshev, union et Bonferroni pour une loi finie](../lean/PRNG/FiniteProbability.lean). | Hoeffding, intervalles de MSE issus d’échantillons IID et borne de taux d’échec après zéro échec non formalisés. |
| T14 — Dérive | **Réfutation vérifiée** de la décroissance générale d’un maximum historique : [monotonie et obstacle conservé](../lean/PRNG/DiagnosticObstructions.lean). [Somme finie du budget temporel](../lean/PRNG/TimeBudget.lean) vérifiée. | Borne de Hoeffding et garantie probabiliste simultanée sur tous les temps non formalisées. |
| T15 — Entropie et directions | **Partiel.** [Entropie marginale entre zéro et log du cardinal ; normalisation entre zéro et un](../lean/PRNG/Entropy.lean). | Caractérisation du cas d’égalité et contre-exemple de Fourier pour la projection directionnelle continue non formalisés. L’indépendance ne découle pas de l’entropie marginale. |
| T16 — Quantiles et ES avec atomes | **Vérifié pour les lois finies et quantiles satisfaisant les deux inégalités de masse.** [Minimisation globale, formule corrigée, exemple ES=20/3 distinct de la moyenne de queue 10](../lean/PRNG/ExpectedShortfall.lean). | Quantiles généraux définis par infimum, lois intégrables continues, représentations d’influence et variances asymptotiques non formalisés. |
| T17 — Garanties finies de risque | **Partiel.** [Charnière 1-Lipschitz et stabilité ES sous un couplage fini donné](../lean/PRNG/ExpectedShortfall.lean). | Infimum sur tous les couplages/Wasserstein, inversion des CDF, DKW–Massart et intervalles de confiance associés non formalisés. |
| T18 — Allocation et scores | **Vérifié pour l’objectif continu déclaré.** [Borne globale, budget et valeur de l’allocation optimale](../lean/PRNG/Allocation.lean) ; [contre-exemple au produit de scores comme domination conjointe](../lean/PRNG/DiagnosticObstructions.lean). | Adéquation de l’objectif à des estimateurs réels, coûts/variances estimés, blocs nuls, arrondi entier et comparaison des normes matricielles non formalisés. |
| T19 — Reproduction et hashes | **Partiel.** [Égalité point par point sur un domaine fini, obstruction de cardinalité pour les hashes, collision de sorties tronquées](../lean/PRNG/FiniteSupport.lean). | Pas de collision SHA construite ; pas de validation des backends, des compilateurs ou du matériel ; argument général sur mesures empiriques continues à supports disjoints non formalisé. |

## Les 15 formules historiques v1.0b

La formule historique 1, $\operatorname{Var}\le\frac{c\chi^2}{N\,\mathrm{gap}}$, est conservée ici seulement
pour identifier l’affirmation réfutée. Le [contre-exemple Lean](../lean/PRNG/HistogramCounterexample.lean)
utilise trois seeds équiprobables, une variance de l’estimateur de $1/24$,
et une seed de masse $1/3$ donnant χ² nul et un gap empirique $5/6$.
Les sept transitions du mot observé sont comptées explicitement.
Ce témoin diffère de l’ancien exemple à huit bits IID : il suffit à réfuter
la garantie universelle sur les lois de seeds, sans prétendre être lui-même IID.

| N° | Statut de la garantie historique | Traitement dans la publication |
| --- | --- | --- |
| 1 — Variance χ²/gap | **Réfutée.** | Contre-exemple complet ci-dessus. |
| 2 — Taille cible | **Non établie** par la formule 1. | T8/T13 donnent des étapes vérifiées sous d’autres hypothèses ; pas de certification de l’ancien budget. |
| 3 — Erreur cible | **Non établie** par la formule 1. | Distinguer variance, biais et probabilité d’erreur ; identités T9/T12 et borne de Chebyshev publiées. |
| 4 — Variance du quantile | **Non formalisée.** | Une formule asymptotique ne devient pas une égalité à taille finie. |
| 5 — Maximum de deux approximations | **Non établi.** | Prendre un maximum ne démontre pas que l’une des approximations est une borne valide. Aucun théorème spécifique publié. |
| 6 — N_eff structurel | **Descriptif.** | Pas de quantité d’information certifiée par χ²/gap. |
| 7 — Risque de queue | **Correction partiellement formalisée.** | ES avec atomes vérifié ; variance asymptotique et terme de queue corrigé non formalisés. |
| 8 — Intervalle normal | **Non formalisé.** | Aucune normalité, approximation ou couverture attribuée à Lean. |
| 9 — Allocation | **Vérifiée dans le modèle continu déclaré.** | T18 ; pas de remplacement automatique des vraies variances par les diagnostics. |
| 10 — Budget temporel | **Substitution descriptive.** | Le coût linéaire et la variance initiale restent à justifier ; pas de garantie Lean de performance. |
| 11 — Décroissance du drift maximal | **Réfutée.** | Le maximum historique conserve les écarts passés, T14. |
| 12 — Entropie directionnelle | **Partiel.** | Bornes marginales vérifiées ; loi des projections et lien supposé au gap non certifiés. |
| 13 — Score réglementaire | **Descriptif, non validé.** | Aucune conformité réglementaire ou interprétation en probabilité certifiée. |
| 14 — Temps de décroissance | **Modèle conditionnel non formalisé.** | Résoudre une exponentielle supposée n’établit pas le comportement du flux. |
| 15 — Produit de performances | **Domination conjointe réfutée.** | Exemple exact $2\times2\times0.4>1$ alors que la troisième composante est inférieure à 1. |

## Les 23 sections historiques v1.1

| Section | Couverture et statut |
| --- | --- |
| 1 — Mesures empiriques | Lois finies explicites : T1/T9 partiels ; aucune confusion entre seed fixe et loi aléatoire. |
| 2 — χ² marginal | [Identités de Pearson, cas nul, fréquences et borne L1](../lean/PRNG/Pearson.lean) vérifiés. Espérance q−1 sous hypothèses explicites de moments. Calibration multinomiale asymptotique et p-valeurs non formalisées. |
| 3 — Carte χ² 2D | Algèbre de covariance T10 partielle ; loi de référence des paires chevauchantes non certifiée par Lean. |
| 4 — Gap projeté | Obstructions finies T6 ; conclusions générales de mélange non établies. |
| 5 — Instabilité inter-seed | Descriptif ; équivalence/comparaison des normes non formalisée. |
| 6 — Entropie | Bornes marginales T15 vérifiées ; pas d’indépendance du flux. |
| 7 — Variance fonctionnelle | Identités descriptives vérifiées ; moments probabilistes T11 partiels. |
| 8 — GSQI | Descriptif ; biais invisible et variance nulle traités par contre-exemples/identités T12. |
| 9 — Transformation Z | Algèbre du PIT discret randomisé vérifiée ; lois gaussiennes/χ² et indépendance non formalisées. |
| 10 — N_eff fonctionnel | Descriptif ; biais de l’inverse de variance non formalisé. |
| 11 — N_eff structurel | Descriptif, pas une borne garantie. |
| 12 — Variance diagnostique | Ancienne garantie universelle réfutée ; alternatives T8/T9/T13 partiellement formalisées. |
| 13 — VaR/CVaR | ES fini avec atomes vérifié ; quantiles, DKW et asymptotiques restent incomplets. |
| 14 — Drift local | Monotonie du maximum et obstruction à la décroissance vérifiées. |
| 15 — Score global | Définition de préférence, pas une p-value. |
| 16 — Décision | Politique opérationnelle, pas un théorème statistique. |
| 17 — Temps de décroissance | Modèle conditionnel ; un gap empirique ne justifie pas la contraction requise. |
| 18 — Benchmark | Allocation continue vérifiée ; domination par produit réfutée ; performances matérielles non certifiées. |
| 19 — Backend | Égalité finie et obstacle de cardinalité vérifiés ; implémentations non formalisées. |
| 20 — Multi-lane | Reparamétrage des états du compteur vérifié ; indépendance des lanes non démontrée. |
| 21 — Architecture | Organisation du diagnostic ; hors preuve mathématique. |
| 22 — Statuts | Convention documentaire appliquée à cette table. |
| 23 — Conclusion | Collection de résultats précisément bornés ; aucune certification générale de hasard ou de sécurité. |

## Moteur à compteur : propriétés P1–P7

| Propriété | Couverture Lean |
| --- | --- |
| P1 — Période de l’état | **Vérifiée.** Pour le pas Montmory impair, retour exactement aux multiples de 2^64. Cela ne donne pas la période minimale des sorties. |
| P2 — Feistel | **Vérifiée dans le modèle de mots booléens.** Inverse explicite et trois tours bijectifs pour des fonctions arbitraires. La correspondance avec les clés/rotations du C n’est pas formalisée. |
| P3 — Mélange final | **Partiel.** Quatre antécédents explicites du mot 7 et non-injectivité vérifiés. Inversion générale de B et exhaustivité de toutes les fibres non formalisées. |
| P4 — Mantisse zéro | **Non formalisée.** Le comptage historique 2 066 et la non-uniformité exacte associée ne sont pas publiés comme des preuves Lean. |
| P5 — Lanes | **Partiel.** Identité de reparamétrage par pas inversibles vérifiée. Alias et collisions d’indices particuliers non formalisés ; aucune indépendance. |
| P6 — Ordonnancement | **Partiel.** Réordonner des indices réordonne leurs images. La dérivation complète de l’index global du wrapper et sa correspondance avec les backends restent non formalisées. |
| P7 — Binary64 | **Non formalisée.** Aucune preuve IEEE-754, compilateur ou matériel dans cette collection. |

## Sources et travaux antérieurs

Les recherches dans les dépôts PRNG/TACM pertinents et les branches ciblées
n’ont pas retrouvé de fichiers Lean antérieurs pour ces formules. Les notes
portant « vérifié » désignaient notamment des arguments écrits et des
certificats entiers Python/C. Les preuves PRNG/TACM de cette version sont
de nouvelles formalisations du 9 décembre 2026, avec assistance Codex.

Les résultats classiques gardent leur attribution : variance et biais,
Popoviciu, Pearson, Cauchy–Schwarz, Markov/Chebyshev, union/Bonferroni, entropie finie, allocation
de type Neyman et formulation convexe de l’Expected Shortfall. La version
publique n’en revendique pas l’invention. La calibration χ² de la variance
exige un modèle normal approprié ; voir aussi le
[NIST, intervalles pour l’écart-type](https://www.itl.nist.gov/div898/software/dataplot/refman1/auxillar/sdconfli.htm).
La minimisation définissant l’ES avec atomes est attribuée à
[Rockafellar et Uryasev, *Conditional Value-at-Risk for General Loss Distributions*](https://sites.math.washington.edu/~rtr/papers/rtr187-CVaR2.pdf).

Les pièces Securaw/OTS historiques ne couvrent pas ces nouveaux fichiers.
Leur date de publication est celle de cette version GitHub, sans rétrodatation.

Les [modules Pallas/Threefry, multiplication, dropout et radar](prng-pallas-and-tests.md) étendent ce corpus avec leurs hypothèses propres. La preuve du bloc Threefry ne concerne pas la sécurité de sa sortie tronquée.

Les [trois extensions du 9 décembre 2026](prng-research-extensions.md) ajoutent un certificat par moments croisés et des contre-exemples sur les décalages et les histogrammes. Elles ne remplissent pas automatiquement les hypothèses statistiques ou les lacunes restantes de cette matrice.

Les [certificats de correction Monte Carlo](monte-carlo-controls.md) ajoutent 33 énoncés sous une loi inchangée. Les bornes de moments, le centrage exact et la correspondance avec les noyaux de production restent des hypothèses à établir pour chaque application.

Les [budgets de simulations](monte-carlo-draw-budget.md) ajoutent 47 énoncés : nombres entiers sous une enveloppe de MSE, coûts, biais, intégration conditionnelle et contre-exemple de dépendance. Ils ne convertissent pas le proxy structurel N_eff en borne garantie.

Les [dix énoncés de conditionnement du risque](risk-conditioning.md) préservent les probabilités de perte et l’objectif ES. Ils incluent un contre-exemple à la moyenne inclusive de queue, sans certifier la copule gaussienne ni l’implémentation de l’API.
