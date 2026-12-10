# Lire une preuve : énoncé, hypothèses et portée

[Accueil](../README.fr.md) · [English overview](../README.md) · [Reproduction](reproduction.md)

Une compilation Lean vérifie le type formel d'une déclaration. Pour évaluer
sa portée scientifique, il faut aussi comparer ce type à l'équation annoncée,
vérifier le domaine et comprendre quelles hypothèses restent à établir.
Les pages des 13 projets présentent les résultats principaux en notation
mathématique, puis donnent accès au catalogue exhaustif.

## Quatre objets distincts

| Objet | Exemple dans l'archive | Ce qui est établi |
| --- | --- | --- |
| Déduction générale sous hypothèses | Borne MSE d'une moyenne avec contrôle des moments croisés | L'implication mathématique, lorsque les hypothèses sont satisfaites. |
| Identité ou construction | Déterminant FLRW ; récurrence affine d'une orbite de Collatz | Le calcul sur les objets précisément définis. |
| Contre-exemple exact | Conditionnement qui augmente l'erreur d'une moyenne dépendante | L'échec d'une affirmation générale donnée. |
| Certificat fini | Tous les départs de 1 à 89 atteignent 1 en au plus 73 étapes accélérées | La propriété de cet ensemble fini, sans conclusion sur tous les entiers. |

Le nombre de déclarations comprend les lemmes intermédiaires et ces différentes
catégories. Il n'est ni un nombre de découvertes ni une mesure de portée scientifique.

## Témoins déjà publiés et lacunes de non-vacuité

Un témoin concret aide à vérifier que certaines hypothèses sont réalisables.
Il ne remplace pas l'examen de chaque théorème. **Cette table n'est pas un audit
exhaustif de non-vacuité de toute la collection.**

| Domaine | Témoin ou contrôle disponible | Limite |
| --- | --- | --- |
| [Janus](janus.md) | [Fluide de rayonnement explicite](../lean/JanusAudit/FLRWDivergence.lean#L135) : facteur d'échelle linéaire, densité inverse de la quatrième puissance, pression égale au tiers de la densité ; divergence nulle sur la carte régulière. | Ce témoin concerne le calcul FLRW de conservation ; il ne satisfait pas par cette seule preuve tout le système bimétrique Janus. |
| [Vortex](enincavortex.md) | [Témoin intérieur explicite de fermeture calorique](../lean/EnincaVortex/CaloricPhase.lean) : fractions strictement intérieures, capacités et constante du gaz positives, dérivées de phase différentes. | C'est un contre-exemple local de compatibilité thermodynamique, pas une solution globale de l'écoulement. |
| [Finance](eninca-finance.md) | [États finis de réservation et libération](../lean/EnincaFinance/FullReleaseChecks.lean) : succès, répétition, frontière exacte, refus et nécessité des invariants. | Ces cas testent le modèle formel ; ils n'établissent pas l'authenticité de données d'une plateforme ni toute non-vacuité paramétrique. |
| [Collatz](collatz-montmory.md) | [Départ 73 et borne finie 89](../lean/CollatzMontmory/BoundCertificates.lean) ; [classes de descente](../lean/CollatzMontmory/Rebounds.lean). | Le certificat fini et les familles de résidus ont des portées distinctes ; aucun ne couvre toutes les orbites. |
| [PRNG / Monte Carlo](prng-tacm.md) | [Lois à quatre seeds](../lean/PRNG/ControlExamples.lean) et [chaîne à quatre états](../lean/PRNG/CoarseControlCounterexample.lean). | Ils établissent la possibilité d'un gain ou d'un échec dans ces modèles, pas le gain d'un moteur déployé. |

Les prochains audits de fidélité doivent lister, par énoncé ciblé : la formule
informelle, la déclaration Lean, la correspondance des variables, toutes les
hypothèses, un témoin satisfaisant ces hypothèses lorsque disponible, et les
conclusions explicitement exclues. Une hypothèse qui contient la conclusion
visée ne constitue pas sa dérivation depuis le modèle.

## Témoins ajoutés le 10 décembre

- **Janus, variation croisée :** deux densités ont les mêmes premières données
  mais des dérivées croisées distinctes ; le chemin lorentzien à volume constant
  est construit explicitement. Il s'agit d'un modèle d'audit.
- **Janus, transport cylindrique :** un mouvement cartésien libre donne un terme
  de connexion égal à $-1$ ; l'échec des coordonnées sur l'axe est démontré.
- **Janus, échange radial :** le champ $\phi=1/r$ hors du centre, avec couplage
  nul et fond plat, satisfait l'équation matérielle réduite et la conservation
  radiale. Ce témoin ne résout pas les équations d'Einstein avec sa source.
- **ECDLP :** les paramètres $\delta=1/8$, $\varepsilon=1/128$ donnent un témoin
  exact des contraintes affichées. Les identités et obstructions publiées ne
  constituent pas une preuve d'algorithme de logarithme discret.

[Formules et hypothèses Janus](janus.md) · [Portée ECDLP](ecdlp-obstructions.md).

## Ce que les contrôles actuels vérifient

Le [vérificateur](../scripts/verify.py) compile les modules du projet dans un
répertoire neuf, contrôle les versions épinglées, inventorie les déclarations,
audite leurs axiomes et compare les empreintes des sources avant et après.
Il refuse déjà les occurrences actives de `sorry`, `admit`, `axiom`,
`native_decide`, `unsafe` et `debug.skipKernelTC` dans le périmètre inspecté.
La liste admise est limitée à `propext`, `Classical.choice` et `Quot.sound`.

Ces contrôles ne sont pas un analyseur universel de toutes les extensions Lean.
Ils ne garantissent pas la fidélité au PDF, l'absence de toute hypothèse
incohérente, l'originalité ou la validité empirique. Les dépendances compilées
sont réutilisées ; le compilateur n'est pas reconstruit par ce pipeline.

## Contrôles supplémentaires : statut exact

| Travail | Statut dans cette publication |
| --- | --- |
| Recompilation fraîche et audit des axiomes du projet | Résultat consigné dans le [reçu](../verification/latest.json). |
| CI GitHub | Exécution à consulter pour le commit concerné dans [Actions](https://github.com/pascalMontmory/lean-verified-research/actions). |
| Rejeu par `lean4checker` | Non exécuté pour cette publication ; compatibilité avec la version épinglée à vérifier. |
| Second noyau indépendant | Non exécuté. |
| Migration Lean / Mathlib | À traiter dans une branche dédiée, en conservant la version reproductible actuelle. |
| Relecture scientifique indépendante | Pas de validation globale revendiquée ; les avis et admissions des sources ne remplacent pas une relecture publique de ce dépôt. |

[`lean4checker`](https://github.com/leanprover/lean4checker) rejoue les déclarations
auprès du noyau Lean ; ce n'est pas une implémentation indépendante de ce noyau.
Les [noyaux externes décrits par Lean](https://lean-lang.org/doc/reference/latest/External-Kernels/)
répondent à une autre question. Aucun de ces outils ne démontre à lui seul
la fidélité de la formalisation à l'énoncé scientifique annoncé.

## English reading guide

Rendered equations summarize checked statements; the linked Lean types remain
authoritative. The table above separates general conditional deductions, exact
identities, counterexamples and finite certificates. Existing witnesses cover
specific claims, not the satisfiability of every hypothesis set in the archive.
The current build and axiom audit are not a second independent kernel check,
and they do not establish physical validity, implementation performance or novelty.
