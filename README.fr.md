# Formules et preuves vérifiées en Lean

[English](README.md) · [Reçu de vérification](verification/latest.json) · [Horodatages](timestamps/README.md) · [Citation](CITATION.cff)

Publication : **Pascal Montmory** · instantané du **17 décembre 2026**.

Cette collection réunit les énoncés formels, leurs preuves, leurs hypothèses,
les références de portée et les contrôles reproductibles de nos recherches.
Elle contient **1316 théorèmes dans 186 modules**, avec Lean **4.8.0** et Mathlib
fixé au commit `b5eba595428809e96f3ed113bc7ba776c5f801ac`.

Le contrôle formel atteste chaque énoncé **sous ses hypothèses explicites**.
Il ne certifie pas à lui seul une théorie physique, une transcription de publication,
une découverte originale, un résultat expérimental ou une rentabilité financière.

**Note de recherche · 21 décembre 2026** — [Minima radiaux positifs de trois exponentielles (PDF en anglais)](docs/radial-minima/positive-radial-minima.pdf) · [Source et contrôles SymPy](docs/radial-minima/). Cette note est indépendante du catalogue Lean.

**Complément du 16 décembre 2026** — [Vingt-sept théorèmes Lean sur le coût moyen et le pire cas, les transferts de coût, les taux de croissance et les bornes optimales](docs/ecdlp-obstructions.md) ont un [reçu distinct](supplements/ecdlp/verification/latest.json). Ils sont comptés séparément des 1 239 théorèmes du 12 déc..

## Collection

| Dossier | Théorèmes | Catalogue et portée |
| --- | ---: | --- |
| Janus | 320 | [Lire](docs/janus.md) |
| Schwarzschild–Hilbert | 77 | [Lire](docs/schwarzschild-hilbert.md) |
| EnincaMath | 52 | [Lire](docs/enincamath.md) |
| EnincaFinance | 54 | [Lire](docs/eninca-finance.md) |
| EnincaVortex | 245 | [Lire](docs/enincavortex.md) |
| Contributions ouvertes | 1 | [Lire](docs/open-contributions.md) |
| Séries arithmétiques — dossier Montmory/Riemann | 30 | [Lire](docs/montmory-riemann.md) |
| Certificats spectraux | 25 | [Lire](docs/spectral-transfer.md) |
| Obstructions de complexité | 62 | [Lire](docs/complexity.md) |
| Algèbre binaire exacte | 9 | [Lire](docs/binary-linear-algebra.md) |
| Transfert sur les premiers jumeaux filtrés | 50 | [Lire](docs/filtered-twin-primes.md) |
| PRNG, TACM et Monte Carlo | 317 | [Lire](docs/prng-tacm.md) · [Couverture et limites](docs/tacm-coverage.md) |
| Collatz–Montmory : dynamique, bornes et normalisation conditionnelle | 57 | [Lire](docs/collatz-montmory.md) · [Portée](docs/collatz-montmory-scope.md) |
| ECDLP : identités algébriques et obstructions | 17 | [Lire](docs/ecdlp-obstructions.md) |

Les résultats élémentaires, contre-exemples et obstructions conservent leur portée.
Le nombre de théorèmes ne mesure ni le nombre de découvertes ni leur importance.
Les définitions et lemmes auxiliaires nécessaires sont inclus dans les sources.

Chaque page de projet présente les équations principales en notation mathématique, leurs hypothèses et les liens vers les preuves. Les catalogues complets restent accessibles dans les volets dépliables. [Chaque dossier de preuves dispose d'un guide Markdown et chaque fichier Lean d'un compagnon Markdown intégral](lean/README.md) : les énoncés et les preuves peuvent être relus sans ouvrir de `.lean`. Le [vérificateur](scripts/README.md), les [journaux et le reçu](verification/README.md) sont également lisibles en Markdown. Voir [la fidélité des énoncés, les témoins et les limites des contrôles](docs/proof-scope.md).

**Supplément de recherche** · [Circulation, chaleur latente et saturation](supplements/enincavortex/README.md) rassemble 143 énoncés Lean vérifiés séparément dans six études. Les effectifs de la version étiquetée restent inchangés.

## Vortex et conditions aux frontières

Les [77 énoncés supplémentaires](docs/enincavortex.md) comparent notamment deux modèles. Les vitesses tangentielles diffèrent à frontières mobiles. À parois fixes, la classe étudiée permet un écart de pression et d’énergie avec des vitesses tangentielles égales. Les deux constructions reposent sur des hypothèses différentes.

## Temps de Jeans et modèles de vortex

Les [sept preuves sur le temps de Jeans](docs/janus.md) précisent le contraste de densité nécessaire pour réduire ce temps d’un facteur dix. Les [86 preuves sur les vortex](docs/enincavortex.md) étudient la fermeture calorique, l’admission sèche et la réponse axiale à une conversion prescrite. L’effet sur la vitesse tangentielle d’un vortex réel reste ouvert.

## Mise à jour Janus et lemmes ECDLP retrouvés

La version du 10 décembre ajoute 39 déclarations Janus intégrées au laboratoire : sous-détermination d'une variation matérielle croisée, transport cylindrique hors de l'axe et loi conditionnelle d'échange radial scalaire. Les exemples matériels sont des modèles d'audit explicitement définis ; ils n'établissent pas toute la théorie Janus. Elle ajoute aussi 17 lemmes algébriques et obstructions ECDLP retrouvés, sans prétention à une accélération cryptanalytique. [Formules Janus](docs/janus.md) · [Portée ECDLP](docs/ecdlp-obstructions.md).

## Nombre de simulations et gain certifié

[Six modules](docs/monte-carlo-draw-budget.md) ajoutent 57 énoncés : budgets entiers issus de bornes de MSE, covariances complètes, biais, coût, intégration conditionnelle des probabilités de perte et de l’Expected Shortfall, et contre-exemple exact à quatre états. Ils évitent de déduire une économie de tirages de la seule variance marginale. Les antériorités sont documentées ; aucune nouveauté scientifique ni accélération de production n’est revendiquée.

## Monte Carlo avec les mêmes tirages bruts

[Quatre modules](docs/monte-carlo-controls.md) ajoutent 33 énoncés : certificat conservateur de gain, erreur de coefficient, préservation de l’espérance sous conditionnement et le long de trajectoires finies, biais dû à un noyau approché, critère variance × coût et contre-exemples exacts. Ils optimisent un estimateur sous hypothèses explicites ; ils ne certifient pas une implémentation de production et ne modifient pas le PRNG.

## Nouvelles preuves Collatz

[Six modules](docs/collatz-montmory-scope.md) ajoutent 57 énoncés : application sur les impairs, rebonds exacts, changements de borne, mémoire affine et normalisation conditionnelle des comptages filtrés. Lean vérifie que chaque départ de 1 à 89 atteint 1 en au plus 73 étapes de la convention accélérée T, avec égalité pour le départ 73. La convergence globale et la valeur numérique proposée de C_Montmory ne sont pas démontrées.

## Nouveaux résultats PRNG

[Trois extensions avec preuves Lean](docs/prng-research-extensions.md) ajoutent 27 déclarations : un défaut invisible aux lois de paires aux décalages impairs, un certificat pour toutes les combinaisons de deux fonctions testées, et une permutation qui améliore un histogramme sans réduire la distance à l’uniformité complète. Ce sont de nouveaux développements formels du projet, fondés sur des outils classiques ; aucune priorité mondiale ni supériorité d’un moteur réel n’est affirmée.

## Vérification

**Contrôle réussi le 17 décembre 2026 : 186 modules recompilés et 1316 théorèmes audités.**

Le [reçu complet](verification/latest.json) indique les heures, les modules
recompilés, les empreintes des sources, les versions et les axiomes de chaque
théorème. Voir aussi le [journal](verification/build.log) et
[l’audit des axiomes](verification/axioms.txt).

Après installation de Lean via Elan et de Python 3.10 ou plus récent :

```sh
cd lean
lake exe cache get
cd ..
python3 scripts/verify.py
```

La version de Lean est imposée par `lean/lean-toolchain` et les dépendances par
`lean/lake-manifest.json`. Ne pas remplacer ces révisions par les dernières versions.
Le vérificateur recompile tous les modules du projet dans un répertoire neuf,
contrôle la couverture du catalogue et de l’audit, puis rejette toute dépendance
axiomatique extérieure à `propext`, `Classical.choice` et `Quot.sound`.
Il refuse notamment `sorry`, `admit`, `native_decide`, les axiomes ajoutés
et les sources modifiées en cours de vérification.

Les dépendances Mathlib utilisent leur cache compilé épinglé ; cette commande
ne prétend pas reconstruire Lean et toute Mathlib à partir de zéro.
Une [procédure hors ligne](docs/reproduction.md) est également fournie.

## Securaw, OpenTimestamps et Bitcoin

Les [empreintes de cette version](timestamps/releases/v2026.12.17/manifest.json) disposent d’un [reçu OpenTimestamps](timestamps/releases/v2026.12.17/manifest.json.ots). La confirmation Bitcoin est à vérifier séparément.

Les [preuves d’horodatage disponibles](timestamps/README.md) sont jointes avec
leurs manifestes originaux, reçus `.ots`, certificats et correspondances
SHA-256 aux fichiers publics. Elles concernent seulement les versions et
fichiers expressément reliés dans l’index. Un horodatage prouve l’existence
d’un engagement sur un contenu ; il ne remplace pas une preuve mathématique.

## Portée de Riemann et d’Andrica

Le dossier des séries arithmétiques formalise des résultats sur les séries de premiers
jumeaux et des estimations élémentaires. Le dossier spectral formalise des
obstructions à des inférences à partir de données finies. **Cette collection
ne revendique aucune preuve de RH ni de sa version étendue.** Les affirmations
de manuscrits séparés non vérifiées ici ne figurent pas parmi les résultats de l'archive.

Les travaux Andrica du 25 novembre 2026 comportent des preuves écrites,
des certificats entiers et un contrôle exhaustif jusqu’à 10⁸, mais leur audit
ne revendique aucun contrôle Lean/Coq. Ils sont donc exclus de cette publication
réservée aux preuves Lean. Il n’est pas affirmé que la conjecture complète
ait été démontrée.

## Provenance et attribution

Les [empreintes et métadonnées des sources](provenance/source-files.json)
identifient les versions importées. Les dates historiques copiées de Git sont
des métadonnées locales, pas des attestations publiques indépendantes.
La publication initiale date du 9 décembre 2026 ; cet instantané est daté du 17 décembre 2026, sans rétrodatation.

Les crédits et limites sont précisés dans [ATTRIBUTION.md](ATTRIBUTION.md).
Le code original est sous [Apache-2.0](LICENSE), et la documentation originale
sous [CC BY 4.0](LICENSES/CC-BY-4.0.txt). Le [périmètre des licences](LICENSING.md)
précise le traitement des copies Markdown, contenus tiers et pièces historiques.
Les dépôts de recherche privés et leurs historiques opérationnels ne sont pas
nécessaires pour reproduire les preuves publiées.

Cette version porte le tag `v2026.12.17`. La version initiale reste identifiée par `v2026.12.09`.
Pour citer un résultat, utiliser [CITATION.cff](CITATION.cff) en précisant la version
ou le commit consulté. Les [consignes de contribution](CONTRIBUTING.md) décrivent
les exigences de preuve, de documentation et de conservation des pièces historiques.
