# Preuves Lean — guides et lecture Markdown

[Accueil](../README.fr.md) · [Portée des contrôles](../docs/proof-scope.md) · [Reçu lisible](../verification/README.md)

Chaque dossier de projet dispose de son README : formules, hypothèses, limites et index des modules. Chaque fichier Lean possède aussi un compagnon `.md` contenant sa source complète, pour permettre une relecture sans accès aux `.lean`.

| Projet | Déclarations | Dossier ou source Markdown | Guide des formules |
| --- | ---: | --- | --- |
| Janus | 320 | [JanusAudit](JanusAudit/README.md) | [Équations](../docs/janus.md) |
| Schwarzschild–Hilbert | 77 | [SchwarzschildHilbert](SchwarzschildHilbert/README.md) | [Équations](../docs/schwarzschild-hilbert.md) |
| EnincaMath | 52 | [EnincaMath](EnincaMath/README.md) | [Équations](../docs/enincamath.md) |
| EnincaFinance | 54 | [EnincaFinance](EnincaFinance/README.md) | [Équations](../docs/eninca-finance.md) |
| EnincaVortex | 168 | [EnincaVortex](EnincaVortex/README.md) | [Équations](../docs/enincavortex.md) |
| Contributions ouvertes | 1 | [OpenContributions](OpenContributions/README.md) | [Équations](../docs/open-contributions.md) |
| Séries arithmétiques et identités de Farey | 30 | [Montmory](Montmory/README.md) | [Équations](../docs/montmory-riemann.md) |
| Certificats spectraux | 25 | [SpectralTransfer](SpectralTransfer.md) | [Équations](../docs/spectral-transfer.md) |
| Obstructions de complexité | 62 | [Complexity](Complexity/README.md) | [Équations](../docs/complexity.md) |
| Algèbre binaire exacte | 9 | [Exact](Exact.md) | [Équations](../docs/binary-linear-algebra.md) |
| Premiers jumeaux filtrés — transfert exact | 50 | [Transfer](Transfer/README.md) | [Équations](../docs/filtered-twin-primes.md) |
| PRNG et TACM — catalogue Lean | 317 | [PRNG](PRNG/README.md) | [Équations](../docs/prng-tacm.md) |
| Collatz–Montmory — catalogue Lean | 57 | [CollatzMontmory](CollatzMontmory/README.md) | [Équations](../docs/collatz-montmory.md) |
| ECDLP — identités algébriques et obstructions | 17 | [ECDLP](ECDLP/README.md) | [Équations](../docs/ecdlp-obstructions.md) |

[Audit des axiomes : source complète](Audit.md) · [Configuration Lake](lakefile.md)

Une copie Markdown sert à la lecture. La compilation utilise toujours les fichiers `.lean`. La cohérence de toutes les copies se contrôle par `python3 tools/render_markdown.py --check` depuis la racine.
