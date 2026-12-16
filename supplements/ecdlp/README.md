# Taux logarithmiques et transfert de coût

[Énoncés, hypothèses et références](../../docs/ecdlp-obstructions.md) ·
[Source Lean](lean/ECDLP/ExponentEnvelope.lean) · [Catalogue](lean/declarations.json) ·
[Reçu](verification/latest.json) · [Compilation](verification/build.log) ·
[Axiomes](verification/axioms.txt)

Ce complément regroupe **27 théorèmes**, vérifiés séparément du corpus
du 12 décembre 2026.

- [Neuf théorèmes sur deux coûts concurrents](lean/ECDLP/ExponentEnvelope.lean).
- [Onze théorèmes de transfert](TRANSFER.md) et leur [module Lean](lean/ECDLP/CostTransfer.lean).
- [Sept théorèmes sur la moyenne et le pire cas](MEAN-WORST.md) et leur [module Lean](lean/ECDLP/MeanWorst.lean).
- [Relectures, hypothèses et points ouverts](REVIEWS.md).

Depuis la racine du dépôt, après la [préparation des dépendances](../../docs/reproduction.md)
avec Lean 4.8.0 et Mathlib à la révision du manifeste, exécuter

```sh
python3 supplements/ecdlp/verify.py --check
```

Le contrôle recompile les modules dans un répertoire neuf et compare le
résultat au reçu publié sans le remplacer. Il est inclus dans GitHub Actions.
Sans option, la commande régénère les pièces de vérification locales et le
nouveau reçu doit être relu. L'option `--preflight-only` vérifie uniquement
l'inventaire.

Formalisation et rédaction assistées par Codex. Aucun contrôle des
preuves de Zhang ni revendication de priorité pour ces résultats.
