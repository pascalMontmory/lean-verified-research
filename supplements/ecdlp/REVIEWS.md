# Relectures du 16 décembre 2026 (UTC)

Les deux revues assistées par des agents Codex distincts ont suivi la
compilation à neuf. Elles portent sur les mêmes sources et le même reçu.
Elles ne constituent pas une évaluation humaine par les pairs.

| Pièce | SHA-256 |
|---|---|
| [CostTransfer.lean](lean/ECDLP/CostTransfer.lean) | `99c0cd0ac6667f50bff0f0619e857ecb4a3c4ebf9110f565cd94375d3c0b9050` |
| [Reçu du contrôle](verification/latest.json) | `8f9451047dc2fb28711b58f697220ed5b33037aabbc2dccdece7c42bb84df175` |

## Relecture mathématique

**Avis favorable.** Les onze énoncés correspondent à [CT-01 à CT-05](TRANSFER.md).
La revue a contrôlé la quantification uniforme des lignes, la couverture
des frais et les deux contre-exemples. Une trace vide pour une infinité
de tailles viole la positivité finale de la somme des charges. Une
correspondance avec une machine reste à construire pour chaque cas.

## Relecture de reproductibilité

**Avis favorable sur la concordance documentaire.** Les onze empreintes
d'entrée du reçu, le compilateur et les sept dépendances ont été contrôlés,
ainsi que la correspondance des vingt théorèmes avec le catalogue,
les copies Markdown et l'audit. Les seuls axiomes relevés sont
`propext`, `Classical.choice` et `Quot.sound`.
Cette relecture en lecture seule n'a pas recalculé les objets temporaires.

## Contrôle automatisé distinct

Le vérificateur de la collection est exécuté dans un dossier temporaire.
Les dépendances Mathlib épinglées peuvent provenir du cache. Les trois modules
du complément sont recompilés et les vingt déclarations auditées.
La commande `python3 supplements/ecdlp/verify.py --check` compare le reçu
publié aux entrées, dépendances, version Lean, modules, compteurs, statut
et axiomes du nouveau contrôle. Elle vérifie les copies Markdown du code
et la présence de l'empreinte du reçu dans cette page. Les dates, binaires
du compilateur et objets compilés ne sont pas comparés entre plateformes.

La fiche atteste une revue de portée limitée. Elle ne constitue ni une
signature cryptographique ni une nouvelle validation des sources de Zhang.
