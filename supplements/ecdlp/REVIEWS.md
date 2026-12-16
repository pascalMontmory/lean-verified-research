# Relectures du 16 décembre 2026 (UTC)

Les deux revues assistées par des agents Codex distincts ont suivi la
compilation à neuf. Elles portent sur les mêmes sources et le même reçu.
Elles ne constituent pas une évaluation humaine par les pairs.

| Pièce | SHA-256 |
|---|---|
| [MeanWorst.lean](lean/ECDLP/MeanWorst.lean) | `f467496ac9c90e0ac5e74ce1efb0cf10dc3f91c5f0f8e7c0d71e4026b74c0cd7` |
| [Reçu du contrôle](verification/latest.json) | `53d65059c90eb8ad8dd8fc2167ae7df7ec0266e6092b2633187d976d4c73c0bb` |

## Relecture mathématique

**Avis favorable.** Les sept énoncés correspondent à [MW-01 à MW-03](MEAN-WORST.md).
La revue a porté sur les poids nuls, la positivité à partir d'un certain rang,
les inégalités strictes et la portée des quantificateurs. Deux précisions ont
été ajoutées au texte sur la masse des issues maximales et la dépendance du
rang en fonction de la marge choisie. Les preuves restent inchangées.

[Cycle précédent sur le transfert de coût](https://github.com/pascalMontmory/lean-verified-research/blob/36c4ec12ad5607e87e32f0f7ed7b741dc169dafe/supplements/ecdlp/REVIEWS.md)

## Relecture de reproductibilité

**Avis favorable.** Les douze empreintes des fichiers d'entrée, le
compilateur et les sept dépendances correspondent au reçu. La revue a
rapproché les quatre modules, les vingt-sept déclarations dont sept dans
MeanWorst, leurs copies Markdown et l'audit des axiomes. Seuls propext,
Classical.choice et Quot.sound apparaissent. La revue en lecture seule
n'a pas recompilé les sources ni recalculé les empreintes des objets temporaires.

## Contrôle automatisé distinct

Le vérificateur de la collection est exécuté dans un dossier temporaire.
Les dépendances Mathlib épinglées peuvent provenir du cache. Les quatre modules
du complément sont recompilés et les vingt-sept déclarations auditées.
La commande `python3 supplements/ecdlp/verify.py --check` compare le reçu
publié aux entrées, dépendances, version Lean, modules, compteurs, statut
et axiomes du nouveau contrôle. Elle vérifie les copies Markdown du code
et la présence de l'empreinte du reçu dans cette page. Les dates, binaires
du compilateur et objets compilés ne sont pas comparés entre plateformes.

La fiche atteste une revue de portée limitée. Elle ne constitue ni une
signature cryptographique ni une nouvelle validation des sources de Zhang.
