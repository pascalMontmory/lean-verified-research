# Croissance logarithmique et optimisation de deux termes

[Énoncés, hypothèses et références](../../docs/ecdlp-obstructions.md) ·
[Source Lean](lean/ECDLP/ExponentEnvelope.lean) · [Catalogue](lean/declarations.json) ·
[Reçu](verification/latest.json) · [Compilation](verification/build.log) ·
[Axiomes](verification/axioms.txt)

Ce complément du 16 décembre 2026 réunit neuf théorèmes dans un module
mathématique et une racine d'import. Il est vérifié indépendamment du
corpus du 12 décembre. Le module étudie une expression réelle issue du
guide de Kaiyi Zhang. Il ne contient aucune implémentation cryptographique.

Depuis la racine du dépôt, après la [préparation des dépendances](../../docs/reproduction.md)
avec Lean 4.8.0 et Mathlib à la révision du manifeste, exécuter

```sh
python3 supplements/ecdlp/verify.py
```

Le script copie les sources dans un répertoire temporaire, utilise le
vérificateur du dépôt et écrit les résultats dans ce dossier sous
`verification/`. Seules les dépendances compilées sont réutilisées.
Le contrôle compare les neuf noms du catalogue aux déclarations et à
l'audit des axiomes. L'option `--preflight-only` vérifie uniquement
l'inventaire.

Formalisation et rédaction assistées par Codex. Aucun contrôle des
preuves de Zhang ni revendication de priorité pour ces résultats.
