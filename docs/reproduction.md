# Reproduction

[Accueil](../README.fr.md) · [English overview](../README.md) · [Vérification](../verification/latest.json)

Le chemin standard est donné dans le README. `lake exe cache get` récupère
les dépendances épinglées ; `python3 scripts/verify.py` compile les 186 modules
publics dans un répertoire neuf et contrôle les 1316 théorèmes.

Pour un environnement hors ligne déjà préparé :

```sh
python3 scripts/verify.py \
  --lean /chemin/lean-4.8.0/bin/lean \
  --packages-dir /chemin/packages \
  --dependency-path /chemin/dependances/lib:/chemin/mathlib/.lake/build/lib
```

Inclure dans `--dependency-path` les répertoires d’objets des dépendances
transitives nécessaires (Batteries, Qq, Aesop, ProofWidgets, Mathlib).
Les révisions Git de chaque paquet sont comparées au manifeste.
Les répertoires qui contiennent des objets compilés du projet sont refusés.
Cette option ne doit contenir que des dépendances préparées dans la chaîne épinglée.

Les fichiers `.olean` du projet ne sont pas distribués. Les sorties locales
vont dans `.verification-build/`, ignoré par Git. Le reçu est écrit dans
`verification/latest.json`, y compris si la compilation échoue.
Seul `status: passed` avec la liste complète des sources et axiomes constitue
un résultat positif. L’exécution réutilise les dépendances compilées : elle
n’est pas une reconstruction du compilateur ni un contrôle par un second noyau.

`python3 scripts/verify.py --preflight-only` ne vérifie que l’inventaire et
les échappatoires textuelles ; ce n’est pas une compilation Lean.

## Reprise du contrôle du 12 décembre

Le premier processus a reçu un signal d’arrêt au module 124. Une adaptation
locale du vérificateur a repris au début de ce module dans le même répertoire
neuf, après contrôle des empreintes des sources et inventaire des 123 objets
déjà produits. Elle a comparé les empreintes de ces objets avant et après
l’audit complet des axiomes. Le reçu indique le moment de la reprise.
La commande standard ci-dessus permet de tout recompiler en une seule passe.

## Compilation parallèle

La commande `python3 scripts/verify.py --jobs 5` autorise cinq compilations simultanées. Chaque module attend la réussite de ses dépendances. Le contrôle final des axiomes commence après la dernière compilation. La valeur par défaut reste 1.
