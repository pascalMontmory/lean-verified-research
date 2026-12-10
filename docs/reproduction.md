# Reproduction

[Accueil](../README.fr.md) · [English overview](../README.md) · [Vérification](../verification/latest.json)

Le chemin standard est donné dans le README. `lake exe cache get` récupère
les dépendances épinglées ; `python3 scripts/verify.py` compile les 173 modules
publics dans un répertoire neuf et contrôle les 1146 théorèmes.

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
