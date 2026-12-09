# Outils documentaires

- [Générateur de copies Markdown : source lisible](render_markdown.md).
- [Illustration analytique PRNG](prng_research_figure.py) : produit les figures des modèles formels, pas des mesures de performance.

Depuis la racine :

```sh
python3 tools/render_markdown.py
python3 tools/render_markdown.py --check
```

Le générateur exige un reçu réussi et vérifie les empreintes des sources contrôlées.
Il ne compile pas Lean et ne remplace pas `scripts/verify.py`.
