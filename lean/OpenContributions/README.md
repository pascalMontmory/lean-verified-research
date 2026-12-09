# Contributions ouvertes

[Accueil](../../README.fr.md) · [English overview](../../README.md) · [Vérification](../../verification/latest.json)

1 théorèmes. Les formules, domaines et hypothèses exacts figurent dans les déclarations Lean liées ci-dessous.

Les descriptions de portée sont des aides de lecture. Le contrôle Lean porte sur le type exact de chaque théorème. Les numéros d’équations renvoient à leur contexte scientifique, sans certifier intégralement les publications sources.

## Identité de somme filtrée

Pour toute fonction $f:\mathbb N\to\mathbb N$ et tout entier $m\ge3$ :

$$
\sum_{\substack{2^{m-1}+1\le n<2^m\\2^{m-3}\mid n}}f(n)
=f(5\cdot2^{m-3})+f(6\cdot2^{m-3})+f(7\cdot2^{m-3}).
$$

Lean vérifie que le filtre sélectionne exactement ces trois arguments et
réduit la somme. La borne supérieure est stricte. Ce lemme de réindexation
ne constitue pas une résolution intégrale du problème d'Erdős auquel il se rattache.
[Lean : erdos1160_filtered_sum](Erdos1160FilteredSum.md).

## Lecture complète sans ouvrir les fichiers Lean

**1 déclarations dans 1 modules.** Chaque lien Markdown contient les énoncés et les preuves intégrales, avec la même empreinte que la source contrôlée.

| Module | Déclarations | Lecture Markdown | Source compilée |
| --- | ---: | --- | --- |
| Erdos1160FilteredSum | 1 | [Erdos1160FilteredSum.md](Erdos1160FilteredSum.md) | [Erdos1160FilteredSum.lean](Erdos1160FilteredSum.lean) |
