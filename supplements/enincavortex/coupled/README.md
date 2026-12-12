# EnincaVortex · Air sec, condensation et bilan sur la section

[Réponse en une page](ami-1.pdf) · [Bilan sur la section](disque.pdf) · [Équations et preuves](vortex.pdf)

**EV-Q004 et EV-Q001, 12 décembre 2026.** Ce supplément indépendant présente des candidats à la relecture. Le modèle permet un vortex en air sec et montre que conserver la chaleur de condensation peut réduire la vitesse tangentielle maximale. Le signe dépend des conditions d’alimentation. Les chiffres proviennent d’un modèle idéal et n’ont pas été mesurés sur un réacteur.

- [Vortex sans condensat](Dry.lean) et [étirement](Stretch.lean).
- [Débit du cœur fixé](PROGRESS.md), [encadrement de la densité](DENSITY.md) et [seuil thermique](Switch.lean).
- [Débit total et flux de moment cinétique imposés](DISK.md). Le débit du cœur peut varier. Voir [le bilan](Transport.lean) et [le couplage](Coupling.lean).

## Reproduction

Dans ce dossier, avec Bash, Lean 4.8.0, Lake, Git, diff et Python 3.10 ou plus récent, exécuter

```sh
lake exe cache get
bash verify.sh
```

Mathlib est épinglée à b5eba595428809e96f3ed113bc7ba776c5f801ac. Le premier téléchargement peut nécessiter un accès réseau. Le contrôle utilise un répertoire temporaire, traite les avertissements Lean comme erreurs, audite les [32 énoncés](Audit.lean), les [18 du couplage](DiskAudit.lean) et les [6 des bornes](Check.lean), puis compare les calculs aux sorties enregistrées. Les modules de base réutilisés et les lots antérieurs conservent leurs propres inventaires. Ces nombres ne s’ajoutent pas au décompte de la collection officielle.

Pour le seul calcul par intervalles, exécuter séparément `python3 signed.py`, `python3 certificate.py`, `python3 coupled.py` et `python3 controls.py`. Ces calculs restent extérieurs au noyau Lean. Les sorties de référence sont [verified.txt](verified.txt), [bounds.log](bounds.log), [coupled.log](coupled.log) et [controls.log](controls.log). Les PDF se reconstruisent avec pdfLaTeX à partir de disque.tex et vortex.tex. La fiche courte reprend la première page de disque.pdf.

Les [empreintes](SHA256SUMS) se contrôlent avec `sha256sum -c SHA256SUMS`. Les preuves mathématiques sont conditionnelles. Le dossier ne vaut ni admission par le laboratoire, ni validation expérimentale.
