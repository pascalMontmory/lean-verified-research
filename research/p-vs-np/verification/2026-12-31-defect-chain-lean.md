# 31 décembre 2026 — Reçu de vérification Lean, chaîne de triangles

Statut : SUCCÈS observé et journal du job récupéré. Ce reçu complète la note 2026-12-31-defect-chain-reconstruction.md, qui indiquait le statut en attente à sa rédaction. Le périmètre est le noyau combinatoire formalisé, pas l'identité Fourier complète, la compilation compacte, ni Halving.

- Run : https://github.com/pascalMontmory/lean-verified-research/actions/runs/53000896466
- Job : 164106529045, conclusion success ; étape Typecheck research proof and inspect axioms success.
- Commit exécuté : 8c69bba17997945ad81488abf8fe036e3985becf, branche research/p-vs-np.
- Source : research/p-vs-np/lean/DefectChain.lean, blob 3c754c9b9cf6bebe62fab6398e16a48631301b74 ; identique au commit c1748dd6f6d20c5a75a5059f255b33823a1ea809.
- Workflow : .github/workflows/pnp-lean.yml, blob 23567dba3483571d0776170046a1f00e127c1da0.
- Lean 4.8.0, x86_64-unknown-linux-gnu, commit df668f00e6c0 ; commande lake env lean "$f".
- Rapport récupéré directement du job, 31 décembre 2026 16:37:40 UTC. Extrait :

```
'PNPDefectChain.step_bound' depends on axioms: [propext, Quot.sound]
'PNPDefectChain.exception_bound_strong' depends on axioms: [propext, Classical.choice, Quot.sound]
'PNPDefectChain.exception_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'PNPDefectChain.decodeStep_encodeStep' depends on axioms: [propext]
'PNPDefectChain.decode_encode' depends on axioms: [propext]
'PNPDefectChain.markCount_encode' depends on axioms: [propext]
'PNPDefectChain.sparse_reconstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
Seven declarations: axiom allowlist passed
```

Le contrôle exige les sept rapports attendus, n'autorise que les trois axiomes standard et rejette les tokens sorry, admit, native_decide, axiom dans le fichier. Le noyau a donc accepté les sept preuves. Mathlib compilée via le cache, pas de reconstruction du noyau ni double vérification indépendante. Le budget des indices, la somme duale modulo 2^b, les coûts du décodeur et le contre-exemple du livre restent des arguments écrits hors périmètre de ce reçu. Pas de certification rétroactive des notes précédentes.

Tests Python : le script publié (blob a63ea5dee68fbdb3dea2ced600aad5ccd910e0dc, SHA256 e84ab5107482da257a511f402cb20771ee3828b6cfa1f79b6d3465a9735292a9) a été réexécuté exactement après comparaison de l'empreinte Git : 265716 vérifications de chaînes, 12 comparaisons du quotient à l'énumération exhaustive des mêmes expressions duales, toutes assertions réussies. Les tests ne certifient pas l'identité duale elle-même indépendamment.

Antériorité complémentaire : Allagan, Voloshin, Morgan, The Bichromatic Triangle Coloring Polynomial of Some 2-Trees, Axioms 15(3), 162, 26 février 2026, DOI 10.3390/axioms15030162 : transferts pour livres, fans et échelles triangulées ; Jacobsen, Salas, Sokal, arXiv:cond-mat/0204587 : matrices de transfert pour bandes triangulaires. La structure à frontière bornée est classique ; nouveauté mondiale de son utilisation dyadique non établie.
