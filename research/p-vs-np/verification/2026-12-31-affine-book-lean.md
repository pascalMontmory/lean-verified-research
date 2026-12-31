# 31 décembre 2026 — Reçu Lean : troncature du livre pondéré

Statut : SUCCÈS observé, run terminé avec conclusion success, journal du job récupéré. Ce reçu complète la note 2026-12-31-affine-book-compiler.md, statut en attente à la rédaction.

- Commit compilé : a8758fd3436ed9300a8ca42d6f9e083f1130c7e4, branche research/p-vs-np.
- Run : https://github.com/pascalMontmory/lean-verified-research/actions/runs/53009051521
- Job 164133974738 ; étapes Typecheck research proof and inspect axioms et Typecheck weighted expansion : success.
- Source AffineBook.lean blob bbd2ef9cd951399818ae37ae5b2ea6d3f3ae3544 ; workflow blob 2d51d639ebec4402fd46e04b2bd9757951137949.
- Lean 4.8.0, x86_64-unknown-linux-gnu, commit df668f00e6c0 ; commande lake env lean.
- Journal, 17:33:24.9712573 UTC :
  'PNPAffineBook.trunc_exact_mod' depends on axioms: [propext, Classical.choice, Quot.sound]
- Vérification par liste blanche et contrôle des tokens interdits effectués par le workflow. Les sept preuves antérieures de DefectChain ont également passé le contrôle.

Périmètre : troncature récursive modulo 2^k de la somme pondérée avec test entier arbitraire. La preuve Lean ne certifie pas l'élimination affine, la borne optimale de nullité, l'encodage compact, le routage, Halving, ni le transfert IPS. Ces arguments restent écrits, non formalisés. Aucun nouveau minorant général.

Le script affine_book_test.js (blob 1e3058ed7b6ab40844cc5a8db0dc59b6e786ce30) a été généré à partir de la fonction check effectivement exécutée deux fois : 900 instances générées (pas nécessairement distinctes), 4500 comparaisons modulaires, 90 contrôles de cas d'optimalité. Les tests ne constituent pas une certification du coût du circuit. Prose CC BY 4.0, crédit Pascal Montmory ; code Apache-2.0.
