# 24 décembre 2026 — Sélecteur adaptatif de mélange : coût de communication même avec témoin unique

Statut : réduction mathématique écrite, contrôles exacts exécutés, borne de communication importée de la littérature, originalité de l'application non établie. Pas de nouvelle borne de circuits, pas de compilation Lean, pas de transfert IPS/EF. Note de recherche hors catalogue vérifié.

## Audit cumulatif et sources

Mission relue dans la consigne. Tête initiale de research/p-vs-np : 4fc51b5dd9003a14f5baa21c2b4cfa5295798a21. Arbre du journal (38 notes) recensé ; dernière note linear-shear-selector relue intégralement, rank-branching, permutation-only, independent-offset, crossing-height-energy, integral-degree-restoration consultées de manière ciblée ; relecture exhaustive non accomplie (appel groupé dépassant la limite d'outils). README racine relu. Commit cee50932184204f31f5347b1e4234f3611c56a98 accessible, fichier rank-branching identifié. Les quatre sources Lean requises relues intégralement : DirectionObstruction cd142f560d90b36500a2729513aeccdc863dcef1 ; AdaptiveBranchCounterexample 581edc2793977fddac45297f441c8e1f24930e99 ; TransferEncodingObstructions 187268314042a664080c447f4dc2a140f13afde6 ; SparseZeroCutoff c5e8b46b2417942218a5327c97db716f0b132544. Le premier contient notamment existence d'un vecteur de noyau, non son coût de calcul distribué ; le deuxième distingue branche figée et transcript effectif ; les autres portent sur annulations et projections. Les notes et le code original relèvent des licences CC BY 4.0 et Apache-2.0 respectivement, selon README/LICENSING.md.

Claude : https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits ; dépôt dual MIT/CC0, selon README public. Sources récupérées et examinées à ce commit : diagonal fe58bacea7d610b36c2717eeeaedc864ff636745 ; crossing c5ffc7df780c2f424207183c8bc5c569fd30a3c7 ; saving bc297a6f7408439b61a6318b90ee5e6b71c3c149 ; invariant 2cbc186cd6dad95a74692782b93436ea294cfcd1 ; halving 41ea3683479d840f6d52de5ef8d165841d006a5b ; conversion 89bd6ff5b882c7079ed35564f19dd0308d0e32d9 ; context 72df9d0602eeb72371a07f65afc913d5e46955af ; Main 27beba2cb492c7ade3aecbf3b598063ac65009b5 ; DataMovement 77648d81edb1bdabe6f4c1bf9123960d0dddffc2 ; Predictors b3baa77183f7866417de4e35420002ae51f16b71 ; Language d11ad80cc80abcf0b684f9e1ded4d5f83c77082b. Lecture ciblée des déclarations et des coûts ; le lemme de réécriture à deux fils exige une somme exacte, deux modes de fusion, énergie somme des charges au carré, et hauteur contrôlée. La proposition saving réduit l'énergie d'une fraction constante, mais augmente le degré ; halving utilise ensuite des hypothèses de translations/lookups bon marché pour restaurer le degré et convertir, avant contradiction. Les coûts sont hypothétiques dans la réduction, pas des axiomes du théorème final. La chaîne Lean passe par no_cheap_data_movement, signed_predictor_bound, quantum_predictor_bound, guessing_is_hard, lookupParity_is_hard, superlinear_bound. Le README Lean (871e9136583da02502c35cfccf1e78b5f660aeeb) déclare Lean 4.34.1 et trois axiomes standards, avec différences de bookkeeping par rapport au papier et absence de formalisation de certaines constantes. Pas d'audit transitif des axiomes ni compilation : lean et lake absents (command -v). PDF blob c9a23a3045a8b77f737150d491e11475c74202ab, ouverture raw échouée, aucune inspection du rendu. Le langage particulier admet O(n log n) portes selon context.tex ; aucune amélioration de preuve ne donnera n^{1+epsilon} pour ce même langage.

Gajesh : nouvel essai du SHA 6cec711c03c2c0ed2acd857c193e5049b9487b74, GitHub 422 sur l'arbre ; recherche de l'UUID 71949bec-ddc8-4933-96ca-42263a7ed15f sans résultat. La soumission exacte et les mentions zero remainder/lane projection restent non vérifiées. Version distincte https://github.com/Gajesh2007/superlinear-circuit-bounds/tree/3380d1789ba4c56e32ae504e7971a57f5ae09e7e : README 9b2ca91d4ec74efc66a4fe7a991e123077b49a7a, LICENSE MIT copyright Gajesh Naik 2026 (818ad99def63efcabb9afff9cb350baaffdddb6e), paper2 8cd70856eaa3c862761f09e7e311d5947043501d récupérés. Paper2 revendique une diagonalisation en P, sommes F2, CAR, restauration et lanes ; paper1 SPACE[O(n)]/ATIME[O(n)] ; ne pas confondre ces classes avec P ou NP. Pas de vérification de n sqrt(log2 n)/5, aucun Lean vérifié. P est inclus dans P/poly ; NP non inclus dans P/poly suffirait à séparer P/NP, mais une borne superlinéaire pour P ne suffit pas.

## Verrou unique : compilation adaptative du sélecteur

La note linear-shear-selector donne un mélange (X,Y) -> (X,Y+Xv) pour une colonne v de y+1 bits et une matrice X de y lignes. Il existe toujours v non nul dans ker X. Peut-on remplacer la somme sur v par un choix adaptatif exact, dont la communication entre deux hôtes contenant chacun une moitié des lignes serait o(y²), même lorsque le témoin est unique ? Ici on étudie le coût d'un protocole interactif classique, non un rang de tenseur ni un test boîte noire de circuits.

Deux tentatives : (A) sélection par énumération locale et envoi de tout X à un hôte : O(y²) bits, calcul de noyau local, retour de v en y+1 bits. (B) sélection adaptative quelconque, avec échanges et hasard publics : obstruction quadratique ci-dessous. La conjecture d'une économie o(y²) par cette compilation générique est fausse. Cela ne contredit pas une somme factorisée, car celle-ci n'a pas à produire un témoin.

## Proposition (réduction écrite)

Pour y=2m, X=(X_A;X_B) binaire de taille 2m x (2m+1), chaque hôte connaît m lignes. Même sous la promesse rang(X)=2m (noyau de dimension 1), tout protocole randomisé interactif produisant le vecteur non nul du noyau avec probabilité >=2/3 pour chaque entrée promise a communication pire cas Omega(m²)=Omega(y²). Le protocole est borné en communication sur toutes les entrées, ou interrompu au budget promis. L'output est chez Bob ; si ailleurs, le transmettre coûte O(m). La borne s'appuie sur le résultat publié de Sun-Wang ou Sherstov-Storozhenko, pas sur une nouvelle borne de rang.

Preuve. Alice possède A et Bob B, matrices m x m sur F2, avec promesse rang(A+B) dans {m-1,m}. Choisir z uniforme dans F2^m avec hasard public. Construire localement

    X_A = [ I | A | 0 ]
    X_B = [ I | B | z ]

Pour un vecteur (u,v,t), les équations X(u,v,t)=0 équivalent à u=Av et (A+B)v=t z. En éliminant les m premières colonnes, rang X = m + rang [A+B | z].

Si A+B est inversible, X est de rang 2m pour tout z ; le seul vecteur non nul a t=1. Si rang(A+B)=m-1, la moitié des z sont hors de son image. Pour ces z, X est aussi de rang 2m, et tout vecteur non nul du noyau a t=0 (et v non nul). Pour les z dans l'image, X n'est pas promis : nous n'exigeons rien du protocole.

Exécuter le sélecteur, transmettre son résultat à l'autre hôte si nécessaire et vérifier localement les deux équations et la non-nullité (O(m) bits supplémentaires). Déclarer singulier si et seulement si un témoin valide avec t=0 est obtenu. Aucun faux positif dans le cas inversible, même si le sélecteur se trompe. Dans le cas singulier, probabilité de détection au moins (1/2)(2/3)=1/3 ; trois répétitions indépendantes donnent erreur <=8/27<1/3. Coût O(C+m). Or la communication randomisée de distinction des rangs m-1 et m est Omega(m²) sur F2 : Sherstov-Storozhenko, The Communication Complexity of Approximating Matrix Rank, ECCC TR24-152, arXiv:2410.20094, FOCS 2025, https://eccc.weizmann.ac.il/report/2024/152/ ; aussi Sun-Wang, STACS 2012, https://doi.org/10.4230/LIPIcs.STACS.2012.477 (problème de singularité général ; la promesse de rang est directement couverte par Sherstov-Storozhenko). Donc C=Omega(m²). L'envoi brut de X_A suivi du retour éventuel du résultat donne O(m²), d'où Theta(y²).

## Pourquoi la somme n'est pas un protocole

Sous la promesse, un index v de y+1 bits suffit pour écrire un sélecteur non négatif à vérification locale : somme sur v non nul de [X_A v=0][X_B v=0]. Elle vaut exactement 1 sur Z. Pour tout Y, insérer la permutation T_v de la session précédente conserve le tenseur identité puisque sur le support Xv=0. Ceci ne réalise pas une nouvelle topologie : le mélange est trivial sur le support. En revanche le contraste exact entre O(y) bits d'index et Theta(y²) bits de communication pour produire ce même témoin montre pourquoi compiler la somme en branche calculée peut annihiler l'économie. La somme non promise vaut 2^dim(ker X)-1 : 1 dans F2, pas 1 en général sur Z (X nul est un contre-exemple). Le coût de produire un témoin ne minore donc pas le coût d'une somme signée, ni la charge quadratique d'un réseau général. Les circuits globaux peuvent déplacer les données autrement ; les hôtes ne sont pas un découpage obligatoire. Ne pas transformer cette proposition en borne générale de circuits.

## Tests exacts exécutés (Python, 1<=m<=3)

Exhaustion de M=A+B (toute matrice m x m) et de z, puis de tous (v,t) non nuls. Vérifie l'existence, le cas inversible, le cas incompatible. La réduction élimine u de manière exacte ; A,B ne sont pas énumérées séparément. 12, 192, 12288 assertions respectivement, total 12492. Couples (M,z) inversibles : 2,24,1344 ; couples singuliers incompatibles : 1,21,1477 (ces derniers incluent tous les rangs déficients). Code exécuté :

```python
from itertools import product
for n in range(1,4):
    mats=list(product(range(1<<n),repeat=n)); c=0; counts=[0,0]
    for M in mats:
        image={tuple((row&v).bit_count()%2 for row in M) for v in range(1<<n)}
        invertible=len(image)==1<<n
        for z in product(range(2),repeat=n):
            sol=[(v,t) for v in range(1<<n) for t in (0,1)
                 if (v or t) and tuple((row&v).bit_count()%2 for row in M)==tuple(t*b for b in z)]
            assert sol
            assert (not invertible or all(t==1 for v,t in sol))
            assert (z in image or all(t==0 for v,t in sol))
            c+=3
            if invertible: counts[0]+=1
            elif z not in image: counts[1]+=1
    print(n,len(mats),c,counts)
```

## Antériorités et limites

ECCC/arXiv/FOCS : résultat de communication ci-dessus déjà connu, y compris pour des problèmes de dimensions d'intersections ; notre réduction particulière au témoin unique est simple, sa nouveauté n'est pas établie. Recherches STOC/CCC sur communication et complexité des preuves non exhaustives. Autre avertissement : les résultats récents de codage de réseaux (Braverman-He https://arxiv.org/abs/2610.10108 ; Zhang-Li-Li https://arxiv.org/abs/2610.09367 ; petits contre-exemples https://arxiv.org/abs/2612.32008, 19 décembre 2026) montrent des avantages sur le routage fractionnaire dans leurs modèles. Notre coût de sélection entre deux hôtes ne réfute pas ces codes, ni une réécriture à plusieurs hôtes. Aucun code tiers copié.

Relativisation, preuves naturelles, algébrisation : aucune barrière franchie ; pas de propriété de tables de vérité large/constructive, pas de traitement de portes oracle ou de leurs extensions. ECCC https://eccc.weizmann.ac.il/report/2016/040/ ; IPS/EF, Grochow-Pitassi https://arxiv.org/abs/1404.3820 ; une borne superpolynomiale IPS impliquerait VP != VNP, non directement P != NP. La présente preuve ne transporte rien vers les extensions arbitraires. Verrou restant : exploiter des indices sommés sans les matérialiser comme témoins, avec un gain de charge net après conversion et restauration, ou changer complètement d'architecture. Aucun dépassement des bornes quasi linéaires.
