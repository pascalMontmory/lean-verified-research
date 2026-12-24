# 24 décembre 2026 — Croisements asymétriques et audit des coûts de Stage

Statut : preuve écrite locale, 270310 contrôles rationnels exécutés, pas de compilation Lean ni de nouvelle borne asymptotique. Originalité à établir. Mission relue dans la consigne de cette session ; arborescence du journal et note précédente 2026-12-24-claude-crossing-height-energy relues, quatre modules Lean requis relus (DirectionObstruction, AdaptiveBranchCounterexample, TransferEncodingObstructions, SparseZeroCutoff). Commit cee50932184204f31f5347b1e4234f3611c56a98 accessible, fichier rank-branching. Tête initiale de branche 34ac3abdb3f9f1b099b13aebf9093c81cc00f0f6 ; main 22b5f0382c45a77b13d30a4354fe28f7d193f1b1.

## 1. Verrou : éviter le bourrage des faisceaux de longueurs différentes

Source Claude : anthropics/crypto-notes, version a9d52cd52f439085d5bcb306a8c318cd258878e9, note 000139, MIT/CC0 selon README. Sources tex/{crossing,saving,loads,degree,conversion,halving,invariant,context}, et Lean/Superlinear/{DataMovement,Predictors,Language,Main} consultées de manière ciblée ; diagonalisation relue via le journal précédent. PDF non accessible via web, travail sur TeX. README Lean annonce 4.34.1 et axiomes propext, Classical.choice, Quot.sound, non réauditée transitivement. lean/lake absents ici.

Le lemme précédent donne pour m bits une décomposition en deux termes de 2^m fois le tenseur de deux égalités, avec exposants r<=7m/8+6 et r'<=127m/64+2 sur les deux coupures, hauteur O(m+1). On ne refait pas son interpolation : on modifie la construction du lemme pair de Claude.

Poser n=max(p0,p1), m=min(p0,p1), delta=n-m, p=n+m, Sigma=n²+m², y>=n. Au lieu de compléter le mot court, décomposer le long en m bits communs et delta bits excédentaires. Le tenseur demandé est le produit du tenseur de croisement à m bits et de l'égalité excédentaire, multiplié par 2^(y-m). L'égalité excédentaire est somme de 2^delta produits sur chacune des deux coupures (indexer la valeur du mot excédentaire). Distribuer le produit sur les deux morceaux. Cela donne deux morceaux Psi0,Psi1 dont la somme est exactement 2^y [a=b][a'=b'] et des exposants, respectivement,
- Psi0 : outward s=p (indexation triviale), inward t<=n-m/8+6 ;
- Psi1 : outward s<=p-m/64+2, inward t=p (indexation triviale).
La factorisation vaut dans les deux orientations du fil long. La hauteur reste O(y+1) : les facteurs de l'égalité excédentaire sont des indicatrices, la multiplication par 2^(y-m) et les sommes servant aux gadgets ajoutent O(y+1) bits. Aucune hypothèse sur le réseau ambiant, aucune approximation.

## 2. Inégalité d'énergie uniforme

Prendre alpha=26600, alpha'=27, x0=12/13. Pour n=0 les termes constants sont absorbés par c1(y+1). Pour n>0 poser x=m/n.

Les énergies du lemme pair sont Eout <= (s+1)^2/2 et Ein <= t²+p1². En ignorant les termes O(y+1) provenant des plafonds et constantes additives (uniformes), il faut alpha s0²/2+27(t0²+p1²) <= (alpha+26)Sigma.

Cas x<=x0 : ne pas décomposer, prendre le tenseur entier et zéro, s0=t0=p. La marge d'énergie divisée par n² est au moins
alpha(1-x)^2/2 -27(1+2x)-(1+x²).
Cette expression est décroissante sur [0,x0] et vaut exactement zéro en x0. Donc elle est non négative.

Cas x>=x0, Psi0 : s0=p, t0=n-m/8. La contribution outward ne dépasse pas alpha Sigma. L'inégalité restante découle de
27[x²-(1-x/8)²]-(1+x²)>=0.
Cette expression est croissante sur [x0,1] (dérivée positive) et vaut 17/676 en x0. On a majoré p1 par n, donc les deux orientations sont couvertes.

Cas x>=x0, Psi1 : s0=p-m/64, t0=p. On a p²-s0²=(m/64)(p+s0)>=mn/64. Le gain outward par rapport à alpha Sigma est au moins alpha mn/128. Le surcoût inward plus la marge demandée est au plus (3*27+2)n². Or alpha x0/128-(3*27+2)=5659/52>0. D'où l'inégalité.

Les gadgets exacts de Claude conservent leurs deux topologies ; on a donc le même énoncé pair avec ces constantes et hauteur linéaire. Les erreurs additives O(y+1) sont absorbées dans une nouvelle constante absolue c1, choisie indépendamment de p0,p1,y. Le choix M=32(alpha+alpha') dans Proposition saving devient 852064 (contre 106955392 dans notre note précédente, 684510413440 dans la version Claude). Rapport ~125.52 contre notre note ; ~803355 contre Claude. Cette comparaison est celle de paramètres de preuve, pas un speedup mesuré.

Contrôle exécuté (Python Fraction) : pour n=1..500, m=0..n, les deux choix de p1 (dédupliqués quand n=m), tous les morceaux retenus, assertion exacte alpha*s0²/2+27*(t0²+p1²)<=(alpha+26)*Sigma. 270310 assertions réussies. Les trois marges rationnelles aux seuils ont été calculées exactement. Le test ne remplace ni la preuve analytique ni la formalisation Lean.

## 3. Propagation et limite structurelle

saving.tex, étapes 5-6 : le choix du gadget conserve exactement le tenseur sur les deux types de merges ; mêmes charges <=2y+O(1) et deux fils. L'argument de sélection des couleurs et l'inégalité moyenne n'utilisent alpha,alpha' qu'à travers A=alpha+alpha' et la condition y>=64c1q. M=32A reste valide pour ces estimations ; les autres constantes de tameness doivent être choisies en conséquence. La preuve de fusion donne hauteur <=c(h+y) en remplaçant la borne quadratique du gadget par la borne linéaire (le retrait des boucles contribue O(Dy), D fixé à cette étape). Après j étapes fixées, avec hauteur initiale O(l), la hauteur avant normalisation reste O(l), constante dépendant de j,D,q. Cette amélioration n'élimine PAS la condition y² utilisée pour enregistrer l'énergie dans les données.

loads.tex : D_{s+1}<=16(q+1)D_s², q=18^s, log2 D_j<=17*2^j. Les constructions de coloriage/indexation ne sont pas modifiées par notre lemme. halving.tex : j=M(2t+1), i=3j+t, R=576^i, contrainte suffisante de routage 2^(11i+5)<=v ; le seuil a donc la forme 2^(11((6M+1)t+3M)+5). L'amélioration de M diminue cet exposant pour t fixé mais le degré garanti demeure doublement exponentiel en j. t est fixé par les autres constantes de balancing/routing ; pas d'affirmation qu'il est identique après substitution sans vérifier toutes les dépendances. Les majorations des coûts de conversion en circuits reposent toujours sur look-ups bon marché, kappa=4*10^8*d0*(T+1)*(kappa0+1), et les conditions g²lambda²<=l. La remise à 128 du degré repose sur translations bon marché. Ni l'une ni l'autre ne découle de P=NP.

Le coût dominant de ces majorations est structurel : le nombre de ports croît par carré lors de la fusion, suivi de détours et d'un empaquetage de transpositions. Une hauteur linéaire ne supprime pas ce mécanisme. Prochaine difficulté : trouver une opération de recollement qui ne multiplie pas le nombre de ports par le degré, avec un budget global d'énergie et de tameness ; pas simplement optimiser M davantage. La conversion finale et le choix dichotomique de l'exposant delta restent non réaudités intégralement.

## 4. Source Gajesh enfin localisée — mais distincte de la soumission exacte

Recherche web par SHA, UUID, lane projection et auteur répétée. Nouveau résultat : échange Gajesh/Ryan Williams du 14 décembre indexé sur https://www.teapawt.org/rrwilliams/status/2132344474822922482, qui identifie le dépôt public https://github.com/Gajesh2007/superlinear-circuit-bounds . Arbre main au commit 3380d1789ba4c56e32ae504e7971a57f5ae09e7e, licence MIT copyright Gajesh Naik 2026. Deux manuscrits PDF/TeX du 15 décembre, trois scripts Python, aucun Lean dans cet arbre. README, licence et début de paper2 récupérés. Paper 2 revendique un langage total L_joint dans P, union étiquetée d'un évaluateur universel borné en temps n^200 et de Element Distinctness, avec C_B2>n(log n)^sigma0 pour un sigma0>0. L'argument annoncé est sur F2, avec identité CAR quatre sites, économie six sites, restauration du degré par un circuit hypothétique pour Element Distinctness, empaquetage K=4d² et diagonalisation distribuée. Ces outils méritent un audit ciblé du coût de restauration, mais les assertions du manuscrit ne sont pas encore validées ici.

Paper 1 annonce des bornes proches de n sqrt(log n) pour SPACE[O(n)] et ATIME[O(n)], qui ne sont pas des bornes en NP. Ne pas confondre avec la capture n sqrt(log2 n)/5. Le SHA 6cec711c03c2c0ed2acd857c193e5049b9487b74 n'identifie pas un objet dans ce dépôt (422). La plateforme de la capture est vraisemblablement CircuitBreaker https://www.yukon.org/circuitbreaker (problème explicitement uniform NP, B2, toutes longueurs, résultats provisoires). Son classement consultable ne suffit pas à authentifier la soumission 71949bec-ddc8-4933-96ca-42263a7ed15f. Aucun artefact correspondant ni Lean récupéré. Ne pas déclarer la borne de la capture démontrée.

Antériorités : Ryan Williams https://people.csail.mit.edu/rrw/ai-findings.html, manuscrit décembre 2026, diagonalisation distribuée ; Santhanam–Tzameret ECCC TR21-138 / STOC 2021 / SICOMP 2025 https://eccc.weizmann.ac.il/report/2021/138/ (équivalence VP!=VNP et bornes IPS pour certaines CNF). Alman–Williams arXiv:1507.05106 et Hrubes CCC 2024 déjà identifiés dans le journal précédent. Recherche ciblée, pas de revendication d'originalité. La prépublication distincte Element Distinctness du 4 décembre (Bhattacharjee) ne vérifie pas cette soumission. Les barrières relativisation/algébrisation/natural proofs restent celles analysées dans context.tex ; notre raffinement est structurel, non boîte noire, mais ne constitue pas un franchissement des barrières de P vs NP ou IPS/EF. Aucun transfert vers les extensions arbitraires établi.

Aucun code externe copié, aucune compilation Lean. Le présent fichier est une note de recherche, non un résultat Lean validé.
