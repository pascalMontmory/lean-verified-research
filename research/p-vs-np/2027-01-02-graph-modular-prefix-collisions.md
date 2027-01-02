# 2 janvier 2027 — Collisions modulaires à pivot conditionné : couverture constante à la précision originale

Statut : preuve mathématique écrite ci-dessous, à auditer indépendamment ; non compilée en Lean, hors catalogue formel ; originalité internationale non établie. Texte original CC BY 4.0, script original Apache-2.0 selon LICENSING.md. Parent observé 78cbb8ce44619bf2aba5fa712c1b2d0dc08b37c1. Difficulté unique : supprimer la perte de précision pour des groupes de résidus arbitraires, sans imposer des signes indépendants ni la compatibilité des systèmes affines modulo quatre.

## 1. Modèle et résultats

Même modèle que graph-modular-conditional-entropy et graph-modular-correlated-signs. Graphe fini sans boucles sur k>=2 sites ; D bits indépendants portés par les arêtes ; d_i=2^(nombre de bits incidents) ; M=prod_i d_i=2^(2D). W est l'indicateur entier de la cohérence des deux ports de chaque bit. S=sum_j T_j=W/2+Z+E, Z entier, |E|<=epsilon entrée par entrée. T_j dyadiques signés, aucune borne de hauteur. b_j(i) est le log2 de l'ordre du groupe des lignes de T_j modulo 1 à la coupe singleton i. Affecter chaque terme au site minimisant b_j(i)/d_i ; G_i est le produit direct des groupes affectés ; B_i=log2|G_i| ; b=sum_i B_i/d_i=sum_j min_i b_j(i)/d_i. g_i(a) désigne le tuple des étiquettes de la ligne a. L'argument vaut aussi pour les groupes de résidus finis d'ordre quelconque, donc en particulier les tenseurs rationnels.

**Théorème.** Pour tout site i et toute fraction alpha=m/d_i avec 1<=m<=d_i, on a
    b >= alpha (1-4 epsilon^2 M alpha)/(2 ln 2).
En particulier, si au moins un d_i>=8 et epsilon<=2^(-D), prendre alpha=1/8 (entier puisque d_i est puissance de deux) :
    b >= 1/(32 ln 2) > 1/32.
Cette constante ne dépend ni de k, ni de D, ni de la hauteur des dénominateurs. Ce n'est pas la couverture optimale 1.

**Second corollaire du même mécanisme.** Pour tout 0<eta<1 et 0<delta<1/2 tels que h_2(delta)<eta, si
    epsilon <= (2 delta)^(k/2)/(2 sqrt(M)),
alors b>1-eta. Ainsi, à graphe fixe, toute marge constante par rapport à la couverture 1 ne requiert qu'un facteur constant de précision supplémentaire (et non O(log r) bits pour un graphe épaissi de r bits par arête). En particulier b>=1-o(1) si epsilon sqrt(M) tend vers zéro, sans condition sur la vitesse pour k fixe. L'énoncé exact b>=1 à epsilon=2^(-D) reste ouvert pour les graphes généraux.

## 2. Preuve écrite : pivots locaux garantis plutôt qu'imparité rare

### 2.1 Budget d'entropie ordonné

Ordonner les d_i coordonnées locales par poids strictement croissant : pour le bit global e, poids +2^e à un port et -2^e à l'autre, multiplié par sa valeur. L'injectivité locale vient de la plus grande puissance non annulée ; toute configuration cohérente a poids total zéro. La configuration cohérente uniforme a marginale uniforme à chaque site. On raisonne d'abord sur un site, en omettant i.

Pour le préfixe [a], X_1,...,X_a sont des bits indépendants uniformes et Y_a=sum_{l<=a} g(l) X_l dans G. Poser Y_0=0. Tirer X' indépendamment de X conditionnellement à Y_a, dans la même fibre uniforme. U=X-X' a des coordonnées dans {-1,0,1}, annule le groupe, et ne porte que sur le préfixe. Poser
    p(a)=Pr[U_a != 0], q(a)=2p(a).
Si theta=Pr[X_a=1|Y_a], p(a)=E[2 theta(1-theta)] et 0<=q(a)<=1.

L'incrément Delta_a=H(Y_a)-H(Y_(a-1)) vaut I(X_a;Y_a)=1-E h_2(theta), car conditionner sur X_a ne fait que translater Y_(a-1). La dérivée seconde de h_2(t) est -1/(ln(2) t(1-t))<=-4/ln(2). Intégrer autour de 1/2, où h_2=1 et sa dérivée est nulle : 1-h_2(t)>=(2t-1)^2/(2 ln 2), y compris aux extrémités par continuité. Donc
    1-q(a)=E[(2 theta-1)^2]<=2 ln(2) Delta_a.
En sommant les incréments :
    sum_{a=1}^d (1-q(a)) <= 2 ln(2) H(Y_d) <= 2 ln(2) B.     (1)
Cette charge porte sur les préfixes réalisables successifs. On ne suppose pas qu'une collision arbitraire, ni qu'une forme détectable, possède une probabilité constante.

### 2.2 Collision conditionnée sur un pivot déterminé

Si p(a)>0, retenir la loi précédente conditionnée sur U_a != 0. Toute réalisation U vérifie g(U)=0, U_a=+/-1 et U_l=0 pour l>a. Avant ce conditionnement,
    E[U U^T] = 2 E Cov(X|Y_a) <= (1/2) I_a
au sens de Loewner : c'est la loi de covariance totale, puisque la covariance inconditionnelle de X vaut I_a/4. Le complément de l'événement U_a != 0 contribue une matrice positive. Il suit pour la loi conditionnée que
    q(a) E[U U^T | U_a != 0] <= I_a.                        (2)
Aucun choix indépendant des signes des coordonnées n'est imposé. L'annulation entière modulo 1 est exacte à toute hauteur.

### 2.3 Choix simultané et contradiction pour un pivot cohérent

Soit x=(a_1,...,a_k) cohérent, tous q_i(a_i)>0. Pour chaque site, tirer indépendamment U_i selon la loi (2) au préfixe a_i. Le rectangle prod_i [a_i] ne contient QU'UNE configuration cohérente : x. En effet, tout autre tuple du rectangle a au moins un poids local strictement plus petit, aucun plus grand, donc son poids total serait strictement négatif. En conséquence,
    W(U_1,...,U_k)=prod_i (U_i)_(a_i)=+/-1
pour TOUT choix des collisions conditionnées. C'est l'étape qui retire l'événement global rare de la preuve par entropie conditionnelle du matin. Le pivot est fixé avant de tirer U, pas après observation de l'erreur.

Les termes T_j contractés au site qui leur est affecté ont des coefficients entiers (g_i(U_i)=0) ; toute contraction aux autres sites est entière et conserve cette propriété. Donc S(U) et Z(U) sont entiers, tandis que W(U)/2 est demi-entier non entier. Nécessairement |E(U)|>=1/2 pour toute réalisation.

En utilisant l'indépendance entre sites, la covariance brute de U_1 tensor ... tensor U_k est le produit tensoriel des matrices (2). Ce produit est majoré par I/(prod_i q_i(a_i)) : c'est la monotonie du produit tensoriel sur les matrices positives (ou une diagonalisation de chaque facteur). La norme de Frobenius au carré de E restreinte au rectangle est au plus epsilon^2 prod_i a_i. Ainsi
    E_random [E(U)^2] <= epsilon^2 prod_i a_i / prod_i q_i(a_i).    (3)
D'où le certificat suivant : tout x cohérent avec q_i(a_i)>0 et
    4 epsilon^2 prod_i a_i < prod_i q_i(a_i)
interdit la reconstruction. L'usage du carré n'est pas un minorant statique par moments des entrées : il contrôle l'erreur après des annulations exactes et un pivot déterministe.

### 2.4 Sélection par un budget total de défauts

Fixer un site i_0 et alpha=m/d_i0. Pour x cohérent uniforme, poser R(x)=sum_i(1-q_i(a_i)). Par (1) et les marginales uniformes, E R <= 2 ln(2) b. Conditionner la sélection de x sur a_i0<=m, événement de probabilité alpha. R>=0 implique E[R|a_i0<=m] <= 2 ln(2) b/alpha.

Si b<alpha(1-4 epsilon^2 M alpha)/(2 ln 2), le membre droit de la condition est positif, et un x de cet événement vérifie R(x)<1-4 epsilon^2 M alpha<=1. Tous les q_i(a_i) sont positifs et leur produit est >=1-R(x) (union bound, ou induction sur les facteurs dans [0,1]). Il est donc strictement >4 epsilon^2 M alpha. Puisque prod_i a_i<=M alpha, le certificat (3) donne une contradiction. Si le membre droit de l'énoncé est non positif, l'inégalité est triviale. Cela démontre le théorème. A epsilon=1/sqrt(M), alpha=1/8 donne 1/(32 ln 2). QED écrit.

### 2.5 Marge constante

Si p(a)<=delta, l'erreur du prédicteur optimal de X_a sachant Y_a est E min(theta,1-theta)<=p(a). Par concavité et symétrie de h_2, H(X_a|Y_a)<=h_2(p(a))<=h_2(delta). Donc Delta_a>=1-h_2(delta) et il y a au plus B/(1-h_2(delta)) mauvais pivots par site. Si b<=1-eta, leur proportion totale sur une configuration cohérente uniforme est <=b/(1-h_2(delta))<1. Sélectionner une configuration cohérente n'ayant aucun mauvais pivot. Tous les q_i(a_i)>2delta ; avec epsilon<= (2delta)^(k/2)/(2 sqrt(M)), (3) est strictement <1/4. Contradiction. QED écrit.

## 3. Tentatives distinctes, contre-exemple et traduction en coût

(i) Un pivot signé existant ne garantit pas une bonne collision. Dans Z/(2^a), a>=2, prendre les a-1 premières étiquettes 1,2,...,2^(a-2), puis 2^(a-1)-1. Les sommes du premier préfixe occupent [0,2^(a-1)-1] sans répétition ; la translation par la dernière étiquette partage exactement un élément avec cet intervalle. Seule une fibre de taille deux permet de changer le dernier bit. Sa masse est 2/2^a, et la probabilité conditionnelle de le changer est 1/2. Donc p(a)=2^(-a), bien qu'une relation signée existe. Ajouter arbitrairement beaucoup d'étiquettes nulles ensuite, pour obtenir une dimension puissance de deux et un budget relatif a/d arbitrairement petit. Cela réfute un seuil uniforme pour CHAQUE pivot signé, pas la sélection globale (1). Il ne s'agit pas d'une reconstruction de W/2.

(ii) Les relèvements à signes indépendants sont déjà réfutés par la note parente modulo quatre. Les signes affines de cette note sont efficaces sur des familles spécifiques, mais ne fournissent pas toujours un système compatible à plus grande hauteur. La présente loi conditionnée ne requiert ni un relèvement signé indépendant ni un système affine : elle autorise des corrélations arbitraires dans chaque fibre, facturées par q(a). La conjecture spécifique des supports à signes affines arbitraires n'est pas résolue ici.

(iii) La covariance non conditionnée du matin ne donnait qu'un contrôle conjoint avec une probabilité d'imparité potentiellement minuscule. Ici l'imparité vaut 1 avec probabilité un, au prix explicite du facteur 1/q(a). Les préfixes et le budget d'entropie télescopique sélectionnent les pivots sans invoquer un noyau binaire uniforme, ni une rareté statique.

**Conséquence pour un coût de fils réellement factorisé.** Si un terme T_j=2^(-h_j) M_j admet, à un singleton i, une factorisation de son numérateur entier en au plus 2^(l_ji) produits de deux fonctions entières de part et d'autre (p.ex. les valeurs des fils binaires traversant cette coupure), alors les lignes modulo 1 sont dans un groupe engendré par <=2^(l_ji) vecteurs d'ordre <=2^h_j. Donc b_j(i)<=h_j 2^(l_ji). Écrire s_i=log2 d_i. Si chaque terme perd au moins t bits de capacité à UN singleton (l_ji<=s_i-t) et h_j<=H, pour K termes à epsilon<=2^(-D) et un d_i>=8, le théorème impose
    K H 2^(-t) >= 1/(32 ln 2),
    t <= log2(KH)+log2(32 ln 2).
C'est une contrainte à hauteur et nombre de termes facturés, dans le modèle des singletons ; elle prolonge à la précision originale la traduction déjà utilisée pour les coupes orientables. Ne pas la lire comme une borne sur les portes. Les deux partitions croisées de Claude fusionnent les ports différemment et ne sont pas simultanément des singletons d'une même partition. Une étape qui refactorise les termes à des sites différents ne satisfait pas automatiquement la factorisation ci-dessus avec déficit t.

## 4. Tests réellement exécutés

Script original graph_modular_prefix_collisions.py, Apache-2.0, SHA256 9b2677dad678aa0252e639cfd0d7701b2a4beeb971cc637fbb9776c97dd5d1d9. Python 3.13.5, -B -W error, graine 20270102, 10,672 secondes. Arithmétique exacte Fraction et entiers. 352 cas locaux (256 exhaustifs de 4 étiquettes modulo 4 ; 96 échantillonnés dans des groupes produits et des moduli 8 ou 16), 6908 vecteurs de différence distincts comptés par cas, 2625 contrôles de formes quadratiques. Vérification entrée par entrée de l'identité de covariance totale, de la probabilité q par deux méthodes (DP de sommes et paires de fibres), et d'une relaxation rationnelle sum(1-q)<=7B/5. Sur 135 petits cas de graphes, 98 disposaient d'un pivot cohérent avec tous q>0 ; 80 satisfaisaient le certificat à la précision originale. 784 contractions échantillonnées de W, toutes +/-1 ; carrés moyens exacts pour 98 tableaux d'erreur échantillonnés. 30 triangles à budgets non nuls, r=4 ou 5, groupes Z/4, Z/8, Z/16 ou produits (étiquettes initiales échantillonnées, suffixes nuls), b<1/32 ; 51200 pivots admissibles dans le rectangle restreint examinés, 30 certificats trouvés. 11 cas du contre-exemple a=2..12. Toutes assertions réussies. Pas de test exhaustif de reconstructibilité des tenseurs T_j ni de vérification formelle de la preuve générale. Script local fourni au rapport, non publié dans ce commit.

## 5. Provenance, audit et antériorités

Branche research/p-vs-np exclusivement. Répertoires racine, research et research/p-vs-np listés sur cette branche. Pas de MISSION.md ni JOURNAL.md dédiés à ces emplacements (404 confirmés) ; mandat utilisateur, README français et anglais, catalogue docs/complexity.md, LICENSING.md, diff historique cee50932184204f31f5347b1e4234f3611c56a98 et notes récentes (graph-modular-conditional-entropy, signed-lifts, correlated-signs, triangle, pentagon, modular-oriented-cuts, modular-centered-decoding, laminar-dissociated-elimination) consultés à des niveaux différents de détail. Quatre sources Lean intégrales relues : DirectionObstruction cd142f560d90b36500a2729513aeccdc863dcef1 ; AdaptiveBranchCounterexample 581edc2793977fddac45297f441c8e1f24930e99 ; TransferEncodingObstructions 187268314042a664080c447f4dc2a140f13afde6 ; SparseZeroCutoff c5e8b46b2417942218a5327c97db716f0b132544. Leurs énoncés respectifs sont des contre-exemples au test comprimé cubique, à un préfixe fictif, à des encodages F3 et des identités de rang un, pas des minorants généraux. La lecture exhaustive de toutes les notes datées n'a pas été faite.

Claude : https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits . Sept TeX récupérés à ce SHA : diagonal fe58bacea7d610b36c2717eeeaedc864ff636745 ; crossing c5ffc7df780c2f424207183c8bc5c569fd30a3c7 ; saving bc297a6f7408439b61a6318b90ee5e6b71c3c149 ; invariant 2cbc186cd6dad95a74692782b93436ea294cfcd1 ; halving 41ea3683479d840f6d52de5ef8d165841d006a5b ; conversion 89bd6ff5b882c7079ed35564f19dd0308d0e32d9 ; context 72df9d0602eeb72371a07f65afc913d5e46955af. Audit ciblé : taille s2^k, pas évaluation de la somme ; halving au plus A pièces, contraintes A(rho+w4^k+1)<=s et As2^k<=2^w, erreur modulo 1 <=2^(-k) ; dans invariant, R=c log2 n itérations, erreur gamma=(2A)^R 2^(-7n)<=1/4. Notre certificat donne un seuil similaire de contradiction demi-entière mais ne prouve pas cette fermeture universelle, ni une économie de fils sur les deux partitions chevauchantes de saving (10r<=9N+512, 256r'<=511N+512, facteurs entiers de module <=2^(512(N+1)^2)). Halving exige un stage conditionnel à la traduction bon marché et conversion facture les lookup, avec overhead 4*10^8 d0(T+1)(kappa0+1), T>=log2(p^4). Ne pas assimiler notre epsilon a 2^(-k) sans relier D au nombre de sites k de Claude. Les quantités sont différentes.

Sources Lean récupérées : Main 27beba2cb492c7ade3aecbf3b598063ac65009b5, DataMovement 77648d81edb1bdabe6f4c1bf9123960d0dddffc2, Predictors b3baa77183f7866417de4e35420002ae51f16b71, Language d11ad80cc80abcf0b684f9e1ded4d5f83c77082b, Statements bb96f48ed64fa3fe3aa8445b9c86ec57ea1212f2. Statements.SuperlinearBound porte sur un L dans P, tout n assez grand et tout s avec InSize .binary ; DataMovement fait le cas Stage existant ou non, donc l'hypothèse conditionnelle de Halving n'est pas une hypothèse externe déclarée du théorème ; Language utilise lookupParity_mem_P et headerLength pour toutes les longueurs, et perd la moitié de l'exposant. README Lean déclare Lean 4.34.1 et les trois axiomes propext, Classical.choice, Quot.sound. Lean/lake absents ici : aucun build ni audit transitif indépendant des axiomes. PDF récupéré en base64, blob c9a23a3045a8b77f737150d491e11475c74202ab, mais non rendu ni lu : web raw inaccessible, curl échoue DNS. Le README racine d'Anthropic confirme double licence MIT OU CC0 1.0, hors tiers ; fichiers de licence 60548a8bc335b1e361553839413d96203bc9e03e et 0e259d42c996742e9e3cba14c677129b2c1b6311. La borne annoncée pour P est n(log n)^c avec c>0 non chiffré, le plafond de la tâche est O(n log n). Aucun nouveau minorant de portes au-delà de ce plafond n'est déduit.

Gajesh : source primaire https://github.com/Layr-Labs/circuitbreaker-llm-verifier/pull/1152 ; date 15 décembre 2026 20:04:21Z ; PR fermée, commit 6cec711c03c2c0ed2acd857c193e5049b9487b74, replay 71949bec-ddc8-4933-96ca-42263a7ed15f distinct de db91ec1c-6ea5-4798-bae0-24a49353c4b0. Les huit fichiers au SHA récupérés, aucun Lean parmi eux. bound.json 75232945858c65531da6f4660e181c23b19df088 : n sqrt(log2 n)/5, terms=[] (zero remainder), lane_endpoint(1), exact full B2, total uniforme NP, toutes longueurs suffisamment grandes. proof.md e021c6147735330f1974d8b9979746878b805aff : témoin <=(N+2)^500, horloge <=(N+2)^10000. geometry.md 2a901929ab277f0edad4be5fc9e8e76bbc9b6d99 utilise prix admissibles pour sommes ordinaires F2 ; walks.md a044dcbf0336d9142b82dcb3c96c34790b4cad65 suppose des circuits de shift bon marché à longueurs arbitrairement grandes ; compression.md 5f2b679a2ccaa9813bd4fa5f6660b50dce6f37a4 suppose les graphes ; diagonal.md b2e1a5cc4163215168b1de3cfcc795a850ed6b9b annonce n^(1+nu) sous cette condition ; transfer.md 0988fc48f1e42508fcb9bb4735dc8ebc8c10a258 suppose une taille <=floor(N^(3/2)). La projection du score n'est pas une preuve. Pas de licence identifiée à la racine au SHA demandé, licence spécifique non établie ; aucun texte tiers reproduit. L'encodage additif F2 vers demi-entiers modulo 1 ne préserve pas les produits : notre théorème ne valide pas ses prix, son CAT(0), ni la chaîne de transfert. Les deux bornes déclarées pour P et NP sont compatibles avec P=NP.

Antériorités : entropie additive Tao, arXiv:0906.4387, CPC 2010 ; Green–Manners–Tao, arXiv:2306.13403, DOI 10.1002/rsa.21252 ; règles classiques d'entropie et covariance totale. Tenseurs à supports tight, weighted slice rank arXiv:2012.14412. Recherches ECCC/arXiv/STOC/FOCS/CCC : Santhanam–Tzameret ECCC TR21-138, https://eccc.weizmann.ac.il/report/2021/138/ (diagonalisation de formules IPS, STOC 2021) ; Grochow–Pitassi FOCS 2014, arXiv:1404.3820 ; Forbes et al. CCC 2016, DOI 10.4230/LIPIcs.CCC.2016.32. Aucune priorité mondiale établie. Les extensions arbitraires peuvent changer les groupes de résidus et faire chevaucher les coupures ; aucun transfert IPS/EF n'est démontré. Barrières BGS DOI 10.1137/0204037 ; Razborov–Rudich ECCC TR94-010 ; Aaronson–Wigderson ECCC TR08-005. La preuve ne revendique aucun franchissement : elle utilise une structure de sites disjoints, non disponible pour oracles généraux ou extensions arbitraires ; ne définit pas une propriété naturelle utile contre tous les circuits ; aucune analyse d'oracle algébrique complète.

## 6. Verrou restant

Démontrer ou réfuter b>=1 à epsilon=2^(-D), pour tous les graphes de demandes fixes épaissis, sans hypothèse sur les hauteurs. Le nouveau certificat explicite demande un pivot cohérent x avec prod_i q_i(a_i)>4 prod_i a_i/M. La charge (1) ne garantit cela que dans le régime de budget relatif suffisamment petit. Chercher une sélection utilisant la géométrie des ports et la distribution ordonnée de q_i, ou un contre-exemple à ce certificat (distinct d'un contre-exemple à la couverture). Au-delà : partitions chevauchantes, coût des portes et transfert IPS/EF arbitraires restent ouverts. Aucune séparation P/NP ni borne de circuits au-delà du quasi-linéaire.
