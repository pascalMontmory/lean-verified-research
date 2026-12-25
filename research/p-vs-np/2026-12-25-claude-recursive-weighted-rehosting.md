# 25 décembre 2026 — Réhébergement signé récursif à nombre linéaire d'hôtes

Statut : preuve mathématique écrite d'un lemme intermédiaire, tests exacts exécutés, nouveauté non établie, aucune compilation Lean. Pas de nouvelle borne de circuits, IPS ou EF. Prose CC BY 4.0, script Apache-2.0 selon LICENSING.md.

## 0. Périmètre et provenance

Mission relue dans la consigne. Tête initiale de research/p-vs-np b0406db1b59177bbfb31b25354dbf5fe0238a679. Journal recensé (54 notes datées, pas de MISSION.md ni JOURNAL.md dans ce dossier). Dernière note weighted-signed-rehosting relue intégralement, note direct-rehosting-degree-barrier et historique rank-branching consultés. Pas de relecture exhaustive du journal. README.fr, docs/complexity et LICENSING consultés. Quatre sources Lean récupérées intégralement : DirectionObstruction cd142f560d90b36500a2729513aeccdc863dcef1, AdaptiveBranchCounterexample 581edc2793977fddac45297f441c8e1f24930e99, TransferEncodingObstructions 187268314042a664080c447f4dc2a140f13afde6, SparseZeroCutoff c5e8b46b2417942218a5327c97db716f0b132544. Commit historique cee50932184204f31f5347b1e4234f3611c56a98 retrouvé. Ces modules ne démontrent pas le nouveau résultat.

Claude : https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits ; licence MIT ou CC0 1.0 confirmée dans README racine. Sept TeX prioritaires récupérés : diagonal fe58bacea7d610b36c2717eeeaedc864ff636745, crossing c5ffc7df780c2f424207183c8bc5c569fd30a3c7, saving bc297a6f7408439b61a6318b90ee5e6b71c3c149, invariant 2cbc186cd6dad95a74692782b93436ea294cfcd1, halving 41ea3683479d840f6d52de5ef8d165841d006a5b, conversion 89bd6ff5b882c7079ed35564f19dd0308d0e32d9, context 72df9d0602eeb72371a07f65afc913d5e46955af. Lecture ciblée des énoncés et coûts ; détail de loads.tex (750b906442c78d82491b23e4d1d4ba8ce4513287) et des opérations O2/O3/O7/O8/O9 de networks.tex. PDF blob c9a23a3045a8b77f737150d491e11475c74202ab, accès raw web bloqué, téléchargement container refusé ; pas d'inspection PDF. Main 27beba2cb492c7ade3aecbf3b598063ac65009b5, DataMovement 77648d81edb1bdabe6f4c1bf9123960d0dddffc2, Predictors b3baa77183f7866417de4e35420002ae51f16b71, Language d11ad80cc80abcf0b684f9e1ded4d5f83c77082b récupérés, inspections ciblées des déclarations et imports, non audit transitif. README Lean annonce 4.34.1 et les trois axiomes propext, Classical.choice, Quot.sound. Aucun lean/lake/elan trouvé ; aucun build ou #print axioms exécuté. L'assertion du README n'est pas une vérification indépendante.

## 1. Difficulté et théorème

La note précédente obtient 9(i+4)(i+5)n hôtes de base en une passe, degré 2^i(i+4)(i+5)D, charge maximale 16M. La difficulté : supprimer le facteur i² sur le nombre d'hôtes sans multiplier indéfiniment la charge maximale et sans réintroduire le facteur 576^i du balancing original.

Théorème local (preuve ci-dessous). Reprendre les hypothèses du lemme précédent : G=F2^k, Q=|G|, réseau invariant g-tame, degré D, hauteur h, |U|<=2^i n, n>=2Q, nQ<=g n0, M>=1 ; charges de nœuds <=M pour toutes les données, charge totale des fils <=nQM sur le support. Les charges des fils sont entières, les boucles comptées deux fois pour la charge d'un nœud. Alors il existe un réseau de même groupe et de valeur exactement égale, avec

    |U_final| <= 296274 n,
    load_node <= 32 M pour toutes données,
    D_final <= 2^48 * 2^i * (i+2)^19 D,
    h_final <= 2^16 * 2^i * (i+2)^8 h.

La plus grande charge d'un fil n'augmente pas, la charge totale des fils est conservée sur le support étendu. Tameness <= c(i,D)g, indépendamment de n,k,M et des paramètres de référence. Le résultat est non uniforme. Les constantes sont grossières et ne représentent pas des améliorations numériques pour tous i. Il s'agit d'une amélioration asymptotique en i, avec O(n) hôtes au lieu de O(in) ou O(i²n), et 2^i poly(i) pour le facteur de degré. Une seule fusion dépendant des données O7 peut être réalisée après ajout des gardes hiérarchiques. Ces gardes ne sont PAS une sélection indépendante des chemins aplatis ; l'énoncé pur de pelage à une couche reste distinct.

## 2. Sélection signée, rappel et renforcement de l'expansion

Pour un multigraphe biparti fixe, chaque sommet gauche u de poids w_u>=0 choisit un sous-ensemble non vide p_u de ses arêtes. Une sélection est admissible si à chaque hôte la somme des poids des arêtes sélectionnées (avec multiplicité) ne dépasse pas C. Supposer que pour chaque ensemble gauche non vide S il existe un voisin v dont la somme des poids de TOUTES les arêtes incidentes provenant de S est <=C. Alors la somme signée Z(S) sur les sélections admissibles des sommets de S est 1, avec signe produit_u (-1)^(|p_u|+1).

Preuve rappelée : choisir une arête e partant d'un u de S vers un tel v. Dans la somme où les autres sélections sont non vides et où p_u peut être vide, pondérée par (-1)^|p_u| fois le signe des autres, l'ajout ou retrait de e est une involution de signe opposé qui préserve l'admissibilité. Ainsi Z(S sans u)-Z(S)=0 et induction à partir de Z(vide)=1. Les poids nuls et arêtes parallèles sont autorisés. Ce sont des conditions suffisantes ; pas une caractérisation nécessaire.

Nouveau lemme de graphe de ligne. Pour i>=0, entier t>=2, F=2^i, b=t(i+4), L<=Fn, R=16 t b n, il existe un multigraphe de L sommets gauches, b options par sommet et au plus (16t+1)bn sommets droits, de degré droit <=F, tel que

    |N(S)| >= (1-1/t)b min(|S|,n).

Preuve : choisir indépendamment uniformément b voisins parmi R pour chaque sommet. Pour S de taille s<=n, ordonner ses bs tirages. Si le nombre de voisins est inférieur à (1-1/t)bs, au moins q=bs/t=(i+4)s tirages sont des collisions avec un tirage précédent. Pour n'importe quel ensemble de q positions, la probabilité de collisions à ces positions est <=(bs/R)^q par conditionnement successif ; l'union donne binom(bs,q)(bs/R)^q. Union sur les binom(L,s) ensembles, puis binom(a,c)<=(ea/c)^c et e<4 donnent

    Pr[échec pour une taille s] <= [4 F (n/s) (s/(4n))^(i+4)]^s
                                 = [2^(-i-6) (s/n)^(i+3)]^s.

Somme sur s>=1 strictement <1. Après fixation du graphe, diviser chaque sommet droit en paquets d'au plus F arêtes incidentes ; le nombre de sommets devient <=R+bL/F<=(16t+1)bn, le voisinage ne diminue pas. Pour s>n choisir un sous-ensemble de taille n. On peut supprimer les sommets droits isolés. Le point important est l'exposition des collisions : une estimation brute par les ensembles de voisins ferait intervenir un coût exponentiel en t, incompatible avec la suite.

## 3. Lift invariant et capacité presque conservée

Choisir d=i+4 copies disjointes du graphe de ligne. Dans la copie j, les arêtes de u au site a aboutissent au site a+gamma_j(u), avec gamma_j(u) choisis uniformément et indépendamment dans G. C'est un lift équivariant. Degré gauche B=bd=t(i+4)^2, degré droit <=F, nombre d'hôtes de base <=A n, A=(16t+1)B.

Rappel de l'argument probabiliste de la note précédente, indépendant de t. On peut fixer les gamma tels que pour tout tuple de d ensembles non vides R_j de sites, |R_j|<Q/4, et r=max |R_j|,

    |{(u,a): a+gamma_j(u) appartient à R_j pour tout j}| < n r.  (*)

En effet pour un tuple fixé X_u compte les a admissibles, 0<=X_u<=r, E X_u<=r/4^(d-1). Les X_u sont indépendants sur u, pas sur a. Pour Y_u=X_u/r, convexité : E 2^(dY_u)<=1+(2^d-1)E Y_u. Donc Pr[somme_u Y_u>=n]<=2^(-dn) exp(2^(i-d+2)n)=2^(-dn)exp(n/4)<2^(-dn+n/2). Union sur au plus 2^(dQ) tuples, n>=2Q, d>=4 : échec total <1. Si Q<=4, aucun tuple non vide à contrôler. Les graphes et décalages sont choisis avant les données.

Soit maintenant une borne de poids M' >=8M. La somme totale des poids est W<=2nQM (deux extrémités par fil), et chaque poids <=M'. Choisir

    C = M'/(1-1/t) = t M'/(t-1).

Il suffit de tester les charges entières contre floor(C). Pour tout ensemble gauche non vide S, supposons tous les voisins de S non sûrs (charge incidente de S > C). Dans une ligne de la copie j, soit S_line non vide, W_line son poids. En sommant les charges incidentes de la ligne, le lemme d'expansion impose

    b W_line > C |N(S_line)| >= b M' min(|S_line|, n).

Comme W_line<=M'|S_line|, cela force |S_line|>n et W_line>M'n. Dans chaque copie, les sites occupés forment donc R_j, avec 1<=|R_j|< W/(M'n)<=Q/4. Si Q<=4 contradiction. Sinon (*) donne |S|<nr alors que la copie de r sites exige W(S)>M'nr, incompatible avec W(S)<=M'|S|. Ainsi le pelage pondéré vaut pour tout S et tous poids permis. L'identité signée est applicable avec un accroissement de capacité t/(t-1), arbitrairement proche de 1 en augmentant t.

Pour chaque donnée sur le support, introduire B bits par ancien nœud, un facteur local de signe et un test de non-vacuité et de capacité aux hôtes de ses arêtes sélectionnées. Un hôte de la première arête sélectionnée reçoit effectivement le nœud. Sa charge est <=C puisqu'elle est une sous-somme de la charge réservée. Hors support, les facteurs ne dépendent pas des variables de contraction et la contraction originale est nulle. O9 conserve chaque terme sommé ; O7 conserve la contraction pour chaque donnée étendue, y compris les fils inactifs qui n'ont qu'une affectation de charge 0. O8 étend la borne de capacité à toutes données, sans changer le degré ou la valeur. Les autres paramètres sont ceux de la note précédente.

## 4. Récurrence des tailles et coûts

Commencer avec i_0=i et la borne de poids M'_0=8M, sans modifier le réseau. Garder n,Q constants. À une étape d'indice j avec i_j>=64, prendre t_j=i_j, b_j=t_j(i_j+4), d_j=i_j+4, B_j=t_j(i_j+4)^2, A_j=(16t_j+1)B_j. Le nouvel indice est i_{j+1}=ceil(log2 A_j). Les charges totales restent <=nQM sur le support et les bornes individuelles sont multipliées par t_j/(t_j-1). Pour i_j<64, faire une dernière étape avec t_j=2 puis arrêter.

Pour x>=64, A(x)<=68 x^4, donc i_{j+1}<=8+4 log2 i_j<=i_j/2. Le dernier A<=66*67²=296274. La somme des 1/(i_j-1) sur les étapes non terminales est <=4/64 par la décroissance au moins géométrique lue à rebours. Le produit des accroissements de capacité avant la dernière étape est <=exp(4/64)<2. La dernière étape multiplie par 2 ; la capacité finale est <32M. La suite converge indépendamment de n. La charge totale ne croît pas, ce qui est indispensable au nouvel argument.

Le nombre total de chemins possibles par sommet original est B*=produit B_j ; le nombre de chemins entrants possibles par hôte final est F*=produit 2^i_j. Pour i>=64, somme_{j>=1} i_j <=2 i_1 <=16+8 log2 i. À une étape non terminale log2 B_j<=2+3 log2 i_j<=i_j ; à la dernière étape B_j<=2*67²<2^14. En isolant la première étape, log2 B*<=32+11 log2 i. Donc

    F* <= 2^16 * 2^i * (i+2)^8,
    B* <= 2^32 * (i+2)^11,
    F* B* <= 2^48 * 2^i * (i+2)^19.

Les cas i<64 sont couverts directement par la dernière étape seule. Le contrôle de hauteur est F*h et celui du degré F*B*D, d'abord par composition de O7 et O8. Cela obtient déjà le résultat numérique, même sans l'aplatissement suivant.

## 5. Aplatissement avec gardes conditionnelles, et contre-exemple

On peut effectuer les choix en couches sans construire les copies de fils intermédiaires. Conserver tous les bits de sélection des graphes de chaque couche. Pour chaque sommet intermédiaire, sa charge est la somme des charges initiales dont le chemin choisi a atteint ce sommet ; elle est calculée à partir des données et des bits des couches précédentes, jamais à partir des variables de contraction. Pour les choix vides invalides, fixer un choix par défaut ; leur facteur de garde vaut zéro. Une couche valide a toutes les charges dans le budget de la suivante. Pour une donnée originale sur le support et chaque préfixe valide, la somme des signes de la couche suivante vaut 1. En sommant de la dernière couche vers la première, la somme totale du produit des facteurs vaut 1. Si une couche est invalide, le produit est zéro. Hors support le terme reste zéro même si les budgets ne sont pas satisfaits.

Chaque sommet intermédiaire a au moins un chemin possible depuis un sommet initial (supprimer les hôtes isolés à chaque construction). Choisir un tel chemin en base et le translater : son sommet initial devient propriétaire du facteur de garde et de signe intermédiaire. Cela assigne chaque facteur exactement une fois, indépendamment du chemin effectivement choisi. Multiplier les tenseurs initiaux par leurs facteurs attribués. Tout facteur dépend d'un nombre borné en i de nœuds et de bits : suivre vers l'arrière les préimages possibles des nœuds concernés, puis lire les bits de sélection des voisins partageant un hôte. Les degrés des graphes de toutes les couches sont bornés en i, leur nombre aussi ; les voisinages dans les deux sens sont donc bornés en i. Le même argument borne le nombre de nœuds devenant input-dependent par un facteur en i,D : toute nouvelle lecture de données originales traverse ce graphe de dépendance de degré borné. Les bits ajoutés sont <=somme_j B_j |U_j| Q <=c(i)g lambda n0 (lambda>=1), chaque tenseur lit <=c(i,D)g l0 bits dont <=c(i,D)g lambda auxiliaires. Les contraintes linéaires et les exposants sont inchangés. Cette estimation contrôle la tameness, pas le coût en portes d'évaluation des nouvelles fonctions locales.

Le choix final d'un sommet original est l'un de ses B* chemins possibles, chacun ayant une cible et un décalage fixes. Une seule opération O7 sur ce graphe de chemins suffit : chaque fil possède exactement une copie active (autres copies de charge 0), chaque tenseur initial est actif exactement une fois, au plus F* copies potentielles par hôte, donc degré <=F*B*D et hauteur <=F*h. Puis O8 assure le plafond des charges pour toutes données. O9 et la somme conditionnelle précédente conservent exactement la valeur. Ce n'est pas une présomption de calcul gratuit du matching ni un appel à un solveur global.

Contre-exemple décisif à une tentative non équivalente : un sommet u de poids 1 a deux options vers A et B, chacune de capacité 1. A et B ont chacun une seule option vers H de capacité 1. Les sélections de la première couche {A}, {B}, {A,B} ont signes +,+,- ; la première option choisie reçoit le poids et l'autre nœud a poids zéro. La seconde couche est toujours valide et de signe +1. Somme hiérarchique =1. Si l'on remplace cela par des sous-ensembles indépendants des deux chemins parallèles u→H et une capacité 1, seules les deux sélections singleton sont admissibles ; la somme devient 2. Ainsi la propriété pure de pelage ne se transporte pas automatiquement au graphe aplati. Les gardes dépendant des couches précédentes sont essentielles. Ce contre-exemple ne nie pas l'existence d'un autre graphe à une couche.

## 6. Tests réellement exécutés

tests/claude_recursive_weighted_rehosting_test.py, Python 3 standard library, graine 20261225, SHA256 9241f400d1324159c37e0c35883c1b43d6f9ce252028dbc3db0a582074a1635c, blob Git a2d213e09def862ad26c9b787dfd33c28de1fe3a. Commit du script f2167b6431a188b8edb7c8b19188642f1a36474f, blob relu et identique au script exécuté.

Sortie :
- collision bounds, recurrence chains: (184, 10004)
- layered cases, branches, contractions, nonzero originals: (945, 50513, 50513, 345)
- reconvergent-path counterexample: exact 1 != 2

Sur 1500 essais de petits graphes (3 sommets initiaux, 3 intermédiaires, 2 finaux), 945 satisfont les hypothèses de pelage conditionnel ; les autres sont exclus, pas présentés comme des validations. Les contractions incluent boucles, charges nulles, tables signées et annulations ; les tests identifient les hôtes et ne matérialisent pas tous les fils inactifs. Les 184 bornes de collision sont vérifiées par comparaison entière, les 10004 chaînes par rationnels et entiers, incluant i=10^100 sans construire 2^i. Aucun échec du script final. Ces tests finis ne démontrent pas le lift asymptotique et ne constituent pas une compilation Lean.

## 7. Verrou restant et portée

La croissance quadratique du degré dans saving (16(q+1)D²) n'est pas supprimée. Le lemme hosts est amélioré asymptotiquement, mais halving doit être recalculé avec les nouvelles constantes de charge, g et les coûts des lectures locales ; ne pas substituer aveuglément le nouveau facteur dans Stage. La conversion repose sur des fonctions locales et leur coût de réalisation, non sur la seule valeur du réseau. La note context.tex précise aussi que le langage de permutation/lookup de Claude possède une borne supérieure O(N log N) (N longueur d'entrée) : une puissance N^(1+epsilon) pour ce même langage est donc impossible. Le nouveau mécanisme n'est ni une amplification en N ni une borne de preuves IPS/EF.

Conjecture précise suivante, non démontrée : pour le graphe invariant de la section 3, avec t=i pour i>=64 et t=2 sinon, construire des voisins et listes de voisins inverses indexés par algorithmes uniformes (temps polynomial en i,k,log n par requête d'arête, et 2^i poly(i,k,log n) pour une liste inverse complète), conservant A=(16t+1)t(i+4)^2, B=t(i+4)^2, F=2^i et le pelage pondéré universel. Le simple codage non uniforme des tables n'est pas une telle construction. Une construction forte serait utile à la diagonalisation succincte. Autre verrou, à traiter dans une session distincte : croissance du degré de saving. Ne pas supposer ces deux verrous équivalents.

Antériorités recherchées : Hsieh–McKenzie–Mohanty–Paredes, STOC 2024, DOI 10.1145/3618260.3649705, https://arxiv.org/abs/2302.01212 ; Chattopadhyay–Gurumukhani–Ringach–Zhao, ECCC TR24-133 rev2 https://eccc.weizmann.ac.il/report/2024/133/ ; Bauwens–Zimand, https://arxiv.org/abs/2609.14587 (1-expansion, pas le pelage pondéré) ; FOCS 2019, Sampling Graphs without Forbidden Subgraphs and Unbalanced Expanders with Negligible Error, https://ieeexplore.ieee.org/document/8948701 ; CCC 1997, Regan, Polynomial vicinity circuits and nonlinear lower bounds, DOI 10.1109/CCC.1997.612301 (modèle restreint distinct). Les arguments d'expansion et de composition sont classiques, originalité spécifique du contrôle conjoint des trois coûts et des gardes conditionnelles non établie. Recherche ciblée, pas de revue exhaustive des actes.

Gajesh : réessai du SHA 6cec711c03c2c0ed2acd857c193e5049b9487b74 dans Gajesh2007/superlinear-circuit-bounds et Gajesh2007/math : 422 dans les deux cas. Recherche SHA et UUID 71949bec-ddc8-4933-96ca-42263a7ed15f sans source primaire exacte. Manuscrit distinct du 15 décembre à https://github.com/Gajesh2007/superlinear-circuit-bounds/blob/3380d1789ba4c56e32ae504e7971a57f5ae09e7e/papers/paper2_elementary_p_lower_bound.tex (blob 8cd70856eaa3c862761f09e7e311d5947043501d, MIT blob de licence 818ad99def63efcabb9afff9cb350baaffdddb6e), revendique un langage total de P déterministe (macro PP = mathsf P), circuits B2, n(log2 n)^sigma0, réseaux exacts F2, CAR et lane packing. Arbre de cette version sans Lean. Ne pas confondre avec la soumission exacte n sqrt(log2 n)/5, zero remainder, lane projection, non retrouvée et non vérifiée. Le nouveau lemme ne dépend d'aucune de ces revendications. Claude utilise des sommes signées réelles dyadiques, approximation modulo 1 et des circuits de prédiction/quantique ; le pelage démontré ici est une identité exacte locale, pas une identification des modèles.

Barrières : Baker–Gill–Solovay 1975 DOI 10.1137/0204037 ; Razborov–Rudich ECCC TR94-010 https://eccc.weizmann.ac.il/report/1994/010/ ; Aaronson–Wigderson ECCC TR08-005 https://eccc.weizmann.ac.il/report/2008/005/. Le lemme est valable pour des tables arbitraires de tenseurs de degré borné, mais il n'étend pas la conversion à des portes oracle de degré arbitraire ; aucune démonstration de non-relativisation ou de non-algébrisation. Il ne définit aucune propriété large et constructive de tables de vérité. Aucun franchissement des trois barrières. P inclus NP et P/poly ; une borne superlinéaire, même validée, ne sépare pas P et NP. Aucun nouveau transfert IPS/Extended Frege. Ne pas intégrer au catalogue Lean vérifié.
