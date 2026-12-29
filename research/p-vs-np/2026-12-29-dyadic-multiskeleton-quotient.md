# 29 décembre 2026 — Quotients modulaires de sommes dyadiques à squelettes affines multiples

Statut : preuve mathématique écrite, non compilée en Lean, nouveauté bibliographique non établie. Application asymptotique conditionnelle à Wang–Wu 2.1. Documentation originale CC BY 4.0, crédit Pascal Montmory. Aucun changement de preuve formelle. Suite de common-affine-skeleton-dyadic-repair.md et affine-quotient-ladder.md ; tête de départ c1d8e6f22c2137f5d8c908a53301f89463553307.

## Difficulté unique

Supprimer l'hypothèse d'une relaxation affine commune aux termes signés, sans convertir les phases en parité et sans crédit gratuit pour un quotient global. La conjecture testée est qu'un nombre réduit de squelettes, ou une faible diversité de leurs ambiguïtés, pourrait permettre des annulations économiques, malgré les échelles dyadiques différentes. On obtient une obstruction quantitative à cette stratégie sous un contrôle de précision et de codimension. Le cas binaire exact à budget résiduel nul est un cas antérieur du journal, pas une nouvelle découverte.

## Modèle

Graphe physique connexe G à D>=2 sites ; N bits indépendants de demandes, avec chaque source et destination fixées. Entrée et sortie x,y dans F2^N, même ordre. Le groupe j (1<=j<=k) dispose de SON PROPRE squelette affine non vide A_j sur (x,y,z_j), défini par des contraintes affines locales sur G. z_j comprend tous les bits de fil et auxiliaires ; largeur totale W_j<=W. Les groupes peuvent avoir des fils et des contraintes différents. Chaque cellule affine non vide A_jc est contenue dans A_j avec codimension relative b_jc ; ses contraintes supplémentaires peuvent être globales. Pas de partition exigée. Coefficients entiers signés non nuls c_jc et exposants entiers q_jc>=0 variables :

    F(x,y) = Σ_j Σ_c 2^(-q_jc) c_jc Σ_zj 1[(x,y,z_j) appartient à A_jc].

Supposer pour tous x,y : dist(F(x,y) - (1/2)1[y=x], Z)<=epsilon, 0<=epsilon<1/2. Le relèvement d'une somme exacte F2 en demi-entiers est un cas particulier. On n'évalue pas F pour choisir les quotients.

Soit r_j la codimension du domaine de x de A_j, f_j la dimension de sa fibre sur un x admissible, V_j son espace d'ambiguïté des sorties y sur ce x, tau_j=dim V_j, h_j=f_j-tau_j la dimension de la fibre interne à (x,y) admissible. Ces dimensions sont constantes pour un squelette non vide. Définir v2(c)=valuation de |c|, et

    Q_j = max{ b_jc+q_jc-v2(c_jc) : q_jc>v2(c_jc) }, max vide=0,
    B_j = Q_j-h_j-1,
    B = max(0, max_j B_j).

Les cellules avec q<=v2(c) sont toujours entières. Si B_j<0, le groupe est entier point par point : dans une fibre de dimension h_j, une cellule a zéro historique ou une puissance de deux de dimension >=h_j-b_jc, et la valuation suffit. Ces groupes peuvent être omis dans tous les tests modulaires, sans modifier W,k pris comme majorants.

C_lin = minimum de largeur totale d'un transfert exact (projection existentielle égale à la diagonale) sur G par contraintes locales affines. Poser g=(C_lin-W)/(D-1), L=ceil(log2(4k)). Le routage sur un arbre donne g<=N.

## Théorème (preuve écrite)

Pour tout sous-espace U de dimension u et entier 0<=t<=N-u satisfaisant

    2^(N-t) epsilon < 1/2,       g >= 2u+t+B+2L,

il existe un groupe j tel que, pour s_j=dim(V_j inter U),

    s_j <= B_j,       t-L < tau_j-s_j-r_j,       tau_j <= t+B_j.       (1)

En particulier, les groupes ne doivent pas seulement avoir des ambiguïtés à plusieurs échelles : elles doivent résister à une intersection de B_j+1 dimensions avec un quotient commun. Le nombre de cellules d'un groupe ne figure pas directement dans (1).

Preuve. Choisir x uniforme, puis K uniformément parmi les sous-espaces de codimension t contenant U, indépendamment de x. Sommer F sur y-x dans K. Le résultat est à distance au plus 2^(N-t) epsilon de Z+1/2, puisque la diagonale a exactement une occurrence. Pour chaque x,K au moins un groupe a une somme non entière.

Première annulation : pour une valeur fixée de x et de y modulo U, les historiques du squelette j forment une fibre vide ou affine de dimension h_j+s_j. La cellule c réduit cette dimension d'au plus b_jc. Si s_j>B_j, toutes les contributions signées après division sont entières (même quand les cellules se recouvrent). La somme sur K/U reste entière. Deuxième annulation : le test y-x dans K ajoute au plus t contraintes à la fibre de dimension f_j. Si tau_j>t+B_j, alors f_j>=t+Q_j, donc chaque contribution est entière. Seuls les groupes satisfaisant s_j<=B_j et tau_j<=t+B_j peuvent contribuer non trivialement.

Réparation physique payée. Soit D_j^U le domaine des x pour lesquels A_j admet une sortie y avec y-x dans U ; c'est un espace affine (ou vide), de codimension delta_j^U, convention infini si vide. Sur ce domaine, les différences possibles dans U forment une classe modulo U inter V_j. Il y a au plus 2^(u-s_j) classes. En fixer une de cardinal maximal, puis un représentant w de celle-ci. Le domaine où y=x+w est admissible a codimension delta<=delta_j^U+u-s_j. Le décalage par w est local et câblé. La réparation de affine-hash-ladder.md s'applique explicitement : collecter et diffuser le syndrome de delta équations sur un arbre couvrant, coût 2delta(D-1) ; corriger chaque entrée par un inverse à droite de la matrice des équations, restaurer aux destinations par le même syndrome. Entre-temps le squelette translaté contient une diagonale sur le domaine corrigé et ses sorties diffèrent de l'entrée corrigée dans V_j. Choisir tau_j coordonnées dont la restriction à V_j est injective, transmettre les tau_j bits corrigés vers leurs destinations le long de l'arbre et imposer l'égalité correspondante, coût <=tau_j(D-1). Chaque entrée possède un historique, toutes les sorties sont exactes ; l'existence suffit pour C_lin. Ainsi

    g <= 2delta_j^U + 2(u-s_j) + tau_j.

Si D_j^U est vide, la même inégalité est triviale. Pour un groupe candidat, les hypothèses impliquent delta_j^U>=L. Aucun quotient n'a été exécuté gratuitement sur le réseau.

Borne probabiliste. Pour x dans D_j^U, majorer la probabilité de contribution par 1. Pour x admissible hors D_j^U, les différences de sorties modulo U forment 2^(tau_j-s_j) vecteurs non nuls distincts. Un vecteur non nul du quotient F2^N/U appartient à K/U avec probabilité (2^(N-u-t)-1)/(2^(N-u)-1)<=2^(-t), par symétrie (si le quotient est nul, le cas hors D_j^U n'existe pas). La réunion des événements donne une majoration de la probabilité de contribution non entière :

    P_j <= 2^(-delta_j^U) + 2^(-r_j) 2^(tau_j-s_j-t).

Si tous les candidats avaient tau_j-s_j-r_j<=t-L, chaque P_j serait <=2*2^(-L). La somme sur k groupes serait <=1/2, alors que pour chaque x,K au moins un groupe doit contribuer non trivialement. Contradiction. CQFD.

## Corollaire de comptage

Soit t0 le plus petit entier t dans [0,N] vérifiant 2^(N-t) epsilon<1/2 (il existe). Pour g>=8L, poser

    u0=floor(g/4), tmin=max(t0,L+B), tmax=floor(g/4)-B,
    J=max(0,1+floor((tmax-tmin)/(L+B))).

Prendre t=tmin,tmin+L+B,...<=tmax. Pour tout U de dimension <=u0, les hypothèses du théorème sont remplies : 2u+t+B+2L<=3g/4+2L<=g et t+u<=N. Les intervalles (t-L,t+B] sont disjoints et ne contiennent que des dimensions >=B+1. Si dans un de ces intervalles il y avait au plus floor(u0/(B+1)) espaces V_j distincts, choisir B+1 vecteurs indépendants dans chacun et prendre leur espace engendré U. Sa dimension serait <=u0 et toute ambiguïté de cet intervalle aurait s_j>=B+1>B_j, contredisant (1). Donc, pour M le nombre total de V_j distincts,

    M >= J (floor(u0/(B+1))+1).

En particulier si L+B+t0=o(g), alors M(B+1)(L+B)=Omega(g^2). Ce n'est pas une borne sur le nombre de descriptions des cartes de base. Si B=0 et epsilon=0 on retrouve le mécanisme de quotient binaire antérieur.

## Application conditionnelle au rafraîchissement

Pour le certificat C, N=aD(D-1), degré borné, max_j Σ_e b_ej^2=O(a^2 D^3), log2 k=O(aD). Cauchy-Schwarz donne W=O(aD^2). Si Wang–Wu 2.1 est valide, C_lin=Omega(aD^2 sqrt(log D)) et g=Omega(aD sqrt(log D)). Les contraintes affines peuvent être homogénéisées par translation d'une solution pour x=y=0, les variables internes locales éliminées, les scalaires étendus à la clôture algébrique de F2 sans changer l'image linéaire ; compléter par demandes locales et arêtes de largeur zéro selon le modèle du théorème. Sous B=O(aD) et t0=o(aD sqrt(log D)), la borne exige M=Omega(log D) ; sous B=O(1), elle exige M=Omega(aD log D). La preuve de Wang–Wu n'est pas auditée intégralement. Cette conséquence ne contredit pas k=2^O(aD).

Pour des cartes locales XOR/AND/NOT, le relâchement des H portes AND, suivi de la fixation de leur premier opérande, donne b<=2H par cellule ; le relèvement par q=1 donne B_j<=2H-h_j. Toutes les contraintes supplémentaires propres au groupe doivent être payées. Ceci n'est pas un contrôle de H pour la construction générale.

## Deux tentatives non équivalentes et contre-exemples

1. Quotient par une seule direction comme en F2 : trois bits de sortie libres, une cellule y0=0, coefficient 1 et q=2, x fixé. Pour U engendré par e0,e1, la fibre contient deux historiques et contribue 1/2, non zéro modulo 1. Ici B=2 ; avec les trois directions, la cellule contribue 4/4=1. Inversement h bits internes réellement libres et un facteur 2^(-h-1) conservent une contribution 1/2 (B=0 malgré q=h+1). Ajouter un bit libre sans ajuster le dénominateur modifie la phase. La grandeur utile est donc la valuation résiduelle après comptage des fibres, non q seul.

2. Inventaire fini de cartes => peu de squelettes : pour R paires indépendantes, (1/2) produit_i(1-1[y_i≠x_i]) = (1/2)1[y=x]. Le développement utilise seulement deux cartes élémentaires mais possède 2^R espaces d'ambiguïté distincts : pour chaque sous-ensemble des coordonnées, sortie libre sur ce sous-ensemble et différence fixée à 1 ailleurs, coefficients +/-1, q=1, b=h=0. Ce n'est pas un certificat économique ; il réfute l'inférence sur M à partir du seul inventaire de cartes. La répétition de gabarits et les choix adaptatifs de compression.md ne suffisent donc pas à établir la petite diversité.

## Verrou précis

Pour progresser vers un mécanisme au-delà des bornes quasi linéaires, il faudrait soit construire un certificat échappant à (1) avec coûts d'évaluation effectifs, soit démontrer que la compression répétée de Gajesh impose après regroupement réellement payé M(B+1)(L+B)=o(a^2 D^2 log D), L+B+t0=o(aD sqrt(log D)). Le théorème conditionnel exclurait alors cette sous-classe. Il ne prouve pas cette hypothèse de regroupement. Pour Claude, il faut une approximation modulaire uniforme de chaque entrée du tenseur ouvert de transfert, pas seulement la précision de la contraction fermée. Les échelles variables et les multiplicités effectives doivent être contrôlées ; aucune conversion gratuite. Pour IPS/EF, les extensions non affines peuvent faire croître B sans borne utile ; une identité sur le cube ne donne pas une identité polynomiale formelle. Aucun transfert avec extensions arbitraires.

## Tests exacts réellement exécutés

Python Fraction, seed 20261229, script dyadic_multiskeleton_quotient_test.py, SHA256 07c391bb8b30e1f3c681e6893c27dab38e4a7e2da894dab87da20cbfa2a86533, fourni avec le rapport (pas dans ce commit). Cellules signées 1266 ; partitions en décalages 3252 ; réparations algébriques 21756 ; sommes modulaires 104424 ; bornes probabilistes 9372 ; quotients 4028 ; squelettes 484 ; squelettes entiers 44 ; seuil exact 4 ; normalisations compensées 29 ; paramètres de comptage 19847 ; termes de répétition 87380. Toutes assertions réussies. Tests finis de fibres, probabilités, sections et comptage ; pas des réalisations physiques asymptotiques. Lean/lake/elan absents, aucune compilation ni audit transitif.

## Audit et provenance

- Personnel : branche research/p-vs-np uniquement. README, docs/complexity.md, 4 modules Lean intégralement lus, journal listé (170 entrées), notes récentes ciblées dont common-affine-skeleton-dyadic-repair, affine-quotient-ladder, affine-hash-ladder, claude-modular-scale-repair, gajesh-local-postselection. Pas de MISSION.md/JOURNAL.md séparés dans ce listage ; pas de relecture intégrale des 170 entrées. Commit cee50932184204f31f5347b1e4234f3611c56a98 et note rank-branching relus. Blobs DirectionObstruction cd142f560d90b36500a2729513aeccdc863dcef1 ; AdaptiveBranchCounterexample 581edc2793977fddac45297f441c8e1f24930e99 ; TransferEncodingObstructions 187268314042a664080c447f4dc2a140f13afde6 ; SparseZeroCutoff c5e8b46b2417942218a5327c97db716f0b132544. Pas de branche fictive, de tags de chemin ni de reconstruction par sketch supposée.
- Claude : https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits ; licence MIT/CC0 1.0, exceptions tierces. Sept TeX sous tex/ récupérés, lecture ciblée. Saving multiplie le croisement de N bits par 2^N ; fonctions entières, 10r<=9N+512, 256r'<=511N+512. Invariant utilise des échelles positives variables ; Halving réduit le produit charge-nombre de sites ; Conversion kappa=4*10^8 d0(T+1)(kappa0+1), précision par terme 2^(-[w+nu*2^k+n]). PDF blob c9a23a3045a8b77f737150d491e11475c74202ab, base64 récupéré (1313847 caractères), téléchargement/rendu impossible, non lu. Main, DataMovement, Predictors, Language, Statements, Diagonalization récupérés et examinés ; aucun marqueur explicite axiom/sorry/admit/native_decide détecté dans ces six fichiers, pas un audit transitif. README Lean annonce 4.34.1 et trois axiomes standards propext, Classical.choice, Quot.sound ; constantes papier non toutes formalisées. DataMovement disjonction existence de Stage, Predictors overhead L^k indépendant du nombre J de niveaux, adresse >=L^J, Language remplit l'entrée par des lots. Diagonalization no_halving requiert entrée courte, échelles et erreur (c+1)^R/2^k ; contradiction à 1/2. Le problème de permutation a une borne supérieure O(n log n), donc changer de cible pour dépasser quasi-linéaire.
- Gajesh : https://github.com/Layr-Labs/circuitbreaker-llm-verifier/pull/1152 ; SHA 6cec711c03c2c0ed2acd857c193e5049b9487b74, PR créée 2026-12-15 20:04:21Z, replay 71949bec-ddc8-4933-96ca-42263a7ed15f confirmé. Borne annoncée N sqrt(log2 N)/5, reste terms vide, lane_endpoint exposant 1. Langage uniforme total NP, préfixe floor(sqrt N), témoins hors entrées, temps et longueur polynomiaux ; B2 exact non uniforme fan-out/profondeur arbitraires. Geometry autorise cartes locales arbitraires et sommes exactes F2 ; compression utilise gabarits fixes, codes préfixes, choix adaptatifs ; diagonal.md annonce une borne n^(1+nu) conditionnelle aux graphes de walks.md ; transfer.md est un transfert par prédicats NP à requêtes courtes. Chaîne entière non auditée. Huit fichiers modifiés aucun Lean, LICENSE absent au commit, licence non confirmée. Statut Valid non utilisé comme preuve.
- Wang–Wu : The Nonexistence of Hadamard Expanders, https://hexagonmath.org/2612.02768v1, v1 du 16 décembre 2026. PDF pp. 7–8 effectivement rendues/examinées, théorème 2.1 annonce le coût c aD² sqrt(log D)/log(2d) sur contraintes linéaires locales, y compris clôture algébrique. Prépublication, non auditée intégralement. Ne pas supposer que sa métrique satisfait toutes les identités de geometry.md.
- Antériorités recherchées de façon ciblée, non exhaustive (ECCC/arXiv/STOC/FOCS/CCC) : Forney–Gluesing-Luerssen, codes sur graphes ; Guruswami–Kopparty, subspace designs ; Lovett ECCC TR14-141, codage réseau non linéaire ; Grochow–Pitassi FOCS 2014, IPS ; Santhanam–Tzameret ECCC TR21-138, diagonalisation itérative IPS. Les arguments de quotient, valuation et réparation linéaire sont classiques dans leurs ingrédients ; nouveauté éventuelle limitée à la contrainte simultanée (1) et au comptage pour plusieurs squelettes signés avec budget résiduel. Barrières Baker–Gill–Solovay, Razborov–Rudich, Aaronson–Wigderson : pas de propriété naturelle démontrée ni de franchissement ; les oracles ou extensions algébriques arbitraires peuvent sortir du modèle. Aucune nouvelle borne générale ni séparation P/NP.
