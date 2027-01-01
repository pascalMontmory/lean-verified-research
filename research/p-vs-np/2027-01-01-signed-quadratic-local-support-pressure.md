# 2027-01-01 — Support des contractions à phase quadratique : compilation locale et pression signée

Statut : preuve mathématique écrite d'un compilateur de support et d'une obstruction conditionnelle à Wang–Wu v1. Tests JS exacts exécutés. Originalité internationale non établie ; aucune nouvelle compilation Lean, aucun nouveau minorant général et aucune séparation P/NP. Note de recherche distincte des preuves certifiées. Prose originale CC BY 4.0, crédit Pascal Montmory ; scripts originaux Apache-2.0. Branche exclusive research/p-vs-np.

## Difficulté unique

La note 2027-01-01-gajesh-active-overlap-residual-cancellation.md paie toutes les branches actives et les résidus. Elle ne couvre pas une branche dont les signes font déjà disparaître une partie du support après sommation interne. La difficulté est d'extraire un réseau linéaire de communication du support RÉELLEMENT non nul d'une contraction signée, sans diffuser les équations de tous ses radicaux à tous les sites, puis de payer la réparation de la cible sans multiplier le coût par le nombre de branches actives. On traite les phases quadratiques binaires, pas les phases arbitraires. La preuve antérieure du 31 décembre (quadratic-phase-normalized-compiler) calcule des sommes de Gauss normalisées ; elle ne fournit pas cette réalisation physique du support.

## 1. Théorème de support local (preuve écrite)

Fixer un graphe physique fini sans boucles (les boucles sont locales), éventuellement avec cycles et arêtes parallèles. A chaque arête e est associé z_e dans F2^b_e, une variable partagée exactement par les deux extrémités. Les arguments externes x_v appartiennent à des espaces binaires distincts. A chaque site v, le facteur vaut

    c_v * 1[A_v(x_v,z_inc)=a_v] * (-1)^q_v(x_v,z_inc),

où c_v est une constante rationnelle, A_v linéaire sur F2 et q_v un polynôme quadratique binaire (termes affines permis). La contraction T(x) est la somme ordinaire sur Z de leur produit, dans Q, jamais dans F2. Une constante nulle ou une contraction identiquement nulle peut être supprimée. Soit S={x:T(x) != 0}. Si S est non vide, il existe une réalisation affine de S sur le MEME graphe, avec au plus 2 b_e bits sur chaque arête, qui a exactement un témoin interne au-dessus de chaque x dans S et aucun ailleurs. Une translation homogénéise les cartes si l'on veut réaliser la direction W=S+S à la place du coset. Le coefficient de T sur S a amplitude constante et son signe est quadratique en coordonnées affines de S.

### 1a. La condition de stationnarité est existentielle et linéaire

Ecrire L pour le système affine global A_x x + A_z z=a et q=sum_v q_v sur X+Z. Le noyau interne K=ker A_z ne dépend pas de x. Toute fibre non vide de L est z0+K. Ecrire Q(k)=q(0,k)+q(0,0) et B(y,y')=q(y+y')+q(y)+q(y')+q(0,0), forme bilinéaire alternée. R={k dans K : B((0,k),(0,k'))=0 pour tout k' dans K}.

Le calcul de Gauss (voir aussi la note du 31 décembre) donne : la somme sur z0+K est non nulle si et seulement si

    Q(r)+B((x,z0),(0,r))=0 pour tout r dans R.            (1)

En effet le signe s'annule par paires si une de ces conditions échoue ; sinon une base du radical et des paires symplectiques de K/R donne, en valeur absolue, 2^(dim K-s), où 2s est le rang de B sur K. Cette amplitude est indépendante de x. Le signe est quadratique sur S : choisir une section affine z0(x) de L sur S, décomposer K en radical et paires (u_i,v_i). Chaque paire donne un facteur 2(-1)^(l_i(x)m_i(x)), avec l_i,m_i affines ; le signe q(x,z0(x)) est lui aussi quadratique. L'ensemble S est affine puisque (1) est affine sur une fibre et invariant sous translation par K.

La restriction Q|R est linéaire car son polaire y est nul. Choisir UNE extension linéaire ell à Z. L'image de K par la carte k -> B((0,k),(0,-)) dans K* est exactement l'annulateur de R (inclusion, puis égalité des dimensions par noyau R). Ainsi (1) est équivalente à

    il existe z : A_x x+A_z z=a,
    B((x,z),(0,k))=ell(k) pour tout k dans K.            (2)

Le choix de z dans (2) peut différer de z0 : on translate par un élément de K pour annuler le résidu sur K. Il serait incorrect d'exiger (2) pour TOUT z de la fibre.

### 1b. Localiser (2) sans diffuser le radical

Noter g_{ve}(x_v,z_inc) le vecteur de b_e coefficients de la forme polaire de q_v par rapport aux variations sur z_e. Il est linéaire dans les arguments locaux. Le vecteur global g(x,z) a sur e la somme des deux g_{ve}. Ecrire ell comme vecteur de coefficients ell_e, réparti arbitrairement en ell_{ve}+ell_{we} sur les deux extrémités. Puisque K=ker A_z,

    g(x,z)+ell appartient à K^perp = im A_z^T

équivaut à (2) lorsque les contraintes originales sont satisfaites. Introduire au site v un multiplicateur local lambda_v (un bit par équation locale). Pour chaque arête e=vw, ajouter un seul paquet partagé u_e de b_e bits. Les cartes imposent, à chaque extrémité,

    u_e = g_{ve}(x_v,z_inc)+ell_{ve}+A_{v,e}^T lambda_v.  (3)

L'égalité des deux paquets u_e équivaut exactement à la composante e de g+ell+A_z^T lambda=0. Les lambda_v sont purement locaux et sont éliminés par projection affine de la carte locale (élimination de Gauss). Le réseau sur (z_e,u_e) est donc affine ; sa projection externe est S exactement. Aucune diffusion de vecteur de dimension dim R ou du nombre total d'équations ; la largeur ajoutée sur e est b_e, même si le nombre de multiplicateurs locaux est supérieur. Les coûts de calcul des cartes, en revanche, ne sont pas bornés par cette seule largeur.

Enfin le noyau de la projection des solutions (x,z,u) vers x est un sous-espace fixe J des coordonnées internes (z,u). Sélectionner dim J coordonnées dont la restriction à J est bijective sur F2^dim J, par pivots. Pinner ces coordonnées à zéro, à un de leurs sites incidents. Chaque fibre non vide est un coset de J et rencontre ce pinning exactement une fois. La réalisation est donc unique. Homogénéiser éventuellement en translatant par une solution complète. Toutes les contraintes sont linéaires/affines locales ; la preuve ne suppose ni ordre causal ni absence de cycles. Pour une phase affine, B=0 ; les contractions non nulles ont déjà le support de leurs contraintes et le doublement est inutile. CQFD.

La préparation est polynomiale en la taille EXPLICITE des matrices et polynômes locaux (éliminations binaires et symplectiques denses). Elle n'est pas affirmée polynomiale en la longueur succincte d'une somme invariante avec un nombre exponentiel de termes ou de sites. Ce résultat n'est pas un minorant par rang statique : il construit les cartes, leur graphe et les paquets physiques.

## 2. Réparer la cible indépendamment du recouvrement actif (preuve écrite)

Pour chaque bloc i du modèle local-type-selector, fixer un arbre local F_i, son indicatrice t_i, espace externe X_i et cible E_i (égalité de toutes les demandes). Considérer une identité ORDINAIRE signée sum_j T_ij = K_i 1_Ei, K_i non nul indépendant des arguments. Diviser les coefficients par K_i ; ci-dessous la cible vaut 1_Ei. Chaque terme a les cartes du §1 et profil b_ij. Après contraction, écrire T_ij=c_ij (-1)^q_ij 1_{S_ij}, S_ij=a_ij+W_ij, avec q_ij quadratique sur le coset. L'amplitude |c_ij| inclut les tailles des fibres et les scalaires des cartes ; elle n'est PAS nécessairement <=1.

Poser pour chaque terme mu_ij=E_{x uniforme sur E_i} T_ij(x). Ne retenir pour la distribution de réparation que J_i={j:mu_ij!=0}. L'identité implique sum_j mu_ij=1. Définir

    w_i = sum_{j dans J_i} |mu_ij| >=1,
    p_ij = |mu_ij|/w_i,
    A_i = sum_{j dans J_i} |c_ij| 2^((dim W_ij-dim E_i)/2),
    Delta_i = log2(A_i/w_i).

A_i est la somme des amplitudes euclidiennes normalisées par la norme de la cible, limitée aux termes de corrélation non nulle. Ce n'est pas le nombre de termes et on ne minimise pas sur des décompositions non localisées. w_i mesure les contributions absolues à la moyenne sur E_i, même lorsque celles-ci se compensent. Le rapport est invariant sous multiplication simultanée de la cible et de tous les termes par un scalaire non nul.

Pour j dans J_i, poser I=W_ij intersect E_i, r=dim W_ij-dim I, tau=dim E_i-dim I. Soit 2s le rang polaire de q_ij sur I ; il est pair. Par le calcul de Gauss sur S_ij intersect E_i,

    |mu_ij|=|c_ij| 2^(-tau-s).
    A_i/w_i = sum_j p_ij 2^((r+tau)/2+s).               (4)

Donc Delta_i>=0 et, par concavité du logarithme,

    sum_j p_ij (r+tau+2s) <= 2 Delta_i.                 (5)

L'identité (4) et l'inégalité (5) utilisent la normalisation euclidienne, et non une hypothèse de petites amplitudes. L'oscillation quadratique ne peut pas faire disparaître son prix en remplaçant seulement le support. Les termes dont la corrélation est nulle peuvent être utiles à l'identité originale ; leur suppression n'est PAS revendiquée comme une identité, seulement comme un choix de réparateurs.

Chaque j dans J_i peut maintenant être réparé SEUL en un réseau linéaire homogène exact de E_i, sur le même support physique. Par §1 sa direction W_ij a une réalisation de profil <=2b_ij. Vérifier r formes de X_i, nulles sur E_i et dont le noyau commun dans W_ij est I, par agrégation de leurs parités locales sur l'arbre F_i. Choisir E_i=I direct sum V avec dim V=tau ; diffuser les tau bits du complément sur F_i, et faire lire aux cartes l'argument diminué de sa composante V. Les r vérifications s'appliquent à l'argument corrigé. Chaque point de E_i possède un témoin unique, aucun hors cible. Profil

    c_ij <= 2 b_ij + (r+tau)t_i.                       (6)

La note affine-anchor-repair permet également de remplacer le coût d'arbre par des chemins de syndromes appropriés ; (6) suffit ici. La construction ne demande pas que plusieurs branches soient simultanément actives au-dessus d'un même point.

Pour le budget entropique antérieur B=sup_{p_i} ||sum_i(sum_j p_ij b_ij+H(p_i)t_i)||_2, et R_Delta=||sum_i Delta_i t_i||_2, (5)-(6) donnent un profil moyen coordonnée par coordonnée

    c_bar <= 2 sum_i sum_j p_ij b_ij + 2 sum_i Delta_i t_i,
    ||c_bar||_2 <= 2B+2R_Delta.                        (7)

Aucune multiplicité active M ni nombre de supports résiduels L ne figure dans (7). Pour des coefficients rationnels, les mu et p sont rationnels. Prendre un nombre n de copies indépendantes des demandes, multiple des dénominateurs de tous les p_ij. Pour chaque bloc prendre exactement n p_ij copies du réseau réparé de j, sans sélecteur. Toutes réalisent la MÊME cible, donc leur concaténation est un réseau linéaire unique pour les n copies, de profil n c_bar. Les blocs sur des arêtes communes ont des labels indépendants concaténés ; les arguments externes de demande restent distincts. Pour les p réels on peut arrondir les nombres de copies et ajouter un coût constant par instance fixée, mais seuls les rationnels sont requis. Le choix de n peut être énorme : on utilise une borne amortie de communication, pas un algorithme polynomial de découverte du certificat.

Deux variantes utiles : si les phases sont affines, le premier facteur 2 de (6)-(7) devient 1. Pour des indicatrices avec caractères affines, les masses brutes primal P=sum |c| et dual Q=sum |c|2^(dim W-dim E) (sur J_i) bornent A<=sqrt(P Q) par Cauchy. Ceci correspond à la transformation de Walsh normalisée par |E|, pour laquelle 1_E devient 1_{E^perp}, et échange r et tau. Ni la masse primale seule ni la masse duale seule n'est suffisante (voir §4). Il ne faut pas appliquer ce transformé sur F2, où les signes se confondent.

## 3. Application conditionnelle à de Bruijn : une obstruction sans hypothèse sur M et L

Conserver D=q^m=2^(m^3), q=2^(m^2), largeur a0 entière positive par arc de de Bruijn, graphe physique de degré <=d constant. Supposer une réalisation signée des demandes dans le modèle des §§1-2, avec B=O(a0 q sqrt(D)). Par (7), le réseau homogène n fois répété a coût total <= 2 n sqrt(dD/2)(B+R_Delta). A chaque étape du chemin de m décalages de de Bruijn, un arc donné est emprunté par D/q paires ordonnées. Prendre mD/q copies indépendantes de ce réseau, recoller les paquets localement, et obtenir une réalisation linéaire exacte toutes paires de largeur n a0. Les égalités locales se prolongent à la clôture algébrique de F2, car la projection linéaire commute avec l'extension du corps. Compléter le degré par des boucles d'attente de coût nul.

Wang–Wu v1, théorème 2.1, annonce un coût de communication toutes paires >= c D² n a0 sqrt(log D)/log(2d), pour les systèmes locaux homogènes, même cycliques et non causaux. L'énoncé et l'équivalence avec les capacités matricielles (2.1) ont été revus visuellement pp.7-8 ; la preuve de la section 3 reste non intégralement auditée. Diviser par mD/q, puis par n sqrt(D) :

    B + R_Delta >= c'_d a0 q sqrt(D m).                (8)

Si B=O(a0 q sqrt(D)), nécessairement

    ||sum_i Delta_i t_i||_2 = Omega_d(a0 q sqrt(D m)).  (9)

En particulier, une famille de décompositions signées à phases quadratiques de budget B recherché et de pression R_Delta=O(B) est écartée, sans borne préalable sur le recouvrement actif ou les résidus affines. C'est une obstruction CONDITIONNELLE, pas une preuve de Wang–Wu. Elle ne couvre pas les sommes arbitraires sur F2 de geometry.md. Elle s'appliquerait à un relèvement signé de ces sommes s'il préservait le budget et utilisait les cartes du §1. Elle n'exclut ni les fortes pressions signées, ni les cartes non quadratiques, ni des topologies qui changent par branche hors du graphe physique fixé.

Conjecture de travail (version signée du verrou de de Bruijn) : construire, pour ces paramètres et un degré physique absolu, des identités ordinaires exactes avec B<=C a0 q sqrt(D), cartes explicites locales et normalisation entière/dyadique compatible avec les budgets de conversion. Les cartes quadratiques ne sont pas exclues, mais (9) leur impose une forte pression, même après normalisation euclidienne et prise en compte des annulations sur la cible. Aucune construction de ce type n'est proposée comme acquise ; (9) est une condition nécessaire, non suffisante. On ne déduit pas la restauration de Gajesh d'une identité rationnelle sans prouver un relèvement ou une réduction exacte de la normalisation en caractéristique deux.

## 4. Tentatives non équivalentes, contre-exemples et lien avec Claude

A. Ignorer les signes et garder simplement la projection des équations locales est faux. Une arête z d'un bit, un facteur (-1)^(xz) et un autre facteur constant : sum_z (-1)^(xz)=2 1[x=0], alors que la projection naïve accepte tous les x. Le système (3) récupère exactement x=0. Exiger seulement le polaire est également faux : q=z donne une contraction nulle, bien que le polaire soit nul ; ell|R=Q|R est essentiel. Ces deux cas sont testés.

B. Les deux masses de la variante Walsh sont nécessaires. Pour E={0} dans F2^n, l'identité 1_E=1_X-sum_{j=1..n}1[x_1=...=x_{j-1}=0,x_j=1] a une seule branche de corrélation non nulle, c=1 et r=n,tau=0. Sa masse primale vaut 1 sur J, sa masse duale 2^n. Delta=n/2, (5) est exacte. Réciproquement, la partition de E=X en ses 2^n singletons a masse duale 1, masse primale 2^n, tau=n,r=0, Delta=n/2 ; (5) est exacte. Ces exemples interdisent de contrôler la réparation avec un seul côté de la normalisation, même sans chevauchement sur la cible.

C. La réduction modulo 2 et son inverse ne préservent pas le modèle. Dans F2^3, les trois supports S_j={x:x_j=0} vérifient XOR_j 1_Sj=1_{x_1+x_2+x_3=0}. Aucun choix de trois coefficients rationnels ne réalise cette même identité ordinaire : les points 011,101,110 imposent tous les coefficients à 1, mais 000 donne 3 au lieu de 1. Test exact des huit points. Le résultat ne saurait donc être présenté comme un minorant pour toutes les branches affines de Gajesh.

D. Le croisement un bit de Claude (crossing.tex, équation one-bit) se compose de deux supports affines à caractères : iota=1[a=a']1[b=b'], et -alpha=-(a-b')(a'-b). Pour E={a=b,a'=b'}, chaque terme de corrélation non nulle a r=tau=1, s=0, amplitude 1. w=1, A=2, Delta=1 : (5) est exacte. Sur le produit indépendant de N copies, le rapport A/w est multiplicatif, Delta=N ; le coût normalisé ne diminue pas automatiquement par répétition. Les tests exécutent les 16+256+4096 entrées des produits de 1,2,3 copies. La version épaisse de saving.tex utilise des tables entières arbitraires, des coefficients pouvant atteindre 2^(512(N+1)^2) et le facteur 2^N ; elle n'est pas une décomposition quadratique locale démontrée de faible pression. Les deux dispositions de fusion de sites ne sont pas un graphe physique fixe au sens de §1 sans compilation supplémentaire. Ne pas appliquer (8) directement à son lemme.

E. Frontière de l'extension : une phase cubique q(x,y,z)=xyz donne sum_z (-1)^q=2 1[xy=0], support de trois points non affine dans F2^2 ; aucune projection de contraintes affines, quelle que soit sa largeur, ne le réalise. Une extension AND z=xy peut s'écrire 1[z=xy]=(1+(-1)^(z+xy))/2, donc des phases quadratiques locales suffisent après expansion, mais M extensions donnent potentiellement 2^M branches, avec des amplitudes de contraction et des normalisations différentes. Les garder dans une seule phase avec sélecteurs introduit des termes cubiques. Le compilateur ne prouve ni budget de l'expansion, ni identité polynomiale formelle IPS C(x,0)=0, C(x,F)=1, ni simulation d'EF à extensions arbitraires. Le verrou IPS/EF reste intact.

## 5. Tests réellement exécutés et reproductibilité

Deux scripts JavaScript (calculs entiers exacts, BigInt dans Z[sqrt(2)] pour tester (5) sans flottants ; les dimensions sont des logarithmes de cardinalités puissances de deux) ont été exécutés dans l'interpréteur JS. Aucun échec d'assertion. Les instances générées déterministement ne sont pas nécessairement distinctes. Ni la preuve de Wang–Wu, ni le compilateur asymptotique de Gajesh, ni Lean ne sont exécutés.

- tests/signed_affine_pressure_test.js, commit 94df99cfd9bb40de0f4338e6a2b5a55b0d5774a7, blob c26d8050633437e7b40c39c1d582729ec25e69fc : 3452 valeurs du transformé de Walsh, 17738 contrôles de corrélation (primale et duale), 861 réparations distinctes et 15740 sorties, 756 identités et 756 vérifications exactes de Jensen, 1200 contractions locales de caractères affines et 16768 sorties après pinning, 4368 entrées des produits de croisement, 12 exemples sharp, 8 points du contre-exemple de relèvement. Exhaustivité des espaces de dimension ambiante <=3 pour les contrôles de Walsh/corrélation et des réparations E,W ; autres identités générées.
- tests/quadratic_local_support_test.js, commit 673a3a782248b6d821af22ad4251ce0531279d6d, blob 139fed343a8db64e1ea820eb13096c9a57315c8d : 1502 réseaux (dont 750 cycliques et les deux contre-exemples), 1008 contractions non nulles et 494 nulles, 499 supports strictement réduits par rapport à la projection naïve, 148340 essais de paquets/multiplicateurs locaux, 12008 contrôles de support externe, 8060 sorties de pinning, 3690 amplitudes et signes quadratiques vérifiés, 16117 corrélations de Gauss sur toutes les cibles linéaires des espaces externes miniatures. Le test compare directement la sommation signée et les contraintes locales (3), puis la condition stationnaire globale, et non deux implémentations du seul calcul de rang.

Les deux sources publiées ont été relues sur la branche et comparées à la chaîne exacte du programme exécuté. Exécution reproductible : node research/p-vs-np/tests/signed_affine_pressure_test.js puis node research/p-vs-np/tests/quadratic_local_support_test.js.

## 6. Sources, versions et limites de l'audit

Mission utilisateur reprise. README.md et docs/complexity.md de research/p-vs-np récupérés ; comparaison avec cee50932184204f31f5347b1e4234f3611c56a98 et liste du journal cumulatif consultées (289 commits d'avance au moment de la comparaison, relecture intégrale non réalisée). Notes ciblées : 2027-01-01-gajesh-active-overlap-residual-cancellation.md (commit d043951d2d68b60f9ee0abcd03e7bed67da35c4b), affine-anchor-repair, local-type-selector, 2026-12-31-affine-book-normalized-dual et quadratic-phase-normalized-compiler. Les quatre sources Lean de mission relues : DirectionObstruction cd142f560d90b36500a2729513aeccdc863dcef1 (témoin cubique), AdaptiveBranchCounterexample 581edc2793977fddac45297f441c8e1f24930e99 (accord hors branche insuffisant), TransferEncodingObstructions 187268314042a664080c447f4dc2a140f13afde6 (étiquetage peut détruire une annulation), SparseZeroCutoff c5e8b46b2417942218a5327c97db716f0b132544 (identités de projection, pas de borne générale). Commit historique retrouvé : arbre de branchement parité et Nullstellensatz restreint. Aucun emprunt de résultat certifié hors de son domaine.

Claude : https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits ; licence MIT (Anthropic PBC 2026) ou CC0-1.0, README et les deux licences récupérés. Les sept fichiers TeX récupérés et examinés de manière ciblée, blobs : diagonal fe58bacea7d610b36c2717eeeaedc864ff636745 ; crossing c5ffc7df780c2f424207183c8bc5c569fd30a3c7 ; saving bc297a6f7408439b61a6318b90ee5e6b71c3c149 ; invariant 2cbc186cd6dad95a74692782b93436ea294cfcd1 ; halving 41ea3683479d840f6d52de5ef8d165841d006a5b ; conversion 89bd6ff5b882c7079ed35564f19dd0308d0e32d9 ; context 72df9d0602eeb72371a07f65afc913d5e46955af. PDF p-needs-superlinear-circuits.pdf récupéré en base64 via GitHub (blob c9a23a3045a8b77f737150d491e11475c74202ab, en-tête PDF), les deux accès web et l'accès réseau du conteneur ont échoué, pas de rendu ni d'inspection PDF. Les quatre modules Lean récupérés : Main 27beba2cb492c7ade3aecbf3b598063ac65009b5, DataMovement 77648d81edb1bdabe6f4c1bf9123960d0dddffc2, Predictors b3baa77183f7866417de4e35420002ae51f16b71, Language d11ad80cc80abcf0b684f9e1ded4d5f83c77082b. Aucun axiome/sorry/admit en tête de ligne repéré dans les fichiers ciblés (contrôle lexical, non transitif). README Lean annonce propext, Classical.choice, Quot.sound seulement ; toolchain v4.34.1. Lean, Lake, Elan absents du PATH : aucun lancement de Lean, ni vérification indépendante des axiomes. Chaîne no_cheap_data_movement, signed_predictor_bound, quantum_predictor_bound, guessing_is_hard, lookupParity_is_hard, superlinear_bound. Stage suppose v >= (d0*kappa*ceil(log v))^c5 ; Conversion paie les consultations approximatives et exactes résiduelles. Borne annoncée n(log n)^c pour un c>0 non explicité sur un langage P et circuits B2 non uniformes, toutes grandes longueurs ; versions quantiques et prédiction annoncées. Ce n'est pas un résultat P != NP.

Gajesh2007 : PR https://github.com/Layr-Labs/circuitbreaker-llm-verifier/pull/1152 créée le 15 décembre 2026 à 20:04:21Z, confirme explicitement que db91ec1c-6ea5-4798-bae0-24a49353c4b0 rejoue 71949bec-ddc8-4933-96ca-42263a7ed15f. Commit 6cec711c03c2c0ed2acd857c193e5049b9487b74, huit fichiers récupérés et examinés de manière ciblée : bound.json 75232945858c65531da6f4660e181c23b19df088, geometry.md 2a901929ab277f0edad4be5fc9e8e76bbc9b6d99, compression.md 5f2b679a2ccaa9813bd4fa5f6660b50dce6f37a4, walks.md a044dcbf0336d9142b82dcb3c96c34790b4cad65, diagonal.md b2e1a5cc4163215168b1de3cfcc795a850ed6b9b, transfer.md 0988fc48f1e42508fcb9bb4735dc8ebc8c10a258, proof.md e021c6147735330f1974d8b9979746878b805aff, submission.json dd0917118f08df4658d766d3dabb7c12d8ac7d56. Modèle exact B2 une sortie, langue NP uniforme totale, en-tête floor(sqrt N), témoins (N+2)^500, horloge (N+2)^10000. Déclaration N sqrt(log2 N)/5 à toutes grandes longueurs réelles, reste vide (zéro) et lane_endpoint p=1 ; ce dernier est un score, pas un résultat P != NP. Aucun Lean dans les huit fichiers, aucune compilation. Licence spécifique non identifiée ; aucune reproduction de texte de preuve. Le statut Valid et les affirmations de la PR ne valident pas mathématiquement les lemmes. La comparaison de walks concerne les métriques admissibles de geometry.md et leurs réalisations, pas automatiquement toutes les métriques CAT(0). Le résultat de Wang–Wu n'est pas une réfutation automatique de walks. Les coûts de (16)-(19) incluent des tables finies non uniformément découvertes et des sélecteurs ; aucune équivalence avec le modèle signé rationnel de cette note n'est établie.

Wang–Wu : https://hexagonmath.org/2612.02768v1, version 1 du 16 décembre 2026, licence HEX 1.0, prépublication avec usage d'IA déclaré et compréhension humaine partielle. PDF https://hexagonmath.org/pdf/2612.02768v1, pages imprimées 7-8 inspectées visuellement ; théorème 2.1 et modèle vérifiés au niveau de l'énoncé, preuve entière non auditée.

Antériorités : Dehaene–De Moor, arXiv:quant-ph/0304125 (formes quadratiques et stabilisateurs) ; Forney, Codes on Graphs: Duality and MacWilliams Identities, DOI 10.1109/TIT.2010.2094994 ; Al-Bashabsheh–Mao, arXiv:1004.3833 (dualité et transformations holographiques locales) ; Bravyi et al., arXiv:1808.00128, Quantum 3:181 (2019), norme l1 des coefficients normalisés dans les décompositions de stabilisateurs ; CCC 2026, Probabilistically Checking Quantum Proofs, DOI 10.4230/LIPIcs.CCC.2026.4 ; ECCC 2026/371 §2.1.1 (forme affine-quadratique des stabilisateurs) ; Grochow–Pitassi FOCS 2014, ECCC TR14-052, arXiv:1404.3820 (IPS). Recherches ciblées ECCC/arXiv/STOC/FOCS/CCC ; les sommes de Gauss, la dualité des codes et la norme l1 normalisée ne sont pas revendiquées comme nouvelles. L'originalité candidate est la compilation locale de la stationnarité par un seul paquet dual par arête et sa combinaison avec la réparation pondérée amortie et (8). Ni priorité mondiale, ni absence d'une construction équivalente ne sont établies.

Barrières : Baker–Gill–Solovay (1975, DOI 10.1137/0204037), Razborov–Rudich (STOC 1994, ECCC TR94-010), Aaronson–Wigderson (STOC 2008, ECCC TR08-005). Le compilateur utilise les équations explicites et la bilinéarité locale du polaire, sans boîte noire d'oracle. Il ne donne pas une propriété large et constructive séparant les fonctions aléatoires des circuits généraux ; aucune preuve de résistance à l'algébrisation. Aucun franchissement de barrière, aucun certificat IPS/EF avec extensions arbitraires, aucun minorant général inconditionnel super-quasi-linéaire.

## Conclusion

Le support réellement non nul d'une branche quadratique signée peut être compilé en réseau affine au prix maximal d'un doublement de chaque arête. Même un très fort recouvrement entre branches ne suffit donc pas à sauver une réalisation de faible pression normalisée : sous Wang–Wu, elle doit payer (9). La prochaine tentative doit construire une économie de communication qui subsiste malgré ce compilateur, soit avec une forte pression réellement exploitable et une normalisation exacte bon marché, soit avec des cartes non quadratiques. Aucune de ces constructions n'est acquise.
