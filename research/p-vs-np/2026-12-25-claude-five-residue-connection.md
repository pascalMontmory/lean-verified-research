# 25 décembre 2026 — Connexion à cinq résidus, deux multiplicités dyadiques libres

Statut : preuve mathématique écrite, non vérifiée par Lean, originalité scientifique non établie. Prose originale CC BY 4.0, script original Apache-2.0 suivant LICENSING.md. Suite de 9f9279df032f8480cac73737b07d8c663d9f4aba. Aucun nouveau minorant de circuits décisionnels.

## Théorème

Pour six paramètres indépendants 0 <= m,n,u,v,h,k <= L et epsilon = +/-1, calculer exactement

    C = [z^h w^k] (1+epsilon z w)^m (z+w)^n /
                         ((1-z)(1-2z)^u (1-w)(1-2w)^v).

Il existe des circuits booléens déterministes de fan-in borné, uniformément constructibles en temps polynomial en L+2, de taille soft-O(L+1). Les deux ordres des pôles dyadiques sont désormais libres, y compris au centre. La sortie entière signée a O(L+1) bits. Aucune hypothèse de positivité, de marge dyadique ou de rayon affine fixe, aucun nouveau témoin de comptage. Le résultat ne suppose pas l'atteignabilité de cette famille dans saving. Il résout le verrou local explicite de la note moving-boundary-contiguity, pas le catalogue général ni les stages successifs.

## Preuve écrite

### A. Résidus formels et fermeture de dimension cinq

Poser K=k-n, m'=m+x, v'=v+x (x indéterminée auxiliaire) et

    H(z,w) = w^(-K) (1+epsilon z w)^m' (1+z/w)^n
                    / ((1-z)(1-2z)^u (1-w)(1-2w)^v').

Travailler dans Q[x]((w))[[z]], puissances généralisées des facteurs de terme constant 1 par les séries binomiales. Aucun besoin de prendre une puissance fractionnaire de w ou z. Res_w désigne le coefficient de w^(-1), et commute avec d/dz ; Res_w(d/dw G)=0. L'élément w^(-K) est une puissance entière. Le coefficient [z^h] Res_w(H/w), à x=0, est C. Pour les cinq positions

    a=(0,-z,-epsilon/z,1,1/2),
    alpha=(-K-n,n,m',-1,-v'),

définir I_i=Res_w(H/(w-a_i)), en développant d'abord en z puis en w. Par exemple 1/(w+z)=w^(-1) sum_{r>=0}(-z/w)^r et 1/(w+epsilon/z)=epsilon z/(1+epsilon zw). Tous I_i sont des séries en z à coefficients polynomiaux en x. Pour chaque z-coefficient, seule une quantité finie de termes en w contribue. Les dérivées logarithmiques sont

    H_w/H = sum_j alpha_j/(w-a_j),
    H_z/H = m'/z + 1/(1-z)+2u/(1-2z) - sum_j alpha_j a'_j/(w-a_j).

Les quotients de H se comprennent aussi comme identités de dérivation formelle. L'intégration par parties formelle appliquée à H/(w-a_i) donne
    (alpha_i-1) Res H/(w-a_i)^2 =
       -sum_{j!=i} alpha_j Res H/((w-a_i)(w-a_j)).
La dérivée de I_i, combinée à cette relation et à la décomposition en fractions simples, donne sans division par un exposant :

    I'_i = (m'/z+1/(1-z)+2u/(1-2z)) I_i
          + sum_{j!=i} alpha_j (a'_i-a'_j)/(a_i-a_j) (I_i-I_j).

C'est une connexion logarithmique explicite de type Gauss-Manin. Pas de calcul générique de télescope ni de dimension cohomologique supposée. Les coefficients z(a'_i-a'_j)/(a_i-a_j) sont des fonctions rationnelles régulières en z=0 : pour les paires 01,02,12,13,14,23,24 elles valent respectivement 1, -1, (-1-epsilon z^2)/(1-epsilon z^2), z/(1+z), 2z/(1+2z), -1/(1+epsilon z), -1/(1+epsilon z/2). Les autres sont nulles. En prenant Q(z)=(1-epsilon z^2)(1+z)(1+2z)(1+epsilon z)(1+epsilon z/2)(1-z)(1-2z), Q(0)=1, on obtient Q z I'=M(z) I, avec matrice polynomiale 5x5 de degré absolu borné et coefficients affines en x,m,n,u,v,K (dénominateurs constants).

### B. Récurrence des coefficients et spectre au seul bord critique

Écrire Q=sum Q_j z^j, M=sum M_j z^j, V_t=[z^t]I. Alors

    (t Id-M_0) V_t = sum_{j>=1} (M_j-(t-j)Q_j Id) V_{t-j}.

Le résidu M_0 se décrit sans aucun calcul symbolique lourd :
    (M_0 y)_0 = m' y_2 + n(y_0-y_1),
    (M_0 y)_1 = m' y_2 + (-K-n)(y_1-y_0),
    (M_0 y)_3 = (M_0 y)_4 = m' y_2,
    (M_0 y)_2 = m' y_2 - sum_{j!=2} alpha_j(y_2-y_j).
Le spectre, avec multiplicité, est {0,0,-K,m',K+1+v'}. Une vérification constructive : pour résoudre (t Id-M_0)y=r, soustraire les lignes 0 et 1, d'où Delta=(r_0-r_1)/(t+K). Poser b_0=r_0+n Delta, b_1=r_1-alpha_0 Delta, b_3=r_3,b_4=r_4. Alors y_i=(b_i+m'y_2)/t pour i!=2 et

    y_2 = (t r_2 + sum_{i!=2} alpha_i b_i) /
                      ((t-m')(t-K-1-v')).

Cela vérifie aussi le déterminant t^2(t+K)(t-m')(t-K-1-v') (ou calcul par élimination). Ces formules sont dans Q(x), et ne sont appliquées que pour t>t0=max(0,-K).

### C. Graine au début exact du support

Tous V_t=0 pour t<t0. En effet, si K<0, seul le développement (1+z/w)^n, éventuellement multiplié par le développement de 1/(w+z), apporte une puissance négative de w, et son ordre en z est au moins l'opposé de cette puissance. Les autres facteurs ont des puissances non négatives de w. Pour I_2, I_3, I_4 il faut en outre une puissance w^(-1) dans le produit sans la division par w, donc ils ne contribuent pas à t0=-K>0. Pour I_0,I_1, seuls les termes sans z/w d'autres facteurs et avec a=0, b=-K peuvent atteindre ce bord. Ainsi, si K<0 :

    V_t0 = (binom(n,t0), binom(n-1,t0),0,0,0).

Les binômes sont définis par le développement binomial. Ici n>=1 et t0<=n car k>=0. Si K>=0, poser D(q;s,v')=[w^q](1-w)^(-s)(1-2w)^(-v'), nul pour q<0. Alors

    V_0=(D(K;1,v'),D(K;1,v'),0,-D(K-1;2,v'),-2D(K-1;1,v'+1)).

C'est le développement constant en z des cinq fractions, y compris l'annulation de 1/(w+epsilon/z) à z=0. Le dénominateur en z vaut 1 au bord. Calculer D à précision x^3 par la récurrence avant

    (q+1) D_{q+1}=(3q+s+2v')D_q-2(q+s+v'-1)D_{q-1},

avec D_0=1, D_-1=0. Elle est régulière pour q>=0. Les binômes entiers sont calculables via produits équilibrés et division exacte. Si h<t0, retourner zéro.

### D. Deux pertes de précision au maximum

Pour t>t0, t et t+K sont non nuls. Les seuls dénominateurs qui peuvent s'annuler à x=0 sont t-m-x et t-K-1-v-x. Chaque facteur ne s'annule à x=0 que pour au plus un t entier le long du parcours. Ils peuvent coïncider : perte de deux ordres au même pas. La perte totale sur l'historique est donc au plus deux, indépendamment de L. Il suffit de conserver les coefficients 1,x,x^2. Pour une démonstration de coût sans division séquentielle de grands entiers, employer l'adjugée de t Id-M_0 et le déterminant ; former une matrice compagnon rationnelle de dimension fixe sur les dernières V_t. Chaque transition a un dénominateur polynomial scalaire d_t de degré borné, obtenu du déterminant et de constantes, et une matrice numérateur de degré borné en x. Toutes leurs valeurs/coefficient ont O(log(L+2)) bits.

Multiplier les numérateurs matriciels et les dénominateurs scalaires séparément, dans Q[x]/(x^3), par arbres équilibrés (dénominateurs constants des coefficients éliminés une fois par pas). Incorporer la graine en jet rationnel à dénominateur entier non nul. Si e est la valuation en x du produit des d_t, 0<=e<=2, le résultat final est le coefficient de x^e du numérateur divisé par celui de x^e du dénominateur, sans approximation. Les coefficients de degré inférieur du numérateur sont nuls car la solution recherchée est une série régulière en x ; ceci découle de sa définition en résidus formels, pas d'une hypothèse numérique. Le dénominateur tronqué permet de déterminer e exactement. Le résultat est entier à x=0, donc division entière exacte. Si h=t0, aucun produit n'est requis.

### E. Taille booléenne

Il y a O(L) matrices de dimension fixe, avec trois coefficients en x par entrée. Après multiplication équilibrée, à chaque niveau la longueur cumulée des entiers est O(L log(L+2)), puisque chaque multiplication et addition de dimension fixe n'augmente que d'une quantité additive les tailles maximales des facteurs. Les produits tronqués en x utilisent un nombre constant de multiplications entières par entrée. Les circuits de multiplication et division quasi linéaires (Reif–Tate, STOC 1989, SIAM J Comput 1990, DOI 10.1137/0219064) donnent taille soft-O(L+1), y compris graines, calcul des paramètres et division finale. Les bornes variables des boucles se câblent par O(L) positions préallouées, transitions inactives identités et dénominateurs inactifs 1 ; aucun choix non uniforme de chemins ou de récurrences. Les coefficients de la graine ont des tailles soft-O(L) bits après les produits avant, également à précision x^3. Le résultat entier a O(L+1) bits : expansion du double binôme et des deux séries géométriques répétées, O(L^2) termes à facteurs de taille exp(O(L)). Le calcul par produit équilibré est une preuve de taille, pas une synthèse exécutée.

## Deux tentatives non équivalentes réfutées

1. Substituer x=0 avant de résoudre le système. m=2,n=u=v=0,h=2,k=1,epsilon=-1 donne K=1. Les deux valeurs propres m et K+1+v coïncident à t=2. Le coefficient recherché est -1 et (V_2)_2=-1, alors que le dénominateur de y_2 est x^2. Une seule correction infinitésimale (mod x^2) ne conserve pas le terme d'ordre 2 nécessaire ; fixer le coefficient libre y_2 à zéro change aussi le résultat. Ce n'est pas une perte de précision binaire ni un obstacle de rang statique.
2. Partir systématiquement du jet initial t=0 nul en présence d'un bord négatif. m=u=v=0,n=3,k=1,h=2 donne K=-2, t0=2, C=3. La singularité t=-K ne dépend pas des deux exposants perturbés. Il faut calculer la vraie graine au bord du support. Ce remède est distinct de la perturbation des ordres de pôles.

## Tests exacts réellement exécutés

python -W error claude_residue_connection_test.py : 836 cas (576 exhaustifs de petite taille, 250 pseudo-aléatoires, 8 collisions forcées et 2 régressions explicites), 2167 pas de propagation, 524 pas singuliers, dont 58 doubles ; 582 ordres de précision consommés au total. Comparaison exacte à une expansion double indépendante, sans erreurs. Le test vérifie explicitement (V_2)_2=-1 et le coefficient cible -1 dans la régression double. SHA-256 du script exécuté : 1d54943adda1dea2a0cb4e91285f1a4c5cdd9916abc501cc87ab732c2db26fd4. Les compteurs recouvrent des cas, le test séquentiel emploie des rationnels exacts et ne synthétise pas l'arbre de circuits. Script joint au rapport, non inclus dans ce commit.

## Conjecture non validée, nouvelle difficulté

Pour le catalogue général des composantes privées de la première étape saving, traiter les facteurs non linéaires en w (et plus de deux variables) par une connexion de dimension contrôlée et une perturbation d'ordre total polylogarithmique, avec graines à coût cumulé soft-O(l). Il faut prouver des bornes sur les singularités structurelles, pas seulement l'existence d'un système holonome. Dans le théorème ci-dessus les cinq positions de pôles sont rationnelles et le spectre au bord explicite ; on ne sait pas préserver cette propriété sous les contractions successives. Même une normalisation complète du premier stage ne donne pas un minorant n^(1+epsilon) : la tâche actuelle de Claude est bornée supérieurement par un circuit de tri O(n log n), cf. context.tex, et la preuve originale compte des sommes signées sans les évaluer. Budget O(n_J l_J 2^o(J)), nouvelle tâche décisionnelle et transfert vers IPS/EF général non établis.

## Audit, provenance et antériorités

Branche personnelle exclusivement research/p-vs-np ; tête initiale confirmée 9f9279df032f8480cac73737b07d8c663d9f4aba. Mission de la demande, lean/Complexity/README.md, docs/complexity.md, LICENSING.md, quatre modules nommés récupérés ; lecture ciblée de leurs déclarations. DirectionObstruction cd142f560d90b36500a2729513aeccdc863dcef1 ; AdaptiveBranchCounterexample 581edc2793977fddac45297f441c8e1f24930e99 ; TransferEncodingObstructions 187268314042a664080c447f4dc2a140f13afde6 ; SparseZeroCutoff c5e8b46b2417942218a5327c97db716f0b132544. Les lemmes sont des obstructions algébriques restreintes, non des minorants généraux. Commit cee50932184204f31f5347b1e4234f3611c56a98 et journal moving-boundary-contiguity récupérés et relus ; pas de relecture exhaustive du journal historique.

Claude, https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits ; README racine confirme MIT ou CC0 1.0, exceptions de tiers. Les sept fichiers TeX et Main/DataMovement/Predictors/Language/Statements Lean récupérés et lecture ciblée. Le PDF blob c9a23a3045a8b77f737150d491e11475c74202ab localisé ; ouverture raw et GitHub via web échouée. README Lean et lean-toolchain déclarent Lean 4.34.1, Mathlib, trois axiomes propext, Classical.choice, Quot.sound. Aucun audit transitif ni compilation indépendante : lean/lake/elan absents. Chaîne Main : no_cheap_data_movement, signed_predictor_bound, quantum_predictor_bound, guessing_is_hard, lookupParity_is_hard, superlinear_bound. Énoncé formel : existence L dans P et c>0, tous n assez grands, plus de n(log2 n)^c portes binaires. DataMovement traite le coût conjoint des translations et consultations ; conversion emploie des tables arbitraires câblées, pas des évaluateurs individuels uniformes. Diagonal compte la taille du circuit signé, pas la somme elle-même. Notre calcul ne remplace ni ces hypothèses ni le routage, ne réfute pas la note.

Gajesh Naik, manuscrit distinct du 15 décembre 2026, https://github.com/Gajesh2007/superlinear-circuit-bounds/tree/3380d1789ba4c56e32ae504e7971a57f5ae09e7e, MIT, LICENSE et README récupérés ; TeX paper2 blob 8cd70856eaa3c862761f09e7e311d5947043501d, macro PP = P, théorème annoncé c>0 existentiel, B2 fan-in 2, profondeur libre. Le README mentionne zéro reste soustractif pour les puissances de log log n, pas preuve de n sqrt(log2 n)/5. Arborescence sans Lean. Commit exact 6cec711c03c2c0ed2acd857c193e5049b9487b74 retourne HTTP 422 dans ce dépôt. Recherche web de l'identifiant 71949bec-ddc8-4933-96ca-42263a7ed15f et lane projection sans retrouver la source primaire exacte. Ne pas considérer capture Valid ni tests comme preuve. Calcul parité F2 local après fixation des labels ne remplace pas notre calcul entier signé. La note Williams du 13 décembre 2026 concerne SPACE(O(n)) et ATIME(O(n)), non équivalents à P ou NP.

Antériorités : Aomoto, Configurations and Invariant Gauss-Manin Connections of Integrals I (Tokyo J Math 1982, DOI 10.3836/tjm/1270214894) ; connexions logarithmiques classiques, méthode non revendiquée comme nouvelle. Hibi–Nishiyama–Takayama arXiv:1212.6103 ; Mano–Takayama arXiv:2110.14992 ; Bostan et al. arXiv:1301.5038 ; Wilf–Zeilberger Invent Math 108 (1992) ; Reif–Tate op. cit. La spécialisation explicite à cinq résidus, spectre et deux ordres de perturbation pour cette somme n'a pas été identifiée dans cette recherche limitée ; nouveauté non établie. ECCC TR21-138 / STOC 2021 Santhanam–Tzameret ; Grochow–Pitassi FOCS 2014 arXiv:1404.3820 ; Forbes–Shpilka–Tzameret–Wigderson CCC 2016, DOI 10.4230/LIPIcs.CCC.2016.32. Aucun transfert vers IPS/Extended Frege avec extensions arbitraires. Relativisation Baker–Gill–Solovay 1975 ; preuves naturelles Razborov–Rudich ECCC TR94-010 ; algébrisation Aaronson–Wigderson ECCC TR08-005/STOC 2008. L'exploitation de résidus explicites n'est pas un argument boîte noire, mais ne démontre aucun franchissement de ces barrières pour une séparation de classes. Aucun nouveau résultat P vs NP.
