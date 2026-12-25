# 25 décembre 2026 — Contiguïté à frontière mobile pour coefficients centraux

Statut : preuve mathématique écrite, non contrôlée par Lean, originalité scientifique non établie. Prose originale CC BY 4.0 ; script original Apache-2.0 suivant LICENSING.md. Suite de b431099e22282c692a518bc27df209311565f298. Aucun nouveau minorant de circuits décisionnels.

## Difficulté unique

La note central-coefficients-lattice traite les fibres de dimension au plus 1 et les rayons affines fixes. Ici on traite une véritable somme à plusieurs indices libres avec paramètres indépendants, en déplaçant simultanément le bord de troncature et l'indice de coefficient. On conserve une multiplicité dyadique arbitraire et les deux facteurs 1/(1-z),1/(1-w). Aucun résultat d'atteignabilité dans saving n'est supposé.

## Théorème (preuve écrite)

Fixer V>=0. Pour 0<=m,n,u,h,k<=L, 0<=v<=V, epsilon dans {-1,1}, calculer exactement

    C = [z^h w^k] (1+epsilon z w)^m (z+w)^n /
                         ((1-z)(1-2z)^u (1-w)(1-2w)^v).

Il existe des circuits booléens déterministes de fan-in borné, uniformément constructibles en temps polynomial en L+2, de taille soft-O(L+1), constantes dépendant de V. Tous m,n,u,h,k sont libres, y compris au centre. Pas de témoin additionnel ; calcul entier signé, donc aussi la phase modulo 1 à échelle dyadique O(L). Par symétrie on peut échanger les deux axes (avec échange de h,k). Contrairement au théorème de ligne entière, même v=0 a cinq directions avec multiplicité (deux binômes, deux réciproques en z et un en w), rang 2, nullité 3 lorsque les facteurs sont présents. Le fait que le pôle en w a ordre borné est indispensable à CETTE preuve.

### A. Récurrence exacte à coupure mobile

Poser D(z)=1/((1-z)(1-2z)^u), D_i=[z^i]D, D_i=0 pour i<0. Pour lambda=1 ou 2, N>=0 et 0<=r<=N,

    B_r(z)=sum_{b=r}^N binom(N,b) lambda^b z^b,
    W_r=binom(N,r) lambda^r,
    f_r(i)=[z^i]B_r(z)D(z).

Dérivation formelle :

    (1+lambda z) B'_r - N lambda B_r = r W_r z^(r-1)

(le membre droit est zéro si r=0). Donc F=B_r D satisfait

    G F' = K F + r W_r z^(r-1)(1-z)(1-2z)D,
    G=(1+lambda z)(1-z)(1-2z),
    K=N lambda (1-z)(1-2z)+(1+lambda z)(1-2z)
         +2u(1+lambda z)(1-z).

Écrire G=sum g_j z^j, K=sum k_j z^j. L'équation au coefficient t est

    sum_{j=0}^3 g_j(t-j+1) f_r(t-j+1)
        -sum_{j=0}^2 k_j f_r(t-j)
      = r W_r (D_{t-r+1}-3D_{t-r}+2D_{t-r-1}).

Tous les coefficients d'une transition sont des entiers O(log(L+2)) bits lorsque les indices sont O(L). On a g_0=1, g_3=2lambda, k_2=2lambda(N-1-u).

L'état f_r(H),f_r(H-1),f_r(H-2) permet de calculer f_r(H-3) par t=H-1, avec dénominateur

    g_3(H-3)-k_2 = 2lambda(H+u-N-2).

Il faut ensuite déplacer r si r'=r+1 :

    f_{r+1}(i)=f_r(i)-W_r D_{i-r}.

La correction est exacte, et non une approximation marginale. En cas r'=r on ne soustrait rien. L'indice H décroît de 1 à chaque pas ; r croît de 0 ou 1. Il existe au plus UNE singularité de la transition arrière (H=N+2-u) avec H>=3. Traiter séparément H<3 (au plus deux transitions). À ces points réinitialiser à la position suivante par la procédure avant ci-dessous. Le chemin est entièrement déterminé par les paramètres ; pas de recherche de certificat ni de récurrence générique supposée.

### B. État de dimension fixe et graines à coût économique

Pour ne pas calculer une table de O(L) grands entiers D_i, maintenir les quatre coordonnées X_j=W_r D_{H-r-j}, 0<=j<=3. La force dans l'équation arrière vaut r(X_0-3X_1+2X_2). Les trois corrections du bord valent X_1,X_2,X_3.

La dérivation de D donne

    (t+1) D_{t+1}=(3t+1+2u)D_t-2(t+u)D_{t-1}.

Pour descendre, diviser par 2(t+u) seulement si t>=1 ; pour atteindre un indice négatif, utiliser zéro. Ces règles permettent de décaler X vers les indices inférieurs de 1 ou 2, puis de le multiplier, si r croît, par W_{r+1}/W_r=lambda(N-r)/(r+1). Le rapport n'est appliqué que si r+1<=N. Le nouvel état est précisément W_{r'} D_{H-1-r'-j}. Les coordonnées négatives sont nulles sans division. Les étapes sont linéaires rationnelles de dimension fixe et coefficients O(log L) bits.

Pour une graine arbitraire (r,H) : calculer W_r par factorielle et puissance entière, coût soft-O(L), puis démarrer F avec f_r(0)=1 si r=0, sinon 0, et les coefficients négatifs nuls. Parcourir t de 0 à H-1 en utilisant l'équation A dans le sens avant : coefficient de f_r(t+1) égal à t+1, jamais nul. Tenir la force au moyen de W_r D_i, calculé par la récurrence avant de D et un petit tampon, initialisé par W_r en indice zéro. L'indice nécessaire t-r+1 croît de 1 ; lorsqu'il est négatif employer zéro. Calculer le X final également par la récurrence avant, en conservant les quatre derniers coefficients. Tout ce calcul forme une composition de O(L) transitions rationnelles de dimension fixe. Pas de liste de O(L) entiers longs. Les graines sont calculées à un nombre borné de points : début, unique singularité arrière et dernières transitions de petit H. Les segments sont déterminés par des comparaisons et des formules affines.

### C. Deuxième axe : pôle fixé, réduction exacte sans hypothèse de positivité

Pour q>=0,

    [w^q] 1/((1-w)(1-2w)^v) = (-1)^v + 2^q P_v(q),
    P_v(q)=2 sum_{j=1}^v (-1)^(v-j) binom(q+j-1,j-1).

Cela résulte de la décomposition en fractions simples
(-1)^v/(1-w)+sum_{j=1}^v 2(-1)^(v-j)/(1-2w)^j.
Pour v=0, P_v=0. Pour q<0 le coefficient est zéro, et il ne faut pas utiliser la formule polynomiale à sa place.

Développer les deux binômes du numérateur, avec indices a,b. Les indices résiduels sont h-a-b et q=k-n-a+b. Le terme constant (-1)^v en w donne

    (-1)^v sum_a epsilon^a binom(m,a)
                      f_{max(0,a+n-k)}(h-a),

avec N=n, lambda=1 ; limiter a à [0,min(m,h,k)]. Le terme 2^q P_v(q) : écrire P_v(k-n-a+b) dans la base b^{underline j} pour j<v. Les coefficients sont des polynômes rationnels en a,k,n de degré borné, calculables par différences finies, à O(log L) bits ; dénominateurs constants. Utiliser

    b^{underline j} binom(n,b) 2^b
        = n^{underline j} 2^j binom(n-j,b-j) 2^(b-j).

Pour j<=n, après le décalage b'=b-j, on a N=n-j, lambda=2,
r=max(0,a+n-k-j), H=h-a-j, a dans [0,min(m,h-j,k)].
Le poids extérieur est epsilon^a binom(m,a) 2^(k-n-a+j) n^{underline j} multiplié par le coefficient polynomial correspondant. Les puissances de deux d'exposants négatifs sont rationnelles exactes ; aucune approximation. Le résultat final est entier. À chaque composante il suffit d'un parcours A-B. Le nombre de composantes est au plus V+1.

### D. Coût binaire, et non coût arithmétique unitaire

Le poids extérieur hypergéométrique initial (sans coefficient polynomial) a O(L) bits au numérateur et dénominateur ; son rapport successif vaut epsilon(m-a)/(a+1) pour lambda=1, ou epsilon(m-a)/(2(a+1)) pour lambda=2. L'appliquer seulement à a<m. Pour additionner les produits de ce poids par f_r(H), utiliser le produit tensoriel de l'état de poids et de l'état A-B, puis une coordonnée d'accumulation. Les coefficients polynomiaux de C entrent dans cette coordonnée sans les diviser. Toutes les matrices ont dimension fixe, et après dénominateur commun par transition les entiers ont O(log(L+2)) bits. Les graines sont des vecteurs rationnels de taille soft-O(L), calculées par produit équilibré des transitions avant.

Pour O(L) transitions, multiplier les matrices entières et les dénominateurs séparément par arbres équilibrés : à chaque niveau, longueur totale O(L log(L+2)) bits (dimension fixe). Multiplication et division entière de taille quasi linéaire : Reif–Tate, STOC 1989/SIAM J Comput 1990, DOI 10.1137/0219064. Diviser exactement à la fin, en traitant les signes. Le calcul du chemin et des coefficients de transition utilise au plus soft-O(L) gates : paramètres binaires, O(L) indices préalloués, branches de longueur variable masquées par identités et dénominateurs inactifs remplacés par 1. Les O(1) réinitialisations sont calculées sur segments séparés, puis les sommes des segments sont additionnées. Les graines, la propagation et les divisions finales ont toutes taille soft-O(L). La sortie a O(L) bits (nombre polynomial de termes de taille exponentielle en O(L) pour ce catalogue fixe). Cela démontre la borne annoncée. Ni synthèse effective du circuit ni compilation Lean dans cette session.

## Deux tentatives non équivalentes mises en échec

1. Figer la frontière r pendant la marche en H. Avec N=1,u=1,lambda=1, on a f_0(1)=4 mais f_1(1)=1 : l'erreur est D_1=3. La transition arrière seule ne respecte pas le changement de contrainte sur q. On doit soustraire la contribution du bord effectivement éliminé. Ce n'est pas une obstruction de rang ou de moments.
2. Supposer que le parcours arrière est toujours régulier. Avec N=2,u=1,lambda=1,H=3, le dénominateur est zéro alors que f_0(3)>0. La correction de frontière ne répare pas cette singularité ; la réinitialisation avant est distincte et nécessaire.

Limite supplémentaire du traitement de w : pour v>0 variable, P_v a degré exactement v-1 (coefficient dominant 2/(v-1)!). Donc le nombre de composantes de C n'est plus constant. Les arguments de cette note ne donnent PAS soft-O(L) pour u et v tous deux libres. Ce constat ne constitue pas un minorant algorithmique.

## Tests exacts réellement exécutés

Python 3.13.5, python -W error claude_moving_boundary_test.py, toutes assertions réussies :
- 2400 cas exhaustifs v=0 et 650 cas pseudo-aléatoires v=1..4, paramètres indépendants et signes, comparaison au double développement direct ;
- 100 coefficients de fractions simples ;
- 13181 fenêtres f contrôlées directement, dont 5956 transitions arrière régulières, 3274 corrections de bord et 402 réinitialisations sur singularité (compteurs recouvrants) ;
- 9101 fenêtres supplémentaires de l'état X pondéré, avec décroissance via récurrence et actualisation de W ; comparaison à la table de référence ;
- les deux contre-exemples ci-dessus.
SHA-256 du script exécuté e8675d647fec2fcfba6386006d650364a332c02dd936003fbd57c2621756677a. Les tests emploient des tables de référence pour vérifier les graines ; ils ne démontrent pas le coût asymptotique et ne testent pas une synthèse équilibrée du circuit complet. Script joint au rapport, non inclus dans ce commit.

## Conjecture non validée (suite)

Pour u,v tous deux O(L), obtenir un état de dimension constante (ou polylog L avec coût total soft-O(L)), des transitions à coefficients de taille polylog L, et un nombre de graines de coût cumulé soft-O(L) le long d'un chemin de longueur O(L) sur le réseau des paramètres. Il faut remplacer la décomposition à v composantes par une propagation conjointe de la convolution tronquée avec D_v(q), en gardant simultanément la correction de bord et les singularités. Il n'est pas prouvé qu'un tel état existe pour cette famille, encore moins pour le catalogue entier ou les historiques successifs issus de start. Le budget O(n_J l_J 2^o(J)) et un mécanisme de diagonalisation au-delà du quasi linéaire ne sont pas atteints. Même une normalisation complète de la tâche décisionnelle actuelle de Claude est limitée par son circuit de tri O(n log n) (context.tex) ; il faudrait une autre tâche pour un minorant n^(1+epsilon).

## Audit et provenance

Branche personnelle : research/p-vs-np, tête initiale b431099e22282c692a518bc27df209311565f298. Mission de la demande, README de Complexity, docs/complexity.md, LICENSING.md, les quatre modules DirectionObstruction, AdaptiveBranchCounterexample, TransferEncodingObstructions, SparseZeroCutoff récupérés et relus de façon ciblée. Le commit cee50932184204f31f5347b1e4234f3611c56a98 et la note rank-branching ont été récupérés ; dernier journal central-coefficients-lattice récupéré et lu (preuve et verrou). L'arborescence ne montre pas de fichier séparé intitulé mission/journal ; le corpus des notes est le journal de travail utilisé. Pas de relecture exhaustive de toutes les notes historiques ni des quatre modules dans leur intégralité (extraits pour DirectionObstruction et doc).

Claude, https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits ; licences MIT ou CC0 1.0 confirmées au README racine et aux deux licences. Les sept fichiers TeX et Main/DataMovement/Predictors/Language ont été récupérés, lecture ciblée. Le PDF brut n'a pas pu être ouvert et la capture a échoué. README Lean et lean-toolchain : Lean 4.34.1, Mathlib ; README déclare propext, Classical.choice, Quot.sound. Pas de contrôle transitif indépendant ; lean/lake/elan absents, aucune compilation exécutée. Statements.lean SuperlinearBound affirme une langue L dans P et c>0 avec borne n(log_2 n)^c pour tout n assez grand, circuits booléens binaires. NoCheapDataMovement concerne le coût conjoint des translations et des look-ups. Conversion.tex utilise des tables arbitraires câblées en dur, non des algorithmes uniformes individuels pour tous leurs coefficients ; notre théorème d'évaluation ne remplace ni cette hypothèse ni l'étape de routage. Diagonal.tex oppose une demi-unité modulo 1 à une somme universelle supposée compressible. Les coefficients signés ne sont pas évalués dans cette preuve. L'assertion de vérification Lean est celle des auteurs, pas une exécution de notre part.

Gajesh Naik, dépôt distinct https://github.com/Gajesh2007/superlinear-circuit-bounds/tree/3380d1789ba4c56e32ae504e7971a57f5ae09e7e (MIT, licence relue), date du manuscrit 15 décembre 2026, paper2 TeX blob 8cd70856eaa3c862761f09e7e311d5947043501d. La macro PP désigne P, modèle B2 fan-in 2, profondeur et fan-out libres. L'énoncé retrouvé donne c>0 existentiel, et l'autre papier porte sur espace linéaire et temps alternant linéaire : ces classes ne doivent pas être identifiées à P ou NP. L'arborescence de cette version n'a pas de Lean. Commit demandé 6cec711c03c2c0ed2acd857c193e5049b9487b74 : HTTP 422. Recherches web du SHA, identifiant 71949bec-ddc8-4933-96ca-42263a7ed15f, lane projection et zero remainder sans source primaire exacte retrouvée. Aucun certificat de la borne n sqrt(log_2 n)/5. Ne pas assimiler les annonces de ce dépôt ou des vérificateurs Python à un audit complet. Aucune affirmation d'équivalence entre parité F2 de ce manuscrit et calcul dyadique signé de Claude.

Antériorités : Bostan–Lairez–Salvy, Multiple binomial sums (arXiv:1510.07487, JSC 2017, DOI 10.1016/j.jsc.2016.04.002) ; récurrences, sommes partielles et singularités classiques. Reif–Tate, op. cit. Notre combinaison explicite de la frontière mobile, de la singularité isolée et des facteurs dyadiques à un ordre libre n'a pas été identifiée dans cette recherche limitée ; nouveauté non établie. ECCC TR21-138 / STOC 2021 Santhanam–Tzameret, FOCS 2014 Grochow–Pitassi arXiv:1404.3820, CCC 2016 Forbes–Shpilka–Tzameret–Wigderson, STOC 2024 Hakoniemi–Limaye–Tzameret, STOC 2026 Elbaz–Govindasamy–Lu–Tzameret (arXiv:2506.17210). Les résultats de fragments IPS ne transfèrent pas notre algorithme à IPS/EF général. Aucun passage démontré de P vs SIZE(n polylog n) à P vs NP, ni aux extensions arbitraires. Relativisation (Baker–Gill–Solovay), preuves naturelles (Razborov–Rudich ECCC TR94-010), algébrisation (Aaronson–Wigderson ECCC TR08-005/STOC 2008) : les calculs explicites exploitent la structure et non des portes-oracles arbitraires, mais n'établissent aucun franchissement de ces barrières pour une séparation de classes.

