# 2 janvier 2027 — Reconstruction dyadique complète par caractères absents

Statut : preuve écrite de la réduction et certificat fini exact réellement exécuté en C++17 ; non compilé en Lean, nouveauté internationale non établie. Prose originale CC BY 4.0, crédit Pascal Montmory ; code original Apache-2.0. Suite de 2027-01-01-network-code-signed-lifts.md (3552c7578ffab1e5259425ca8c40f06fbb53fcd9). Une difficulté : restituer le tenseur d'identité complet sur une voie avec des relèvements doubles connectés, et non le secteur nilpotent symétrisé. On résout cette question sur les dyadiques, pas sur F2. Le mélange de voies prévu dans la note précédente reste à étudier.

## 1. Modèle et résultat

Le code scalaire GF(4) de Zhang–Li–Li (arXiv:2612.32008v1, 19 décembre 2026, §V) reconstruit dans le journal : 15 sites, 34 arcs causaux, 11 demandes. W est l'ordre lexicographique des arcs débordants (v,d) de pas 1,4,6. On fixe la jauge de l'arbre de pas 1, les 20 tensions hors arbre x dans X=F2^20, et les 11 échanges aux extrémités y dans Y=F2^11. x!=0 signifie que le double relèvement est connexe. Les cartes locales scalaires restent exactement celles de la note voltage-rigidity. Pour une entrée de feuillets (u,v), écrire a=u+v, b=v dans GF(4)^11. La propagation est

    (a,b) -> (a,b + R_a(x,y)),
    R_a(x,y) = D_x a + diag(a)y,
    D_x = sum_e x_e D_e.

C'est exact en raison de epsilon²=0 dans GF(4)[C2], ou par induction sur l'ordonnancement causal. D_e est déterminé ici par simulation directe des deux feuillets avec un seul arc tordu, pas par différentiation approchée. G_{x,y} est l'indicateur entier 0/1 du graphe de ce transfert ; G_{0,0} est le tenseur d'identité complet, sur les 22 symboles GF(4) externes de chaque côté. Chaque G est une contraction fonctionnelle à transcript unique. La somme portera sur les INDICATEURS, non sur les matrices de transfert.

Théorème (preuve écrite + certificat exact) : il existe une liste de k=872 414 400 termes signés G_{x,y}, tous avec x!=0, tels que

    G_{0,0} = 2^(-5) sum_{j=1}^k s_j G_{x_j,y_j},   s_j in {+1,-1}.

La formule préserve intégralement l'information. Elle est exacte sur les rationnels dyadiques ; après multiplication par 32 c'est une identité entière. Le dénominateur 32 est un dénominateur suffisant, pas établi minimal. Cette formule ne prouve pas une identité ordinaire modulo 2. Les tensions diffèrent entre les termes, mais on peut les implanter sur un graphe physique commun explicite (section 4). La connexité seule n'est pas une économie asymptotique.

## 2. Mécanisme : caractères absents de la réponse dynamique

Pour a fixé, R_a : F2^31 -> F2^22 est linéaire binaire. Les coordonnées binaires de chaque GF(4) sont celles de la base (1,w). Soit R_a^* son dual binaire. Si le couple de caractères (chi,lambda) de X x Y n'appartient à im R_a^* pour AUCUN a, alors on a l'identité entière

    sum_{x,y} (-1)^(chi·x + lambda·y) G_{x,y} = 0.             (A)

Preuve : fixer entrée et sortie. Si l'augmentation de sortie diffère de a, tous les termes valent zéro. Sinon les paramètres qui produisent la sortie forment soit l'ensemble vide soit une fibre affine de R_a. Par non-appartenance à im R_a^* = (ker R_a)^perp, il existe h dans ker R_a tel que (chi,lambda)·h=1. L'involution z->z+h sur la fibre annule les termes deux à deux. Ceci vaut sur tous les points externes et sur Z. L'orthogonalité des caractères est standard ; le résultat propre à cette note est le certificat fini de caractères absents et son assemblage à faible dénominateur. Il ne s'agit pas d'un minorant de rang de tenseur cible.

Le certificat fournit une partition de Y^* en 26 sous-cubes L, chacun fixé par un ensemble I_L de coordonnées et une valeur t_L sur ces coordonnées. Poser d_L=|I_L|<=5. Pour chaque feuille, un chi_L est absent au sens (A) pour TOUS les lambda de la feuille. Les triplets (masque I_L, valeur t_L, chi_L), codés en décimal avec le bit de poids faible en première coordonnée, sont les suivants :

    (271,0,862463) (271,8,707535) (1287,256,94262) (1287,1280,700410)
    (263,4,212891) (263,260,1007562) (295,2,31286) (295,258,366575)
    (39,6,366575) (355,34,388333) (355,290,366575) (355,98,707535)
    (355,354,700410) (271,1,997144) (271,257,700410) (271,5,654210)
    (271,261,620891) (283,9,31286) (283,265,620891) (283,25,65202)
    (283,281,700410) (263,3,956684) (263,259,997589) (271,7,46742)
    (271,263,2063) (15,15,620891).

Pour chaque lambda, appliquer (A) avec son chi_L, puis sommer sur lambda. La somme des signes sur une feuille est nulle si supp(y) n'est pas inclus dans I_L ; sinon elle vaut 2^(11-d_L) (-1)^(t_L·y). On obtient, après division de l'identité entière par le facteur commun 2^6,

    0 = sum_x sum_L 2^(5-d_L) (-1)^(chi_L·x)
                     sum_{supp(y) subset I_L} (-1)^(t_L·y) G_{x,y}.

Pour x=0, la somme sur les feuilles redonne 32 si y=0 et 0 sinon (partition de TOUS les lambda). En isolant x=0 :

    32 G_{0,0} = -sum_{x!=0} sum_L 2^(5-d_L) (-1)^(chi_L·x)
                     sum_{supp(y) subset I_L} (-1)^(t_L·y) G_{x,y}.   (B)

Déployer 2^(5-d_L) en répétitions signées. Chaque feuille et chaque x fournit exactement 32 termes, d'où k=26*32*(2^20-1)=872414400, log2 k<30. Un index de 30 bits suffit : 20 pour x, 5 pour la feuille, 5 pour y restreint et les répétitions (rejeter x=0 et les six valeurs inutilisées de feuille). Les signes sont des parités sur ces bits et une table fixe de 26 triplets. Aucun besoin d'évaluer toutes les contractions. Le résultat ne dépend pas de la validité des bornes de Claude ou Gajesh.

## 3. Certificat et tentatives

Exécuté : tests/network_code_dyadic_repair.cpp, commit 42486c9856a18caaa431b7b68c6dbac2c58934db, blob dfc99386df2afbb0c4191c3e933645c12e833b96 identique au git hash-object du fichier exécuté. g++ (Debian 14.2.0-19) 14.2.0, -std=c++17 -O3 -Wall -Wextra -Werror, temps réel 1,22 s. Toutes assertions réussies.

- Simulation directe des deux feuillets sur les 11 vecteurs de base pour le réseau trivial et chacun des 20 arcs tordus ; vérification de l'augmentation et de l'identité triviale.
- Le dual binaire de R_a est engendré par 22 vecteurs (chi,lambda) calculés depuis les 22 bits de réponse. Pour chaque a, élimination sur les 20 coordonnées chi, puis image du noyau en 11 coordonnées lambda ; énumération exacte de la fibre en lambda pour chacun des 17 chi distincts du certificat. On teste tous les a : 1+ (4^11-1)/3 = 1 398 102 représentants, y compris zéro, couvrant les 4 194 304 augmentations. Le quotient par le facteur scalaire global GF(4)* est légitime car R_{c a}=c R_a, donc les images duales sont identiques. Pour chaque feuille, chaque lambda de la feuille est absent dans la fibre calculée pour son chi. Les 2048 lambda sont testés, sans échantillonnage.
- Contrôle indépendant de la somme des coefficients à x=0 en entiers pour les 2048 y : 32 au seul y=0. Pas de calcul flottant ni aléa dans le certificat final. La recherche exploratoire des chi a utilisé une liste pseudo-aléatoire déterministe et une recherche d'arbre de décision ; la vérification finale ne s'appuie pas sur cette exploration.
- La méthode est différente de la précédente symétrisation uniforme modulo 2 : elle choisit les signes en fonction des fréquences et non une unique somme paire. La symétrisation précédente donnait S!=0, S²=0 ; (B) donne G_{0,0}. La tentative précédente de trouver un témoin ponctuel à une voie échouait ; ici on obtient positivement l'identité sur les dyadiques. Le témoin à deux voies de la note précédente reste valable, même sur Q, dès que les tensions sont communes et qu'il n'y a pas de mélange. Il n'y a donc pas de tensorisation gratuite de (B) à tensions communes.

## 4. Coûts et support physique commun

Graphe de 30 sites (v,sheet). Pour chaque arc de l'arbre, inclure deux arcs droits ; pour chacun des 20 arcs hors arbre, inclure les deux choix de relèvement (quatre arcs au total), soit 108 arêtes. Seules 68 sont actives dans un terme, chacune porte un GF(4) de largeur 2. Les 6 liens d'échange entre feuillets aux sites de destination sont ajoutés explicitement pour les y autorisés ; échanger une demande demande deux messages GF(4) en sens opposés, largeur physique concaténée 4. Les demandes de même destination sont agrégées. Le certificat vérifie 114 arêtes communes, degré maximum 10, et somme maximale des carrés pour les liens d'échange <=112. Ainsi chaque terme a énergie quadratique non pondérée <=272+112=384 avant distribution de l'index. Les arêtes inutilisées ont largeur 0, autorisée dans la convention de contractions ; chaque terme conserve un support actif connecté grâce à x!=0. Aucune permutation aux extrémités n'est déclarée gratuite. L'énergie de l'original déconnecté est 272 : la réparation ne bat PAS ce coût.

Dans la convention de somme de contractions, chaque terme peut avoir ses cartes fixes propres, indexé par 30 bits. Si un circuit unique doit distribuer cet index à tous les sites, on peut le diffuser sur l'arbre formé des 28 arcs droits de pas 1 et d'un arc croisé hors arbre (29 arêtes). Ajouter 30 bits de largeur sur ces arêtes, chacune avait au plus 2 bits ; énergie supplémentaire <=29*(30²+2*30*2)=29580, total <=29964, borne conservatrice écrite, non optimisée. La connexité du support de fourniture est indépendante de x. Le degré dix n'est pas le degré quatre visé. On peut scinder les sites en chemins de ports, mais le coût de leurs faisceaux supplémentaires n'est pas inclus dans les valeurs 384 ou 29964 ; aucune économie à degré quatre n'est revendiquée. Le lemme de réécriture ne réalise ni la conversion de tables de Claude ni la répétition invariante avec charges réduites. La répétition indépendante sur r voies multiplie le dénominateur par 32^r et le logarithme du nombre de termes par r, et les largeurs concaténées peuvent faire croître l'énergie comme r². Elle ne démontre aucun taux C+L=o(sqrt(log m)).

## 5. Verrou exact et nouvelle conjecture

Pour Claude, une identité dans Z[1/2] est du bon type algébrique ; l'exposant dyadique 5 et les signes doivent être comptabilisés dans l'invariant, et il manque une diminution uniforme des charges et la conversion avec lookups. Aucune conclusion asymptotique n'est tirée de cette seule identité.

Pour Gajesh, geometry.md impose une somme ORDINAIRE sur F2 ; réduire 32 G_{0,0} modulo 2 efface le terme cible. Diviser par 32 n'est pas une opération du corps. Conjecture-test plus forte et précise : trouver une application affine chi(lambda)=chi0+M lambda (matrice binaire M de taille 20 x 11) dont le graphe soit entièrement absent de l'image de R_a^* pour tout a. La même preuve par caractères donnerait, après sommation sur lambda, directement

    G_{0,0} = -sum_{x!=0} (-1)^(chi0·x) G_{x,M^T x}

sur Z, donc sur F2, avec seulement 2^20-1 termes et sans dénominateur. La formule est conditionnelle ; M n'a pas été trouvé ni testé. Une section constante M=0 est impossible dans ce modèle : la note signed-lifts certifie une augmentation F dont x->D_x F est injective, donc tout chi est atteint pour au moins un lambda. La partition à 26 feuilles n'est pas une section affine. Même si la conjecture réussit, le problème de deux voies à tensions communes exige des cartes conjointes, et la réduction des coûts reste distincte. L'existence d'une représentation entière quelconque (hors de cette conjecture affine) n'est pas tranchée.

Le transfert IPS/Extended Frege avec extensions arbitraires n'est pas établi : la fermeture de l'identité tensorielle sous contraction avec un contexte entier ne borne pas le coût des substitutions d'extensions. Aucun nouveau minorant polynomial, aucune séparation P/NP, aucune levée des barrières de relativisation, natural proofs ou algébrisation. Le certificat ne traite pas de fonctions arbitraires, ni de portes oracle.

## 6. Audit documentaire et provenance

Mission utilisateur, README.md, docs/complexity.md de research/p-vs-np consultés ; quatre modules prescrits récupérés intégralement, blobs DirectionObstruction cd142f560d90b36500a2729513aeccdc863dcef1 ; AdaptiveBranchCounterexample 581edc2793977fddac45297f441c8e1f24930e99 ; TransferEncodingObstructions 187268314042a664080c447f4dc2a140f13afde6 ; SparseZeroCutoff c5e8b46b2417942218a5327c97db716f0b132544. Commit historique cee50932184204f31f5347b1e4234f3611c56a98 et note rank-branching retrouvés. Notes cumulatives signed-lifts, voltage-rigidity, causal-network-code-energy et injective-paired-expansion relues ; pas de relecture exhaustive du journal. Tête initiale 3552c7578ffab1e5259425ca8c40f06fbb53fcd9. Pas de modification du catalogue vérifié.

Claude : anthropics/crypto-notes, note 000139 au commit a9d52cd52f439085d5bcb306a8c318cd258878e9, https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits. Sept TeX et quatre Lean prioritaires récupérés, extraits et déclarations inspectés. Diagonal.tex exige une demi-unité qui survive modulo les entiers ; saving.tex réécrit en sommes entières pondérées, interpolation et regroupements, invariant.tex impose taille, échelle dyadique et application beta ; halving.tex donne la disjonction sur translation ou lookup, conversion.tex facture lookups exacts ou approximatifs avec erreur. Context.tex discute explicitement les barrières et le majorant quasi linéaire du réordonnancement. Main.lean enchaîne no_cheap_data_movement, signed_predictor_bound, quantum_predictor_bound, guessing_is_hard, lookupParity_is_hard, superlinear_bound ; DataMovement ne démontre pas deux minorants indépendants ; Predictors quantifie les niveaux et Language établit le langage en P à toutes les grandes longueurs. Lean 4.34.1 confirmé, licences MIT et CC0 1.0 retrouvées (blobs 60548a8bc335b1e361553839413d96203bc9e03e et 0e259d42c996742e9e3cba14c677129b2c1b6311). Le README Lean annonce propext, Classical.choice, Quot.sound seulement ; audit transitif non exécuté. PDF raw et capture web tentés, inaccessibles ; lean/lake absents, aucune compilation Lean indépendante. Le théorème annoncé en P est n(log n)^c pour un c>0 non chiffré, compatible avec P=NP.

Gajesh : source primaire https://github.com/Layr-Labs/circuitbreaker-llm-verifier/pull/1152, créée 2026-12-15 20:04:21 UTC ; body relie explicitement 71949bec-ddc8-4933-96ca-42263a7ed15f au replay db91ec1c-6ea5-4798-bae0-24a49353c4b0 ; tête 6cec711c03c2c0ed2acd857c193e5049b9487b74, PR fermée. Huit fichiers submission récupérés au SHA, sections initiales et bound.json, submission.json, geometry/compression inspectés. B2 exact, une sortie, toutes grandes longueurs effectives, langage NP uniforme total, borne annoncée n sqrt(log2 n)/5, remainder.terms=[], lane_endpoint(1), checks vide et pas de Lean parmi les huit fichiers. Licence spécifique non établie ; aucun texte tiers reproduit. La borne plus forte n^(1+nu) de diagonal.md est conditionnelle à walks.md ; la déclaration finale ne revendique qu'une borne quasi linéaire, compatible avec P=NP. Le statut Valid n'est pas pris comme preuve. Audit complet des six arguments non réalisé. Notre formule dyadique ne satisfait PAS geometry.md (1) sur F2.

Antériorités recherchées : Zhang–Li–Li arXiv:2612.32008v1, 2610.09367 ; Braverman–He 2610.10108 ; Fourier sur groupes abéliens finis (Gressman, https://www2.math.upenn.edu/~gressman/analysis/14-discrete.html ; O'Donnell, Analysis of Boolean Functions), orthogonalité classique, aucune priorité revendiquée sur ces outils. Grochow–Pitassi FOCS 2014 ECCC TR14-052, arXiv:1404.3820 ; Forbes–Shpilka–Tzameret–Wigderson CCC 2016, arXiv:1606.05050 ; Chen–Hu–Ren ECCC TR25-184 (18 novembre 2025) ; Aaronson–Wigderson STOC 2008, Razborov–Rudich ECCC TR94-010/STOC 1994, Baker–Gill–Solovay. Recherche ECCC/arXiv/STOC/FOCS/CCC ciblée, non exhaustive ; aucun certificat identique sur ce code identifié, sans jugement de priorité. Le nouvel apport est le certificat fini de caractères absents avec partition à profondeur 5 et l'identité complète (B), non la transformée de Walsh ou le code scalaire. Aucun résultat de source non auditée n'est repris comme acquis.
