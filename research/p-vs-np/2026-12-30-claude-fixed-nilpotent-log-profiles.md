# 30 décembre 2026 — Compression des radicaux tronqués d'ordre fixé par profils logarithmiques

Statut : preuve écrite dans un modèle auxiliaire homogène ; pas de certification Lean, pas de priorité revendiquée, pas de minorant général. Texte original CC BY 4.0, crédit Pascal Montmory ; test original Apache-2.0. Branche exclusive research/p-vs-np. Suite de paired-dual-number-rectangles (db78662c892fbf931160f76718c9d23e402443ec). Les conjectures et limites sont séparées de la preuve ci-dessous.

## 1. Difficulté et théorème

La note précédente traite les variables de carré nul. Peut-on garder le budget de compteurs lorsque chaque sommet porte une variable de nilpotence d+1, pour tout d fixé ? Les appariements simples deviennent des multigraphes avec collisions. Un calcul direct par états positionnels a jusqu'à (d+1)^(R+C) états. Ne pas supposer que le compte des collisions dépend uniquement du degré total.

Soient R,C entiers naturels, d≥1 fixé, k entier et U(X,Y) un polynôme entier sans terme constant, de degrés individuels ≤d, à coefficients bornés (borne fixe). Travailler dans l'algèbre où chaque x_i^(d+1) et y_j^(d+1) est nul. Pour des exposants alpha_i,beta_j dans [0,d], noter Z le coefficient correspondant dans

    P = ∏_{i=1}^R ∏_{j=1}^C (k+U(x_i,y_j)).

Poser L=max(2, RC+R+C), B=((2d)!)^(d+1), D=B^(R+C).

Théorème : DZ est une somme d'entiers indexable par O_d(log L) bits, chaque terme calculable en O_d(L polylog L) opérations binaires, avec accès aux histogrammes d'alpha et beta (ou à leurs listes, lisibles en O_d(L)). Les mêmes bornes valent pour un nombre fixé de rectangles homogènes avec un nombre fixé de couleurs et une troncature fixe, en prenant un dénominateur commun indépendant du choix des couleurs. Aucun inverse de k ; k=0 et les rectangles vides sont admis. La conclusion est une identité entière mise à l'échelle, non une somme exacte d'entiers pour Z sans échelle. Pour les échelles dyadiques de précision T=O(L) on retrouve Z/2^β modulo 1 simultanément pour β≤T, sans division impaire par terme.

## 2. Preuve : logarithme tronqué avec variable de comptage

Introduire un paramètre formel t. Dans Q[X,Y]/(X^(d+1),Y^(d+1)), U^(2d+1)=0. Écrire

    log(1+t U(X,Y)) = Σ_{a,b,l} λ_(a,b,l) X^a Y^b t^l,
    λ_(a,b,l)=(-1)^(l-1)[X^aY^b]U^l/l,

avec a,b≤d, a+b>0, 1≤l≤a+b≤2d. Le catalogue est de taille constante en L ; dénominateurs divisant (2d)!.

Poser P_a(x)=Σ_i x_i^a, Q_b(y)=Σ_j y_j^b, et P_0=R,Q_0=C. La série nilpotente exponentielle est finie. Par commutativité,

    ∏_{ij}(1+t U(x_i,y_j)) =
      exp(Σ_(a,b,l) λ_(a,b,l) t^l P_a(x) Q_b(y)).

La variable t est essentielle : les termes d'exposant l_total>RC doivent être rejetés avant de réintroduire k. En effet, [t^h] de ce produit est nul pour h>RC et, pour h≤RC, il donne la contribution à P après multiplication par k^(RC-h). Ceci justifie la spécialisation même à k=0 sans aucune division par k.

Appelons mixte un type q=(a,b,l) avec a,b>0, unaire ligne si a>0,b=0 et unaire colonne dans l'autre cas. Pour chaque ligne i, choisir un profil n_i(q) de multiplicités des types mixtes et unaires ligne satisfaisant Σ_q a n_i(q)=alpha_i. Pour chaque colonne j, choisir m_j(q) satisfaisant Σ_q b m_j(q)=beta_j. Chaque profil contient au plus d occurrences, donc appartient à un catalogue fini (d fixé). Pour chaque type mixte les deux sommes d'occurrences doivent coïncider : M_q=Σ_i n_i(q)=Σ_j m_j(q). Le coefficient associé aux profils étiquetés vaut

    W = ∏_q mixte M_q! λ_q^(M_q) /
              (∏_i n_i(q)! ∏_j m_j(q)!)
        × ∏_{i,q unaire ligne} (C λ_q)^n_i(q)/n_i(q)!
        × ∏_{j,q unaire colonne} (R λ_q)^m_j(q)/m_j(q)! .

Preuve : développer séparément exp(λ_q t^l P_a Q_b) pour q mixte. L'exposant M_q donne le facteur 1/M_q! ; les deux puissances P_a^M_q et Q_b^M_q donnent chacune un multinomial M_q! divisé par les factorielles locales. Pour q unaire, l'autre somme est constante et l'exponentielle se sépare sur les sommets. Le degré h en t est la somme des l pondérés par M_q pour les types mixtes et par toutes les occurrences unaires. Les contraintes locales imposent exactement les exposants cibles. Ne conserver que h≤RC, puis multiplier W par k^(RC-h). Les termes peuvent être négatifs.

Regrouper les profils par multiplicité H^row_(e,p) de chaque profil p chez les sommets d'exposant e, et H^col_(e,p) de même. Ils doivent avoir pour totaux les histogrammes des exposants. Multiplier W par le nombre de placements étiquetés, produit des multinomiaux par e et côté. Les égalités M_q et le degré h se calculent sur ces seuls compteurs. Ceci donne la somme annoncée sans énumérer les positions ni les configurations de multigraphes. Aucun rang, test d'identité ou hypothèse de rareté utilisé.

## 3. Entiers et budget

Attribuer la puissance λ_q des types mixtes au côté lignes. Chaque facteur local rationnel (avant les facteurs M_q!) est alors de dénominateur divisant B : au plus d puissances de λ, chacune de dénominateur divisant (2d)! ; le produit des factorielles de multiplicités divise d!. Ainsi, par sommet, multiplier le facteur local par B le rend entier. Leur produit fournit exactement l'échelle D, indépendante des profils et de k. La contribution entière se calcule directement en puissances des facteurs locaux mis à l'échelle, fois les M_q!, multinomiaux de placements et k^(RC-h). Aucune division par une valeur de facteur. Factorielles et divisions exactes pour multinomiaux autorisées, avec diviseurs strictement positifs.

Le nombre de compteurs est O_d(1), bornés par R+C. Les factorielles ont O_d((R+C) log(2+R+C)) bits, qui dépasse L pour des rectangles très minces dans cette borne grossière ; la borne correcte générale est O_d(L log L) bits, suffisante pour O_d(L polylog L). Les puissances de k ont O(L) bits ; D et les facteurs locaux mis à l'échelle ont des tailles totales O_d(L log L), y compris les puissances de R,C. Arithmétique entière rapide (produits équilibrés, exponentiation binaire, divisions exactes) donne le coût par terme annoncé. L'ensemble des indices pour un seul rectangle est polynomial en L pour d fixé.

D=2^v D_odd. Si DZ=Σ_t N_t, prendre u=D_odd^(-1) mod 2^(T+v) et r_t=(u N_t) mod 2^(T+v). Alors pour β≤T,

    Σ_t r_t / 2^(β+v) = Z / 2^β mod 1.

Car Σ r_t ≡ u DZ ≡ 2^v Z mod 2^(T+v). L'inversion impaire modulaire par doublement de précision et les produits ont un coût quasi linéaire en T+v, à facteurs polylog près. Le budget inclut la précision v=O_d(R+C). Pour T=O(L), ce coût reste O_d(L polylog L). La congruence porte sur la somme entière, pas sur un remplacement sous un multiplicateur non entier.

## 4. Application au monoïde saturé et aux arbres de la note précédente

Pour A={0,...,d+1}, loi min(d+1,a+b), dans Z[A] poser p=e_(d+1), q=e_0-p, x=e_1-p. On a p²=p, q²=q, pq=px=0, qx=x, x^j=e_j-p pour 1≤j≤d+1, donc x^(d+1)=0. La base p,q,x,...,x^d est entière inversible. D'où Z[A] ≅ Z × Z[X]/(X^(d+1)). La preuve de la décomposition est intégrale, sans caractère complexe.

Dans le modèle de la note précédente : grille complète M×M, M=2^h, L=4M²-2 ; alphabet et poids locaux fixés, deux arbres binaires ordonnés avec catalogues de règles bornés par niveau. Choisir les histogrammes de couleurs p,q,x,...,x^d via les multiplicités des règles par niveau, comme précédemment. Pour chaque sommet, répartir son exposant cible entre les rectangles incidents ; le nombre de secteurs est fixe. Utiliser des compteurs pour les profils de cette répartition, et leurs multinomiaux, pour compter toutes les allocations de positions. Les noyaux des rectangles sont constants selon la paire de secteurs. La symétrie des rectangles est indépendante de l'ordre des arbres.

Pour les quatre rectangles (y compris les vides), la somme des R+C locaux est 4M, car chaque côté de M sommets est compté deux fois. L'échelle globale B^(4M) ne dépend donc pas de la distribution des secteurs. En secteur scalaire on impose degré zéro et U sans variable correspondante. Multiplier les contributions de rectangles puis les poids des arbres. On obtient une somme entière mise à l'échelle de Z, ou sa version dyadique normalisée, avec O_d(log² L) bits d'indices et O_d(L polylog L) coût par terme, grâce aux O(log M) niveaux à nombre constant de compteurs. Les entiers intermédiaires des arbres ont O(L polylog L) bits. Il s'agit d'une extension écrite du modèle précédent ; le test ci-dessous vérifie le lemme des rectangles, pas la composition intégrale des arbres.

## 5. Tentatives différentes, contre-exemples, conjecture

- Développement positionnel direct : une DP sur les vecteurs de degrés est correcte mais son espace d'états cartésien peut être exponentiel en R+C. Les profils de logarithme changent l'ordre des opérations : les collisions de cellules sont compensées par les termes de log, les occurrences mixtes appariées ensuite, sans prétendre que le graphe réel est simple.
- Essai de conserver uniquement des facteurs logarithmiques entiers : faux. R=1,C=3,d=2,U=X,k=1, coefficient de x². Les contributions de exp(3 log(1+t x)) au degré t² sont -3/2 et 9/2, dont la somme est 3. Il faut conserver une échelle commune ou une autre méthode de regroupement ; arrondir les fractions séparément détruit l'identité. Le filtrage en t est également nécessaire : pour R=C=1,U=X, le degré t² disparaît seulement après annulation des contributions 1/2 et -1/2 ; on ne peut pas attribuer une puissance négative de k à chacune.
- Uniformité en d non obtenue : même U=X fournit un catalogue de profils pour exposant d indexé par partitions entières de d. Ce n'est pas un minorant intrinsèque (ce noyau admet un calcul binomial immédiat), mais l'explosion du catalogue interdit de présenter O_d comme une constante universelle indépendante de la charge.

Conjecture (non prouvée) : pour les vrais historiques engendrés par Saving et le rééquilibrage de Claude, obtenir une représentation en un nombre borné de familles de rectangles ou une factorisation alternative dont le catalogue de profils et l'échelle peuvent être codés dans le budget de Stage, avec la taille par site et les conditions de tameness préservées, même quand les charges croissent. La simple invariance par translations ne donne pas une homogénéité par permutations des lignes/colonnes. La preuve présente lève la nilpotence fixée, pas la difficulté géométrique ou la dépendance en d. O(L polylog L) est une borne d'évaluation globale d'un terme dans ce modèle auxiliaire, pas la réduction de taille par site exigée par Halving. Aucun mécanisme au-delà des minorants quasi linéaires n'est démontré.

## 6. Tests effectivement exécutés

Python 3, arithmétique exacte Fraction et entiers : script tests/rectangle_profiles_test.py ; commit 265772162ece8f6ebbb580540f6f3ab706394126, blob 526c5ff7a44436cba91a1c1b11e8c1dc86726f8f identique au script local (git hash-object). Graine 20261230. 864 comparaisons entre formule par profils (histogrammes, multinomiaux, appariement par totaux mixtes) et DP directe sur les cellules. 232 avec k=0, 85 coefficients négatifs ; sous-ensembles des 864. d=1,2,3 ; rectangles jusqu'à 2×2, d=3 en rectangles minces, y compris rectangles vides. 2592 congruences dyadiques aux précisions 1,3,7. Toutes assertions réussies. Les tests regroupent aussi des profils ayant les mêmes totaux ; ils ne prouvent ni le coût asymptotique, ni la composition avec arbres, ni Stage. Aucun Lean exécuté.

## 7. Audit source et provenance (distinct du résultat)

Mission relue, inventaire du répertoire cumulatif research/p-vs-np obtenu, dernière note paired-dual-number-rectangles lue intégralement, README et docs/complexity lus de façon ciblée ; pas de lecture exhaustive de l'ensemble des notes. Les quatre Lean DirectionObstruction, AdaptiveBranchCounterexample, TransferEncodingObstructions et SparseZeroCutoff ont été lus intégralement sur la branche (blobs respectifs cd142f560d90b36500a2729513aeccdc863dcef1, 581edc2793977fddac45297f441c8e1f24930e99, 187268314042a664080c447f4dc2a140f13afde6, c5e8b46b2417942218a5327c97db716f0b132544). Respectivement : témoin de test incomplet, divergence de transcript adaptatif, rupture d'annulation dans F3, identité de noyau d'esquisse. Aucun résultat de minoration général. Commit cee50932184204f31f5347b1e4234f3611c56a98 retrouvé et patch consulté partiellement ; il correspond à rank-branching. LICENSING lu. Branche initiale vérifiée db78662c892fbf931160f76718c9d23e402443ec.

Claude : https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits ; dernière version de la note retrouvée à ce SHA. README racine confirme MIT OU CC0 1.0, contenu tiers conservant ses droits. Sources tex diagonal, crossing, saving, invariant, halving, conversion, context récupérées ; lecture ciblée des énoncés et coûts, pas audit de chaque inférence. Diagonal : ajout 1/2, après halving répété, modulo 1 ; Saving : erreur zéro mais charge et hauteur augmentent ; Stage : degré statique 128, erreur c·2^(-floor(n/c)), au plus c réseaux, nouvelle taille floor(2^a n l/(2 l')) ; Conversion : requêtes de table, compaction et calcul exact des exceptions. Halving impose taille (2^(a-1)s,A(ρ+w)), nombre de pièces ≤A, et deux contraintes d'échelle ; notre résultat ne les établit pas. Lean Main, DataMovement, Predictors, Language récupérés, chaînes de déclarations examinées. Main superlinear_bound et no_linear_circuits s'appuient sur no_cheap_data_movement, signed_predictor_bound, quantum_predictor_bound et LookupParityIsHard.superlinear. DataMovement sépare les cas Stage existe ou n'existe pas. README Lean annonce 4.34.1 et seulement propext, Classical.choice, Quot.sound. Pas de compilation ni audit transitif indépendant ; lean, lake, elan absents (command -v). PDF : blob c9a23a3045a8b77f737150d491e11475c74202ab, 969230 octets, téléchargement raw tenté via web (échec) et curl (DNS indisponible). Aucun contrôle visuel. Le README de Claude souligne que la tâche de permutation a une majoration O(n log n), excluant un minorant n^(1+ε) pour cette même tâche.

Gajesh2007 : PR https://github.com/Layr-Labs/circuitbreaker-llm-verifier/pull/1152 , datée 15 décembre 2026, rejoue l'identifiant 71949bec-ddc8-4933-96ca-42263a7ed15f, tête 6cec711c03c2c0ed2acd857c193e5049b9487b74. proof.md, bound.json, diagonal, geometry, walks, compression, transfer récupérés ; lecture ciblée. Le JSON (blob 75232945858c65531da6f4660e181c23b19df088) fixe n sqrt(log2 n)/5, reste explicitement vide, lane_endpoint d'exposant 1. Langue universelle NP à vérificateur polynomial et témoins séparés ; B2 toutes 16 fonctions de deux bits, exact, profondeur et fanout quelconques. Sommes de réseaux F2 ; Claude traite des sommes réelles approchées et une langue P, ainsi que des modèles quantiques. Gajesh annonce une borne n^(1+ν) intermédiaire conditionnelle aux graphes de walks, sur un calcul H_M à requêtes ; ce n'est pas un minorant inconditionnel pour la langue NP annoncée. L'arbre récursif complet à ce SHA est non tronqué et ne contient aucun .lean, lean-toolchain ni fichier dont le nom contient license. Droits de réutilisation non établis, aucune copie de texte de preuve. Capture Valid non utilisée. Ni l'une ni l'autre des bornes finales annoncées ne sépare P de NP.

## 8. Antériorités et barrières

Miller–Harrison, Exact Enumeration and Sampling of Matrices with Specified Margins, arXiv:1104.0323 (2011), et arXiv:1301.6635 (2013) : comptage exact polynomial pour marges de colonnes bornées par DP, cas spéciaux proches. Le logarithme/exponentielle formels et les multinomiaux sont classiques ; l'originalité du compilateur de termes mis à l'échelle n'est pas établie. Recherche ciblée arXiv, ECCC, actes STOC/FOCS et CCC, non revue exhaustive. Sources de barrières : Baker–Gill–Solovay DOI 10.1137/0204037 ; Razborov–Rudich ECCC TR94-010 ; Aaronson–Wigderson ECCC TR08-005. Notre modèle n'est pas une simulation en présence d'oracles arbitraires ; aucune propriété large et constructive de tables de vérité utile contre circuits généraux n'est proposée ; aucune analyse d'oracles algébriquement étendus ne prouve le franchissement de l'algébrisation.

Grochow–Pitassi (FOCS 2014, ECCC TR14-052, arXiv:1404.3820) : minorant superpolynomial pour IPS général implique VP≠VNP ; ne pas assimiler VP/VNP à P/NP. Forbes–Shpilka–Tzameret–Wigderson, CCC 2016, DOI 10.4230/LIPIcs.CCC.2016.32, bornes pour fragments IPS ; ce ne sont pas des bornes pour extensions EF arbitraires. La preuve ci-dessus a lieu dans un quotient tronqué, pas une identité libre d'IPS. Aucun transfert EF/IPS général établi. Un minorant superpolynomial pour une langue NP suffirait à P≠NP ; un exposant polynomial fixé >1 ne suffit pas.
