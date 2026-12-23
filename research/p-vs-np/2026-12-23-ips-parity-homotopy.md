# 2026-12-23 — Contraction de Koszul en caractéristique zéro : coût de la symétrie

Statut : preuve mathématique écrite, contrôles exacts finis, non compilée dans Lean. Originalité non établie. Aucune séparation P/NP, aucune borne inférieure sur IPS général. Les notes de recherche restent séparées des preuves formelles.

## Audit cumulatif et littérature

Mission relue dans la conversation. Sur research/p-vs-np : README.md, docs/complexity.md (62 déclarations), quatre modules Lean DirectionObstruction (cd142f560d90b36500a2729513aeccdc863dcef1), AdaptiveBranchCounterexample (581edc2793977fddac45297f441c8e1f24930e99), TransferEncodingObstructions (187268314042a664080c447f4dc2a140f13afde6), SparseZeroCutoff (c5e8b46b2417942218a5327c97db716f0b132544), diff du commit cee50932184204f31f5347b1e4234f3611c56a98 et les six notes datées (rank-branching, ips-adic-flattening, ips-triangular-lift-barrier, ips-constructive-syzygy-transport, ips-frobenius-syzygy-filling, ips-koszul-boundary-hardness). Les chemins README.md, MISSION.md et JOURNAL.md dans research/p-vs-np renvoient 404 : les six notes constituent le journal. Le dernier résultat (blob 4f203d44c66a8a033db06d83d9f8b7c1e50796a4) concerne les générateurs supplémentaires, pas la seule suite régulière booléenne. Le cas de caractéristique zéro de son remplissage compact reste le verrou choisi ici.

Antériorités : Grochow–Pitassi, Circuit Complexity, Proof Complexity, and Polynomial Identity Testing, FOCS 2014/JACM 2018, https://eccc.weizmann.ac.il/report/2014/052/ et https://arxiv.org/abs/1404.3820 ; Valiant, Completeness Classes in Algebra, STOC 1979, DOI 10.1145/800135.804419 ; contraction d'Euler du complexe de Koszul (classique), exactitude pour suites régulières, Stacks Project https://stacks.math.columbia.edu/tag/062D ; Hakoniemi–Limaye–Tzameret, ECCC TR26-070, https://eccc.weizmann.ac.il/report/2026/070/ (roABP, non IPS général) ; Forbes–Shpilka–Volk, https://eccc.weizmann.ac.il/report/2017/007/ (barrière des preuves naturelles algébriques). Recherche ciblée sur homotopies de Koszul, syzygies, Frobenius, circuits et coût des sommes booléennes : aucune formulation identique de la réduction de complexité ci-dessous identifiée ; recherche non exhaustive. Les identités homologiques et la complétude du permanent sont classiques.

Actualisation bibliographique : des annonces publiques VP != VNP avec artefacts Lean par OpenAI et Anthropic datées du 23 novembre 2026 ont été identifiées. Une communication de Harvard du 17 décembre 2026 indique une vérification humaine encore en cours et distingue ce problème de P vs NP. Ne pas traiter les anciennes notes présentant VP/VNP comme ouvert comme une vérification de l'état actuel ; ne pas prétendre avoir audité ces nouvelles preuves. Le présent résultat est une implication mathématique conditionnelle, indépendante de l'issue de cet audit.

## 1. Conjecture testée et construction

K corps fixé de caractéristique zéro, R=K[x_1,...,x_n], b_i=x_i^2-x_i, u_i=2x_i-1. Chercher un remplissage polynomial de taille de circuit poly(n,s,D) d'une syzygie S de taille s et degré sémantique <=D, sans imposer de jauge triangulaire. Hypothèse plus spécifique testée : une contraction radiale respectant exactement les symétries indépendantes x_i -> 1-x_i fournit un tel remplissage.

On a R libre sur K[b] de base u^chi, chi dans {0,1}^n, puisque u_i^2=1+4b_i et que les parités des exposants en u sont disjointes. Écrire S_i=sum_chi u^chi T_{i,chi}(b). Si sum_i b_i S_i=0, alors sum_i B_i T_{i,chi}(B)=0 pour chaque chi, les B_i étant des indéterminées indépendantes.

Définir une matrice alternée canonique (une contraction choisie, non la seule équivariante)
 Hpar_ij = sum_chi u^chi integral_0^1 t [partial_j T_{i,chi}(t b)-partial_i T_{j,chi}(t b)] dt.
L'intégrale est formelle : t^r -> 1/(r+1). Elle n'est pas une opération autorisée gratuitement dans le modèle de circuits.

En dérivant sum B_j T_j=0, on obtient sum B_j partial_i T_j=-T_i. Par suite
 sum_j b_j t [partial_j T_i(t b)-partial_i T_j(t b)] = d/dt [t T_i(t b)].
L'intégration donne Hpar b=S exactement. La contraction commute avec les changements indépendants de signe des u_i, conserve chaque caractère, et deg_x Hpar <= D-2 pour D>=2 (les termes u^chi B^alpha ont degré |chi|+2|alpha| ; dériver en B abaisse de 2 le degré pondéré). Pour n=1, S=0. Si D<2, tout cycle est nul. Le résultat ne présuppose pas de borne sur le degré syntaxique des portes.

## 2. Cas positif : peu de caractères

Si S a k composantes de parité non nulles connues, Hpar possède un circuit de taille poly(n,s,D,k). Énoncé de taille non uniforme ; pas d'algorithme de découverte du support. Les k caractères distincts sont linéairement indépendants comme fonctions sur {+1,-1}^n. Choisir k changements de signe donnant une matrice d'évaluation inversible. Inverser cette matrice sur K pour isoler simultanément les composantes de S à partir de k copies spécialisées du DAG. Pour k=0, sortie nulle.

Pour une composante chi, tilde S_i=S_i/u^chi est polynomial et égal à T_{i,chi}(b). Calculer par règles de dérivation de DAG les circuits rationnels V_ij=partial_{x_j}(tilde S_i)/u_j, égaux à partial_{B_j} T_{i,chi}(b). Les seuls dénominateurs variables sont des produits de u_i. Poser
 r_i(t)=1/2+(u_i/2) sqrt(1+4(t-1)b_i/u_i^2)
où la série formelle en t-1 de la racine a terme constant 1. Alors r_i(1)=x_i et b_i(r_i(t))=t b_i(x). Substituer dans V_ij, calculer les séries tronquées à D en t-1 par convolution et inversion de séries à terme constant inversible. La valeur de V_ij(r(t)) est exactement un polynôme en t de degré <=D, donc la troncature est suffisante. Utiliser integral_0^1 t(t-1)^r dt=(-1)^r/((r+1)(r+2)) et multiplier par u^chi.

Pour supprimer les divisions, calculer le circuit rationnel obtenu en série tronquée en epsilon en remplaçant x_i par 1+epsilon(x_i-1). Tous les u_i valent 1 à epsilon=0, de sorte que les inversions utilisées ont terme constant non nul. La sortie est un polynôme en epsilon de degré <=D ; évaluer la troncature à epsilon=1 donne exactement Hpar, avec circuit sans division. Les convolutions et toutes les copies sont de coût polynomial en n,s,D,k. Ce mécanisme évite l'expansion en monômes du circuit initial, mais le nombre de caractères peut être exponentiel.

## 3. Obstruction pour la contraction choisie : équivalence avec VP=VNP

Pour tout corps K fixé de caractéristique zéro, l'hypothèse suivante implique VP_K=VNP_K : Hpar a des circuits de taille polynomiale pour toute famille de cycles de taille et degré polynomiaux. Ceci reste vrai en restreignant l'hypothèse à des cycles de support deux possédant déjà un remplissage explicite polynomial. Réciproque : si VP_K=VNP_K, cette contraction a des circuits polynomiaux sur toute telle famille.

Réduction. Pour m>=1, prendre m^2 variables témoins z_ij et m^2 poids W_ij. Soit O(v)=sum_j v_j prod_{l!=j}(1-v_l). Poser
 P(z,W)=prod_lignes O(z_ligne) prod_colonnes O(z_colonne) prod_ij (1-z_ij+z_ij W_ij).
Sur le cube z, P est nul sauf sur les matrices de permutation, où P vaut le produit des poids correspondants. Soit P_m la partie homogène de degré m en W, calculable par interpolation de P(z,eta W) en eta (m^2+1 valeurs). Alors sum_{z booléen} P_m(z,W)=perm_m(W). Degré en z <=3m^2, circuit polynomial.

Inclure toutes les variables dans la suite booléenne : les z, deux variables p_ij,q_ij par poids, et deux autres variables distinguées x_1,x_2. Remplacer W_ij par b(p_ij)-b(q_ij). Les W sont invariants de parité et homogènes de degré un en B. Pour lambda scalaire, Q_lambda=P_m(1/2+lambda(z-1/2),W). Former S_1=b_2 Q_lambda, S_2=-b_1 Q_lambda, autres S_i=0. Un remplissage trivial a H_12=Q_lambda et les autres coefficients indépendants nuls. Taille et degré polynomiaux.

Développer P_m((1+U)/2,W)=sum_alpha c_alpha(W) U^alpha, avec chaque c_alpha homogène en W de degré m. Dans Hpar_12, les deux dérivées donnent deux fois la dilatation de Q_lambda, puis intégration pondérée t. Spécialiser tous les z à 1/2 : seules les parités paires subsistent ; U_z^{2 beta}=(1+4B_z)^beta devient (1-t)^{|beta|}. Comme W devient tW,
 Hpar_12|_{z=1/2}=sum_{k=0}^{floor(3m^2/2)} lambda^{2k} a_k sum_{|beta|=k} c_{2 beta}(W),
 a_k=2 integral_0^1 t^{m+1}(1-t)^k dt=2(m+1)! k!/(m+k+2)! != 0.
Interpoler en lambda^2 aux points lambda=0,...,floor(3m^2/2). Diviser les coefficients par les constantes a_k puis sommer : on obtient sum_beta c_{2 beta}(W)=2^{-m^2} perm_m(W), par moyenne des signes indépendants U_z=+/-1. Enfin spécialiser p_ij=y_ij+1, q_ij=y_ij : W=2y. La multiplication par 2^{m^2-m} donne perm_m(y). Toutes ces opérations sont polynomiales en nombre de portes. Si chaque famille de ces sorties Hpar_12 a taille polynomiale, le maximum sur les lambda sélectionnés a une borne polynomiale (sinon choisir un lambda maximisant par m donne une famille contradictoire). La complétude VNP du permanent en caractéristique zéro établit l'implication. Il ne s'agit pas d'une borne inconditionnelle sur Hpar, ni d'une borne sur les autres remplissages.

Réciproque (appartenance VNP). Pour une famille de S en VP de degré <=D polynomial, interpoler en les coordonnées centrées U à l'aide des polynômes univariés de Lagrange ell_a(U) pour a=0,...,D. Écrire S_i((1+U)/2)=sum_{a in [0,D]^n} S_i((1+a)/2) prod_j ell_{a_j}(U_j). Chacun des ell_a s'écrit E_a(B)+U O_a(B) explicitement, en séparant les puissances paires et impaires. Pour calculer la dilatation en B et une dérivée en B_j, remplacer dans le produit chaque facteur par E_a(tb)+U O_a(tb) et dans la position j par E'_a(tb)+U O'_a(tb). L'intégration pondérée est une combinaison linéaire fixe de O(nD+1) évaluations de t par interpolation de degré O(nD). Encoder les indices a_j par ceil(log2(D+1)) bits chacun ; exclure les codes invalides au moyen de leurs indicatrices. Choisir un facteur en sommant les D+1 possibilités, pondérées par les indicatrices des codes ; calculer S au point sélectionné avec le DAG initial. Le sommant a circuit et degré polynomiaux (utiliser le degré sémantique de S pour la composition). Cela est une somme VNP. Pour D=0 traiter directement le cycle nul. On peut produire chaque sortie puis les combiner en un seul polynôme à variables sélectrices. Sous VP=VNP la taille totale multi-sorties est polynomiale. QED écrit.

La difficulté démontrée est celle d'une contraction particulière, différente de la normalisation triangulaire des notes antérieures. L'équivariant Hpar peut être difficile même quand l'entrée admet une matrice H évidente. La seule exigence d'équivarience ne force pas Hpar ; la conjecture de remplissage compact arbitraire reste intacte.

## 4. Autre mécanisme essayé : transport radial direct dans x

Sur le domaine réel x_i>1/2, prendre r_i(t)=(1+sqrt(1+4t b_i(x)))/2 (branche positive), b_i(r_i(t))=t b_i(x). Le cycle différentié donne sum b_j(r) partial_{r_i} S_j=-(2r_i-1) S_i. Pour
 A_ij(r)=partial_{r_j}S_i/(2r_j-1)-partial_{r_i}S_j/(2r_i-1),
 on a d[t S_i(r(t))]/dt = t sum_j b_j(x) A_ij(r(t)).
La matrice Hrad=integral_0^1 t A(r(t)) dt remplit donc S analytiquement. Mais elle peut ne pas être algébrique.

Exemple : n=4, S_1=b_2 x_3 x_4, S_2=-b_1 x_3 x_4, autres composantes nulles. Hrad_12=2 integral t r_3(t)r_4(t)dt. Faire tendre x_4 vers 1/2 par valeurs supérieures et prendre x_3=z>1, a=4z(z-1)>0. La limite est
 (1/2) integral_0^1 t [1+sqrt(1+a t)+sqrt(1-t)+sqrt((1+a t)(1-t))]dt.
Les trois premiers termes sont algébriques en a ; le dernier est J(a)/2, avec
 c=(a-1)/(2a), R=(a+1)/(2a),
 J(a)=c^2/2+1/(3a)+sqrt(a) c R^2 arctan(sqrt(a)).
En complétant le carré (1+a t)(1-t)=a[R^2-(t-c)^2], une primitive en v=t-c est
 sqrt(a)[c(v sqrt(R^2-v^2)+R^2 arcsin(v/R))/2-(R^2-v^2)^(3/2)/3].
Aux bornes, pi/2+arcsin(c/R)=2 arctan(sqrt(a)), ce qui donne l'expression. Le coefficient de arctan n'est pas identiquement nul. arctan(sqrt(a)) n'est pas algébrique (monodromie logarithmique infinie de arctan en +/-i). Si Hrad_12 était algébrique, une relation polynomiale non nulle en x_3,x_4,Hrad_12, débarrassée de la puissance commune maximale de x_4-1/2, donnerait par continuité une relation non nulle à x_4=1/2. Contradiction, car a et z sont reliés algébriquement. La limite est bien continue par intégration de fonctions bornées sur [0,1]. Le problème est la contraction choisie : H_12=x_3 x_4 était déjà un remplissage polynomial.

## 5. Contrôles effectués

Python/SymPy, deux scripts temporaires ips_radial_check.py et ips_parity_homotopy_check.py ; scripts non ajoutés au dépôt. Premier essai de simplification symbolique trop coûteux, relancé avec développement exact. Résultats effectivement obtenus :
- 42 identités radiales différentiées sur des cycles construits ; 5 contrôles symboliques de primitive et valeurs aux bornes ;
- 10 600 évaluations entières sur matrices booléennes, 60 comparaisons au permanent du produit non homogénéisé (sur permutation il coïncide avec P_m) ;
- action de Hpar sur trois cycles aléatoires pour chacun de n=1,2,3,4, soit 30 identités de composantes ; contrôles de commutation avec des changements de signe ;
- réduction avec m=1,2,3 : 7 284 évaluations de signes (4+112+7168), 9 comparaisons d'intégration exacte et 3 comparaisons au permanent (3,-12,-8), interpolation rationnelle et extraction de la partie homogène. Toutes les assertions de ces exécutions ont passé. Les tests de la contraction ne constituent pas une vérification de complexité asymptotique. La construction de circuits rationnels à k caractères et la réciproque VNP sont des preuves écrites, non des expériences exhaustives. Lean et Lake absents : aucune compilation.

## 6. Portée

Le verrou en caractéristique zéro résiste à ces deux contractions. Le résultat positif pour support de parité polynomial, l'équivalence de complexité de Hpar sur cycles faciles et l'échec transcendant de Hrad délimitent précisément les mécanismes essayés. Ce ne sont ni une obstruction à tous les transports de syzygies ni une preuve de difficulté du premier certificat IPS. Aucune barrière de relativisation, preuves naturelles ou algébrisation n'a été franchie. Le prochain problème reste de construire ou réfuter un remplissage polynomial de taille sans imposer l'une de ces contractions, en exploitant directement le partage des portes, plutôt que d'augmenter les observations statiques.
