# 2026-12-23 — Transport non canonique entre alphabets finis et limite de la descente de corps

Statut : démonstrations écrites, tests exacts exécutés, nouveauté non établie, aucune compilation Lean. Pas de séparation P/NP ou de borne IPS générale. Le verrou de cette session est la possibilité de contourner le remplissage compact en caractéristique zéro en changeant d'alphabet ou de corps, plutôt que d'imposer une nouvelle jauge.

## 0. Audit cumulatif et sources

Mission relue dans la conversation. Branche research/p-vs-np vérifiée au commit 8a5a08f682963cdd7635c25fa8156e71c76b0fa8. Récupérés README.md, docs/complexity.md, lean/Complexity/README.md (62 déclarations), les quatre fichiers Lean complets DirectionObstruction, AdaptiveBranchCounterexample, TransferEncodingObstructions et SparseZeroCutoff, le diff cee50932184204f31f5347b1e4234f3611c56a98 et les neuf notes datées du journal (lecture ciblée de leurs résultats et limites, intégrale de la note second-order-koszul-gauge et des notes constructive-syzygy-transport et frobenius-syzygy-filling). Les notes datées constituent le journal; README.md dans le sous-dossier renvoie 404. DirectionObstruction : témoin cubique contre les tests comprimés; AdaptiveBranchCounterexample : échec du gel des branches; les autres contre-exemples ne sont pas des bornes générales. Ne pas répéter les jauges triangulaire, de parité ou différentielle : leur difficulté est déjà documentée.

Sources vérifiées et recherches ciblées :
- Grochow–Pitassi, FOCS 2014/JACM 2018, ECCC TR14-052, https://eccc.weizmann.ac.il/report/2014/052/ et https://arxiv.org/abs/1404.3820 : cosets de certificats et syzygies, lien entre IPS et complexité des circuits.
- Stacks Project, Koszul complex, https://stacks.math.columbia.edu/tag/0621 : construction classique du complexe et fonctorialité. L'exactitude abstraite ne contrôle pas les circuits.
- Hrubeš–Yehudayoff, Arithmetic Complexity in Ring Extensions, Theory of Computing 7 (2011), 119–129, https://theoryofcomputing.org/articles/v007a008/ : faible avantage des extensions de petite dimension et descente sur corps algébriquement clos. La simulation par coordonnées d'une extension finie de petite dimension est classique.
- Glynn, The permanent of a square matrix, European J. Combin. 31 (2010), 1887–1891, https://doi.org/10.1016/j.ejc.2010.01.010 : antériorité centrale de la formule de somme signée. Notre identité de trace est précisément une réalisation pondérée de ce calcul; ne pas en revendiquer l'invention.
- Valiant, Completeness Classes in Algebra, STOC 1979, https://doi.org/10.1145/800135.804419 : complétude VNP du permanent en caractéristique zéro.
- Forbes–Shpilka–Volk, STOC 2017, https://arxiv.org/abs/1701.05328 : preuves naturelles algébriques et hitting sets succincts.
- Recherches ECCC/arXiv sur la complexité des syzygies, les changements d'alphabets dans les preuves algébriques, la comparaison de complexes de Koszul, les extensions de corps et la trace du permanent. Aucun énoncé identique à la réduction de taille entre familles séparées d'alphabets ou à son application aux remplissages n'a été identifié dans cette recherche limitée. Les ingrédients algébriques sont classiques. Les résultats ci-dessous concernent la taille non uniforme des circuits sans division avec constantes arbitraires du corps, et non le coût en bits de ces constantes.

## 1. Conjecture testée

Soit K de caractéristique zéro. Pour une suite séparée f_i(x_i), on dit que la propriété de remplissage compact vaut si tout cycle f^T S=0 de taille de circuit s (et éventuellement de degré D polynomial) possède une matrice alternée H telle que H f=S, de taille poly(n,s,D,description des générateurs), sans contrainte de jauge. Pour la suite booléenne b_i=x_i^2-x_i, c'est le verrou des dernières notes.

Conjecture de contournement : un alphabet premier ou cyclotomique, ou des générateurs univariés séparés plus riches, pourraient rendre cette propriété strictement plus facile par leur structure arithmétique. Nous obtenons une équivalence de taille entre l'alphabet binaire et les alphabets séparés réduits scindés de taille polynomiale, avec réduction explicite des cycles ET de leurs remplissages arbitraires. Elle subsiste sur K pour un degré de scindement commun polynomial. En revanche une descente linéaire universelle depuis de grandes extensions peut elle-même coder le permanent. Ni l'équivalence ni cette dernière limite ne décident le remplissage binaire.

## 2. Lemme de comparaison constructif (sans jauge)

R=K[x_1,...,x_n], B=K[z_1,...,z_M]. Chaque f_i non nul est univarié en x_i. Partitionner les z en blocs disjoints I_i; la suite a_j(z_j) est séparée. Supposer des polynômes r_i(z_{I_i}), s_j(x_i) pour j dans I_i, et des matrices A (M x n), C (n x M) de support par bloc :
    f(r)=A^T a,  a(s)=C^T f,  rho_i=r_i(s),  rho_i-x_i divisible par f_i.
Les circuits de A,C,r,s et les quotients univariés (rho_i-x_i)/f_i sont supposés petits. En particulier rho_i ne dépend que de x_i. Alors C A(s) est diagonale. Son i-i vaut B_i=f_i(rho_i)/f_i, car f(rho)=A(s)^T C^T f et l'anneau est intègre.

Pour un cycle f^T S=0, poser T=A S(r). C'est un cycle a^T T=0. Si N est N'IMPORTE QUEL remplissage alterné de T, N a=T, on a
    C N(s) C^T f = diag(B_i) S(rho).
Aucun choix canonique de N, aucune contrainte sur les variables partagées.

Pour comparer le membre droit à S, utiliser les différences divisées calculables directement sur DAG. X^(i) remplace les i premières coordonnées par rho_j. Poser
    d_i F = [F(X^(i-1))-F(X^(i))]/f_i.
Les entrées x_i donnent (x_i-rho_i)/f_i, les autres entrées et constantes zéro; aux produits, d_i(UV)=U^- d_i V+V^+ d_i U. Coût constant par porte et par i, sans porte de division.

Pour i<j, poser J_ij=d_i S_j - B_i d_j S_i et J_ji=-J_ij, J_ii=0. La différence de l'identité f^T S=0 entre deux substitutions consécutives donne
    S_i^- - B_i S_i^+ + sum_{j<i} f_j B_j d_i S_j + sum_{j>i} f_j d_i S_j = 0.
Puis S_i^- - S_i=-sum_{j<i} f_j d_j S_i et S_i(rho)-S_i^+=-sum_{j>i} f_j d_j S_i. On obtient exactement
    J f = diag(B_i) S(rho)-S.
Donc le remplissage de retour est
    H = C N(s) C^T - J.
Il est alterné, H f=S. Le coût total est polynomial en la taille de S, N et des cartes; les sous-circuits de substitution et de multiplication matricielle sont partagés. La partie d_i réutilise le transport de la note constructive-syzygy-transport; l'étape nouvelle est la comparaison de deux suites différentes, avec remontée d'un remplissage arbitraire. Aucun développement en monômes du circuit S ou N. Le degré sémantique du résultat est polynomial si les degrés des entrées, des cartes et du remplissage N le sont. On ne déduit pas de borne en degré du seul coût en taille. QED écrit.

## 3. Equivalence pour les alphabets finis réduits séparés

Supposer f_i monique scindé à d_i racines distinctes dans K, d_i>=1. Prendre ell_i=ceil(log2 d_i) bits dans le bloc, a_j=z_j^2-z_j. Encoder injectivement les d_i racines par des mots de longueur ell_i. Définir r_i sur les 2^ell_i mots par la table de décodage (compléter arbitrairement sur les codes inutilisés), et réaliser la table par interpolation multiaffine : sum_{v in {0,1}^ell_i} root(v) prod_j [z_j si v_j=1, sinon 1-z_j]. La table a moins de 2d_i entrées (ou une pour d_i=1). Les s_j sont les polynômes d'interpolation de Lagrange qui, sur chaque racine de f_i, valent le bit correspondant du code. Leur degré est <d_i. Ainsi rho_i-x_i et a_j(s_j) s'annulent sur toutes les racines distinctes; les quotients par f_i sont univariés, de degré polynomial en d_i, calculables par division monique. Le cas d_i=1 utilise un bloc vide et r_i égal à l'unique racine.

Pour construire A, f_i(r_i(z)) est un circuit de taille poly(d_i) et degré <=d_i ell_i, nul sur les sommets de son bloc. Pour chaque coordonnée j du bloc, R_j P=(1-z_j)P|_{z_j=0}+z_j P|_{z_j=1}. Le reste après k étapes est la somme sur 2^k spécialisations de P multipliées par les indicatrices; au plus 2d_i spécialisations. La différence P-R_j P est divisible par a_j; on calcule son quotient sans division de variable, en extrayant les coefficients dans la seule variable z_j jusqu'au degré polynomial connu (convolution des tableaux sur DAG), puis division monique. Le dernier reste est nul par la nullité sur le bloc. La somme télescopique construit A avec coût polynomial en d_i; il n'y a pas d'énumération du produit global des alphabets.

Le lemme précédent donne donc : si le remplissage booléen est polynomial, celui de toute famille séparée scindée sans multiplicité, avec d_i bornés polynomialement, l'est aussi. La réduction n'impose aucune normalisation de la sortie.

Réciproquement, pour n copies d'un seul h scindé de degré q>=2 à racines distinctes, choisir deux racines u,v. Partir de f_i=x_i^2-x_i, a_i=h(z_i), s_i(x_i)=u+(v-u)x_i. Construire r_i(z_i) par interpolation sur les q racines, r_i(u)=0, r_i(v)=1, autres images dans {0,1}. Alors A et C sont diagonales, avec A_ii=[r_i^2-r_i]/h et C_ii=h(s_i)/(x_i^2-x_i), exacts. La composition est l'identité sur les deux racines de f_i. Le même lemme ramène tout cycle booléen au remplissage pour h avec surcharge polynomiale en q. Le même argument vaut avec h variant par coordonnée, si chaque h possède deux racines et les coûts sont uniformément polynomiaux.

Ainsi, pour tout h fixé réduit de degré au moins deux scindé sur K, la propriété non canonique pour n copies de h équivaut à celle pour les axiomes booléens. Pour un nombre polynomial d'extensions définitionnelles acycliques, passer aux coordonnées normalisées w_j=z_j-definition_j (automorphisme triangulaire à DAG partagé) : les générateurs d'extension sont linéaires et entrent comme blocs d'une seule racine. Cette assertion concerne les suites régulières ainsi normalisées, pas les listes arbitraires redondantes. La borne de degré éventuelle porte sur les coordonnées normalisées.

Une tentative de la même méthode avec f_i à racines multiples échoue de manière structurelle : au niveau des quotients, les deux cartes induiraient une rétraction dont la composition sur K[x_i]/(f_i) est l'identité. Le quotient d'un bloc booléen est réduit. Un anneau non réduit ne peut s'injecter dans un anneau réduit, car un nilpotent non nul serait envoyé sur zéro. On ne prétend donc pas couvrir les schémas non réduits. QED écrit.

## 4. Extensions de petite dimension : descente sans sélection canonique

Soit L/K fini de degré e, avec une base contenant 1. Un DAG sur L peut être simulé sur K en maintenant les e coordonnées de chaque porte. Les additions sont coordonnées; une multiplication utilise les constantes de structure, O(e^3) opérations par porte suffit. Si S et f sont sur K et H f=S sur L, appliquer la coordonnée de 1 à H donne une matrice alternée sur K qui remplit S, puisque l'équation est K-linéaire en H. Plus généralement toute application K-linéaire ell:L->K telle que ell(1)=1 convient algébriquement. Inversement, si la propriété de remplissage d'une suite f sur K est disponible, un cycle S sur L se décompose en e cycles sur K, qu'on remplit indépendamment puis recombine. Le coût est polynomial en e et les tailles. Ce passage de petite dimension est classique.

Combiner avec §3 : sur K, tout h fixé de degré >=2 et séparable, même irréductible, est équivalent au cas booléen, par passage à son corps de décomposition fixe puis descente dans les deux sens. Pour des familles de générateurs de degré polynomial possédant un corps de scindement COMMUN de degré polynomial, même réduction. Exemple sur Q : h=x^q-1, q>=2 polynomial, corps commun Q(zeta_q) de degré phi(q)<=q; les propriétés équivalent uniformément si les bornes sur les familles sont uniformes. En particulier, choisir un alphabet de cardinal premier et des racines de l'unité ne rend pas le problème du remplissage arbitraire plus facile à surcharge polynomiale près. On n'a pas transféré Frobenius de caractéristique positive à zéro.

## 5. Conjecture de descente universelle depuis de grandes extensions : obstruction explicite

Pour Q, prendre des premiers rationnels distincts p_1,...,p_m, alpha_j=sqrt(p_j), L_m=Q(alpha_1,...,alpha_m). Les classes carrées sont indépendantes (valuations des premiers), donc [L_m:Q]=2^m; le groupe de Galois change indépendamment les signes. Pour le trace normalisée tau(a)=Tr(a)/2^m, poser
    P_m(W) = (prod_j alpha_j) prod_{i=1}^m (sum_{j=1}^m W_ij alpha_j).
C'est un circuit de taille O(m^2) sur L_m, utilisant explicitement les alpha_j seulement et de degré polynomial, aussi dans ces constantes considérées comme indéterminées. Dans un terme de développement, c_j compte les choix de colonne j, et la puissance de alpha_j est 1+c_j. La trace annule tout terme avec puissance impaire. Pour survivre, tous les c_j doivent être impairs donc >=1; leur somme m impose c_j=1 pour chacun. Les termes survivants sont les permutations, tous pondérés par prod_j p_j. Donc
    tau(P_m)= (prod_j p_j) perm_m(W).
C'est une réalisation par trace de la formule signée classique de Glynn, pas une nouvelle formule du permanent. Si toutes les projections par trace de circuits de taille/degré polynomiaux explicitement présentés sur ces radicaux possèdent de petits circuits sur Q, VP_Q=VNP_Q.

Réciproque pour le modèle EXPLICITE : soit F(X,U) une famille VP_Q de degré polynomial D, U_j formels; considérer tau(F(X,alpha)). Interpoler les seules variables U_j à la grille {0,...,D}, avec polynômes de Lagrange univariés ell_a(U). La trace factorise sur les produits de polynômes univariés en alpha_j, par indépendance des signes. On obtient
    tau(F(X,alpha)) = sum_{a in {0,...,D}^m} F(X,a) prod_j t_{j,a_j},
    t_{j,k} = [ell_k(alpha_j)+ell_k(-alpha_j)]/2 in Q.
Les t sont des constantes rationnelles. Encoder chaque a_j en ceil(log2(D+1)) bits, choisir a_j et t_{j,a_j} par indicatrices de codes, annuler les codes invalides. Le sommant est un circuit de taille et degré polynomiaux : une seule composition de F avec les indices codés, produit des constantes sélectionnées, et indicatrices de validité. Pour D=0 traiter directement. C'est une représentation VNP_Q. Sous VP_Q=VNP_Q, la trace de toute famille explicitement présentée comme ci-dessus possède des circuits polynomiaux sur Q. L'équivalence ne concerne PAS les constantes arbitraires de L_m sans description compacte en alpha; ni les circuits de degré exponentiel en ces paramètres formels.

## 6. Le résultat s'applique à la descente de remplissages, non seulement de polynômes

Fixer les trois premiers générateurs g_i=x_i^2-x_i (ajouter si souhaité tous les axiomes booléens des paramètres W). Considérer le cycle facile S=(g_2,-g_1,0,...), rempli par H0_12=1 et autres entrées supérieures zéro. La matrice alternée Z de trois indices, Z_12=g_3, Z_13=-g_2, Z_23=g_1, satisfait Zg=0. Alors
    H_L = H0 + P_m(W) Z
est un remplissage compact SUR L_m du même cycle rationnel trivial. La projection tau, coefficient par coefficient, est un remplissage sur Q, mais sa composante 12 vaut 1+g_3 (prod_j p_j) perm_m(W). Spécialiser x_3=2, soustraire 1, diviser par la constante 2 prod_j p_j : on extrait le permanent. Ainsi la descente par trace de tous les représentants compacts implique VP_Q=VNP_Q même sur une famille possédant un remplissage trivial. Il ne s'agit pas d'une borne sur le plus petit représentant.

Renforcement : le choix d'une autre projection LINEAIRE FIXEE a priori ne contourne pas cette implication dans le modèle à constantes arbitraires du corps étendu. Soit ell_m:L_m->Q une application Q-linéaire avec ell_m(1)=1, choisie indépendamment du remplissage. Par non-dégénérescence de l'accouplement de trace, il existe beta_m non nul tel que ell_m(a)=tau(beta_m a). Prendre theta_m=beta_m^(-1), une constante autorisée dans le modèle. Alors ell_m(theta_m P_m)=tau(P_m). Remplacer P_m par theta_m P_m dans H_L. La même réduction vaut pour chaque famille de projections fixes, même non uniformes. Elle ne s'applique pas à une projection choisie adaptativement après inspection de H_L, ni à un autre procédé non linéaire, et theta_m n'est pas affirmé de description compacte dans les radicaux. Le cas de la trace elle-même utilise exclusivement les radicaux explicités et des constantes rationnelles. QED écrit.

## 7. Contrôles exacts exécutés

Python 3, SymPy et fractions rationnelles; seed 20261223, script temporaire /tmp/ips_alphabet_descent.py (non ajouté au dépôt). Les tests de transport utilisent des remplissages connus afin de vérifier les formules sans supposer un solveur général.
- 4 tests directs (alphabets de 1 à 4 racines, blocs vides inclus), 2 tests inverses (du binaire vers alphabets de 2 à 4 racines); 30 quotients de blocs vérifiés par division polynomiale exacte.
- 99 comparaisons symboliques de composantes, incluant la comparaison des générateurs, l'identité du remplissage intermédiaire, J f et la diagonalité de C A(s). Ajout d'une frontière de degré extérieur 3 non nulle au remplissage intermédiaire lorsque trois générateurs existent.
- 120 comparaisons de composantes de retour sur points entiers (incluant des racines), matrice finale alternée à chaque point. Le premier lancement a signalé un défaut de dimension SymPy du vecteur vide (0x0 au lieu de 0x1); corrigé puis script complet réussi.
- Trace : arithmétique exacte des multiquadratiques en masques, alpha_A alpha_B = (prod_{j in A intersect B}p_j) alpha_{A triangle B}. 70 matrices aléatoires entières de dimension 1..7 comparées au permanent par permutations; 2 comparaisons symboliques intégrales (m=2,3). 70 contrôles supplémentaires de la projection ell(a)=tau((1+alpha_1)a) avec theta=(1-alpha_1)/(1-p_1). Toutes les assertions du lancement corrigé ont réussi.
- lean et lake absents (command -v), aucune compilation. Ces contrôles ne sont pas des preuves asymptotiques et ne testent pas la conjecture générale de taille.

## 8. Portée et verrou restant

Résultat de transport : équivalence du remplissage non canonique binaire avec celui d'alphabets finis séparés réduits sous les hypothèses de taille/scindement. Les structures cyclotomiques ou les alphabets de cardinal premier ne fournissent pas, à eux seuls, un raccourci de ce type. La descente linéaire de TOUS les remplissages depuis une extension exponentielle est un problème au moins aussi difficile que VP=VNP; pour la trace des circuits explicitement présentés, équivalence. La réduction n'est pas une nouvelle jauge de Koszul et ne borne pas les remplissages arbitraires, mais interdit d'inférer leur compacité sur K à partir d'une opération universelle de descente de représentants compacts sur de grands corps. Elle n'interdit pas de construire directement un représentant sur K, ni une descente adaptative/non linéaire qui l'exploiterait. Les cas non réduits et les familles non scindées à extension commune de grande dimension ne sont pas couverts par l'équivalence positive.

Aucune des barrières de relativisation, preuves naturelles ou algébrisation n'est franchie : on travaille avec des identités polynomiales explicites, sans séparation de circuits ni propriété utile nécessaire à tous les certificats; la difficulté de la trace n'est pas une borne IPS. Le verrou exact restant est un remplissage compact de la seule suite régulière booléenne en caractéristique zéro qui n'exige ni une projection VNP-difficile, ni une extension de grande dimension. Si l'on poursuit par extension de corps, il faut une méthode de descente dépendant réellement du cycle et évitant l'obligation de reproduire les coefficients projetés du représentant fourni. Ne pas répéter les jauges ou la formule de Glynn en les renommant.
