# 25 décembre 2026 — Lift invariant explicite par marche d'expanseur ancrée

Statut : preuve mathématique écrite d'un sous-lemme de réhébergement, utilisant le théorème spectral classique de Gabber–Galil ; tests entiers exécutés ; originalité non établie ; aucune compilation Lean. Pas de nouvelle borne de circuits, IPS ou EF. Prose originale CC BY 4.0, script Apache-2.0 selon LICENSING.md.

## 0. Périmètre et audit

Mission relue dans la consigne. Tête initiale de research/p-vs-np : 42736f5d0e84983d1f0edd2e325b00d82a417195. Arbre du journal recensé, notes polynomial-shift-congestion et recursive-weighted-rehosting relues intégralement, rank-branching et documentation Complexity consultées. Pas de relecture exhaustive du journal. Commit historique cee50932184204f31f5347b1e4234f3611c56a98 retrouvé, son fichier rank-branching relu. Quatre sources Lean intégralement relues (DirectionObstruction, AdaptiveBranchCounterexample, TransferEncodingObstructions, SparseZeroCutoff). Ces modules ne démontrent pas le nouveau résultat. LICENSING.md consulté.

Claude : https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits ; licence MIT ou CC0 1.0, confirmée dans README racine. Sept sources TeX récupérées (diagonal, crossing, saving, invariant, halving, conversion, context), inspection ciblée des énoncés, coûts et articulation ; quatre modules Lean prioritaires récupérés (Main, DataMovement, Predictors, Language). Main compose no_cheap_data_movement, signed_predictor_bound, quantum_predictor_bound, guessing_is_hard, lookupParity_is_hard et superlinear_bound. DataMovement importe Diagonalization et Halving.ManyStages ; conversion exige le coût des tables locales, pas uniquement la conservation de la valeur. Le README Lean annonce Lean 4.34.1 et les trois axiomes propext, Classical.choice, Quot.sound ; il avertit que les lemmes TeX ne correspondent pas tous exactement aux lemmes Lean. Audit transitif non effectué. PDF blob c9a23a3045a8b77f737150d491e11475c74202ab, deux URL raw échouent à l'ouverture web ; pas d'inspection PDF. Aucun lean, lake ou elan trouvé par command -v ; aucun build ni #print axioms exécuté. L'annonce du README n'est pas une vérification indépendante.

## 1. Question unique : supprimer l'aléa des translations, avec le budget de lignes inchangé

Reprendre la condition (*) de la section 3 de recursive-weighted-rehosting et la section 5 de polynomial-shift-congestion. G=F2^k, Q=2^k, n>=2Q, F=2^i, L<=Fn, d=i+4. On cherche gamma_j(u) dans G, calculables par requête en poly(i,k,log n), telles que pour tous R_j non vides, r=max_j |R_j|<Q/4,

    X(R) = #{(u,a): a+gamma_j(u) appartient à R_j pour tout j} < n r. (*)

Il ne s'agit pas de compter les mots distincts : chaque ligne compte avec sa multiplicité. La condition est suffisante pour le pelage pondéré de la note précédente. Nous conservons A=(16t+1)t(i+4)^2, les d copies disjointes du graphe de ligne et les budgets de capacité. Nous ne construisons pas ici ces graphes de ligne uniformément.

Résultat : (*) admet une construction déterministe fortement explicite dans le régime

    n >= max(2Q, Q * 2^((b-1)i)),     b=27+(k mod 2).

Elle satisfait même X(R)<nr/2. Le paramètre n est le nombre cible de lignes de base, non la longueur N de l'entrée du langage. Le nombre de lignes initial ne doit pas être augmenté : L<=Fn reste inchangé. Pour k<=2 aucun rectangle non vide de cette taille n'existe, donc translations nulles suffisent sans restriction supplémentaire. L'exponentielle en i dans la condition sur n reste un verrou, mais contrairement aux lifts de pentes polynomiales courtes le procédé est uniforme dans ce régime, pour des alphabets arbitrairement grands.

## 2. Lemme spectral pour listes variables

Soit P une matrice stochastique symétrique sur Q points, stationnaire uniforme, telle que ||P-J||_{2->2}<=rho<1, où J est la projection sur les constantes, avec produit scalaire normalisé par 1/Q. Soient A,B de densité au plus mu. Pour f,g unitaires, supportés respectivement sur A et B, poser x=|E f|, y=|E g|. Par Cauchy-Schwarz, x²,y²<=mu. Décomposer dans les constantes et leur orthogonal :

    |<f,Pg>| <= xy+rho sqrt(1-x²)sqrt(1-y²)
              <= sqrt(rho+(1-rho)x²) sqrt(rho+(1-rho)y²)
              <= rho+(1-rho)mu.

La deuxième inégalité est Cauchy-Schwarz dans R². Donc ||Pi_A P Pi_B||<=rho+(1-rho)mu, sans supposer que P est positive semi-définie. Pour une marche stationnaire Y_0,...,Y_i et des listes A_0,...,A_i de densité <=mu, le produit des projections et de P, avec les deux vecteurs extrêmes 1_{A_0}, 1_{A_i}, donne

    Pr[forall h, Y_h in A_h] <= mu [rho+(1-rho)mu]^i.

Pour i=0, lire simplement la densité de A_0. Le lemme vaut pour des listes différentes et arbitraires, pas seulement la répétition d'un même ensemble. Aucun calcul de valeurs propres dans les tests n'est utilisé pour établir ce lemme.

## 3. Construction explicite et preuve de (*)

Pour k pair, identifier les k bits à deux entiers modulo m=2^(k/2). Employer le graphe de Margulis–Gabber–Galil à 8 voisins, multiarêtes permises : remplacer x par x +/- (2y+c) ou y par y +/- (2x+c), c=0,1. Son opérateur normalisé P_0 satisfait ||P_0-J||<=5 sqrt(2)/8 (théorème classique ; voir Hoory-Linial-Wigderson, Expander Graphs and their Applications, §8.1 et formalisation Isabelle AFP Expander_Graphs_MGG). Une transition macro effectue 9 pas, avec 27 bits de choix. La norme sur l'orthogonal des constantes est alors au plus rho=(25/32)^(9/2)<1/3, comme le certifie l'inégalité entière 9*25^9<32^9.

Pour k impair, employer la même marche sur les k-1 premiers bits, et rafraîchir le dernier bit par un bit uniforme indépendant à chaque transition macro. Le produit tensoriel avec la projection uniforme sur ce bit a la même borne spectrale. Une transition macro est décrite par b=27+(k mod 2) bits, et se calcule en temps polynomial en k. Ce graphe n'est PAS supposé invariant par addition XOR : il ne sert qu'à produire des décalages de lignes.

Une graine de k+bi bits représente exactement un point initial uniforme Y_0 et i transitions macro ; nombre de graines S=Q*2^(bi). Énumérer cycliquement les graines par u mod S, pour u=0,...,L-1. La liste de d décalages de la ligne est

    (0, Y_0, Y_1, ..., Y_i, 0, 0).

Les deux dernières copies sont conservées dans le graphe de ligne ; elles ne servent pas à la majoration de la probabilité. Le premier zéro est l'ancre.

Pour un rectangle fixé, seuls les a dans R_1 peuvent contribuer : au plus r valeurs. Pour chacun de ces a, les listes de la marche sont A_h=R_(h+2)+a, de densité <=mu=r/Q<1/4. Les deux autres listes ne peuvent qu'éliminer des graines. Le lemme spectral donne

    Pr_graine[succès pour a] <= mu (rho+(1-rho)mu)^i
                             < 2^(-i-2).

En effet rho<1/3 implique rho+(1-rho)/4<1/2. En sommant sur a, le nombre X_S de couples pour un cycle complet de graines est strictement inférieur à S r / (4F). Pour L=Fn et S<=Fn (exactement la condition quantitative du théorème), chaque graine apparaît au plus ceil(Fn/S)<=2Fn/S fois. Donc

    X(R) <= ceil(Fn/S) X_S < (nr)/2.

Pour L<Fn, restreindre le générateur du cas saturé aux premières L lignes. Le nombre X ne croît pas. Si L=0, X=0 trivialement. Aucun entier de taille S n'est matérialisé : extraction de la graine par masque binaire, puis i transitions, en poly(i,k,log n). Équivariance du lift : l'arête de ligne u au site a aboutit au site a+gamma_j(u) ; ajouter h à a ajoute h à la destination. Le walk lui-même ne doit pas commuter à l'addition de G.

Conséquence : la preuve de pelage pondéré de recursive-weighted-rehosting §3 s'applique sans modification aux translations ainsi choisies. Les paramètres du graphe de ligne, le budget de capacité et la somme signée sont inchangés. Pour chaque voisin de base u dans la liste inverse d'un hôte (v,z), la source relevée est (u,z+gamma_j(u)); coût additionnel polynomial par voisin. La génération explicite des graphes de ligne et de leurs listes inverses n'est pas démontrée. Pour toutes les couches de la récurrence où i_j<=i, le régime sur n ci-dessus suffit à réutiliser cette construction. Pas d'affirmation que les paramètres de halving vérifient ce régime uniformément.

Le gain essentiel de l'ancrage : on n'a pas besoin de tromper un rectangle avec une erreur additive 1/(FQ). En général, tout générateur pour les d-1 autres coordonnées avec erreur additive <=1/(8F) donne, en conditionnant sur l'ancre, X_S <= S r ((r/Q)^(d-1)+1/(8F)). Après répétition (S<=Fn) ceci reste <nr (d=i+4). Ceci réduit la précision requise à O(i) bits indépendamment de k, et fournit une condition concrète pour un PRG meilleur que la marche choisie. Ce transfert est une preuve, pas l'affirmation que le budget de graine optimal est connu.

## 4. Tentative distincte réfutée : marche de Cayley par petits ensembles d'incréments XOR

Une alternative moins coûteuse serait de construire directement gamma_1=0 et gamma_(j+1)=gamma_j+e_j(u) avec e_j(u) dans E_j, où E_j est un petit ensemble fixe d'incréments de G (les choix de u peuvent être arbitrairement corrélés). Prendre un c_j dans chaque E_j et H=span de l'union des E_j+c_j. Alors tous les gamma_j(u) appartiennent à C_j+H, C_j=somme des c_l pour l<j.

Si dim H<=k-ell, choisir H' contenant H de codimension ell>=3. Poser R_j=C_j+H'. Pour chaque ligne u, chaque a dans H' donne un succès, donc X(R)=L r, r=Q/2^ell (et le premier zéro impose a dans H'). Au cas saturé L=Fn, (*) échoue pour tout i>=0. Il s'agit d'une obstruction de congestion, pas d'une borne de rang statique. Elle exclut les marches dont les incréments restent dans un même petit sous-espace affine, même si leurs choix sont adaptatifs et même si le graphe de ligne est arbitraire.

Congestion effective pour le modèle de la note précédente : si 2^ell>=16A et F>16A, activer 16An+1 lignes, et les r sites ci-dessus dans chacune, de poids M. La charge totale est (16An+1)rM<=2nQM. Toutes les destinations sont dans les R_j, donc au plus Anr hôtes accessibles, chacun de capacité <=16M. La demande dépasse de rM leur capacité totale. La somme des sélections admissibles est vide, égale à 0 au lieu de 1. Les hypothèses sont réalisables en prenant k>=ell+dim H ; si les E_j sont un même ensemble fixe de D incréments, dim H<=D-1. L'argument ne réfute pas les marches non-Cayley de la section 3 ni toutes les marches de Cayley avec support suffisamment grand. Il ne prétend pas réaliser tous les poids abstraits par des réseaux particuliers.

## 5. Tests exécutés

tests/claude_anchored_expander_lift_test.py, Python standard library, graine 20261225. SHA256 553e8b0652a7660c551fe7a882134910edbefd05d9c5ce16a8b25f5c213e18ac ; blob Git b5aecf470dde6a6eb386ea5071199ca5c2019e5d ; commit ca1563b90d834cca2599ba07d55bac9ac1e6c62e, contenu relu et blob identique au script exécuté.

Sortie du lancement :
- rectangles, nonzero: (1300, 673)
- rounding, nonzero: (240, 240)
- Cayley paths, (active, capacity): (256, (8196, 8192))

Les 1300 tests utilisent les matrices de comptage entières des 9 pas MGG pour k=3..6 et i=0,1,2,4,8 ; symétrie, sommes de lignes, parité impaire et comptes exacts par programmation dynamique. 673 comptes non nuls. Les 240 tests de répétition et d'arrondi utilisent un petit échantillonneur indépendant, pas l'énumération d'une marche MGG de degré 2^27. Les 256 chemins Cayley sont exhaustifs sur un sous-espace de dimension 2 ; le déficit de 4 est un exemple miniature avec A=1. Aucune assertion échouée au lancement. Les tests ne certifient pas le théorème spectral pour tous k, ni les paramètres de halving, ni une compilation Lean.

## 6. Verrou restant et antériorités

La conjecture d'uniformisation demeure ouverte pour n proche de 2Q. Un générateur ancré suffisant devrait avoir k+i+1 bits de graine au plus dans le cas n=2Q, avec comptage de rectangles strictement inférieur à n r (ou une autre preuve directe de pelage). La construction actuelle utilise k+bi bits, soit un excès de (b-1)i-1 bits dans ce cas. Réduire ce coût sans perdre la symétrie du lift et sans augmenter le nombre de lignes est le prochain verrou. L'ancrage fournit une nouvelle réduction de paramètres mais ne résout pas la génération des graphes de ligne. Aucune amplification de borne en N, aucune réduction supplémentaire des croisements ou du degré dans saving. context.tex donne une borne supérieure O(N log N) pour le langage de permutation : dépasser le quasi-linéaire impose une autre cible.

Antériorités : Gabber–Galil, Explicit constructions of linear-sized superconcentrators, JCSS 1981 ; Hoory–Linial–Wigderson, Expander Graphs and their Applications, §8.1 ; https://isa-afp.org/browser_info/current/AFP/Expander_Graphs/Expander_Graphs_MGG.html (formalisation indépendante du théorème spectral, non exécutée ici). Gopalan–Meka–Reingold–Trevisan–Vadhan, Better Pseudorandom Generators from Milder Pseudorandom Restrictions, FOCS 2012, ECCC TR12-123, arXiv:1210.0049 ; Gopalan–Meka–Reingold–Zuckerman, Pseudorandom Generators for Combinatorial Shapes, STOC 2011, ECCC TR10-176 ; Lee, Fourier bounds and pseudorandom generators for product tests, ECCC TR19-017 ; CCC 2025, Pseudorandom Bits for Non-Commutative Programs, DOI 10.4230/LIPIcs.CCC.2025.9 (block-products, autre cadre). Ces résultats motivent la réduction mais leurs garanties asymptotiques de graine ne donnent pas automatiquement k+i+1. Les marches d'expanseurs et leurs estimations spectrales sont classiques ; aucune priorité scientifique sur l'ancrage appliqué au lift n'est revendiquée. Recherche ciblée, pas de revue exhaustive des actes.

Gajesh : réessai direct de 6cec711c03c2c0ed2acd857c193e5049b9487b74 dans Gajesh2007/math et Gajesh2007/superlinear-circuit-bounds, erreur HTTP 422 dans les deux cas. Recherches UUID 71949bec-ddc8-4933-96ca-42263a7ed15f, zero remainder, lane projection sans source exacte. Version distincte https://github.com/Gajesh2007/superlinear-circuit-bounds/blob/3380d1789ba4c56e32ae504e7971a57f5ae09e7e/papers/paper2_elementary_p_lower_bound.tex, introduction relue et licence MIT vérifiée. Le manuscrit annonce un langage total dans P déterministe (macro PP=mathsf P, non la classe probabiliste PP), modèle B2, n(log2 n)^sigma0 pour tout n assez grand, CAR, réseaux exacts F2, lane packing. Aucun Lean de la soumission exacte retrouvé ; l'arbre de la version distincte a été examiné lors des sessions précédentes, pas réexaminé intégralement ici. La borne demandée n sqrt(log2 n)/5 et la capture Valid ne sont pas adoptées. Claude emploie des sommes signées réelles/dyadiques, approximation modulo 1 et prédicteurs, et couvre des circuits quantiques d'arité fixe. Notre résultat ne dépend d'aucune de ces bornes revendiquées.

Barrières : Baker–Gill–Solovay 1975 DOI 10.1137/0204037, Razborov–Rudich ECCC TR94-010, Aaronson–Wigderson ECCC TR08-005. La construction ne définit pas une propriété naturelle de tables de vérité, ne démontre ni non-relativisation ni non-algébrisation ; son pelage concerne un graphe de dépendance borné, pas des portes oracle ou des extensions IPS/EF arbitraires. Aucun franchissement démontré. Une borne superlinéaire, même validée pour P, n'est pas une séparation P/NP. Ne pas ajouter au catalogue de preuves Lean vérifiées.
