# 26 décembre 2026 — Contraction apolaire quadratique à deux sources : connexion différentielle exacte

Statut : preuve écrite, non compilée en Lean ; tests exacts séparés ; nouveauté scientifique non établie. Suite de d9ed8df35a6fd668d94bc01611c52371b48698bc. Prose originale CC BY 4.0, selon LICENSING.md. Une difficulté : dépasser la contraction binaire sans matérialiser les coefficients ternaires centraux. Aucun nouveau minorant décisionnel.

## 1. Théorème (preuve écrite)

Fixer d>=3, deux matrices symétriques rationnelles A,B de taille d et deux vecteurs rationnels u,v. Poser q_A(z)=z^T A z, q_B(z)=z^T B z, ell_u(z)=u^T z, ell_v(z)=v^T z. Pour N,m,a,b entiers non négatifs indépendants <=L, calculer exactement la contraction apolaire

C=<q_A^N, q_B^m ell_u^a ell_v^b> = sum_alpha alpha! p_alpha q_alpha.

Si 2N != 2m+a+b, C=0 par homogénéité. Sinon k=(a+b)/2 et N=m+k. Hypothèses du chart régulier :
u^T A u !=0, v^T A v !=0, (u^T A u)(v^T A v)-(u^T A v)^2 !=0.
On n'exige PAS que u^T A v soit non nul, ni que A ou B soit inversible ou positive, ni que A et B commutent. Il existe des circuits booléens déterministes uniformément constructibles en temps polynomial en L, de taille soft-O(L+1), qui calculent C exactement (rationnel représenté par un couple entier, ou entier après multiplication par un dénominateur commun explicite). Les constantes dépendent du catalogue fixé et de d, non des multiplicités. Il ne s'agit pas d'une borne en la longueur binaire log L. Les signes et les annulations sont conservés. Le théorème n'utilise pas les affirmations générales de descente bivariée des notes antérieures.

### 1.1 Réduction gaussienne formelle

Pour un polynôme F, définir E_A F=(exp(q_A(partial)) F)(0). La somme d'opérateurs est finie sur chaque polynôme. Pour F homogène de degré 2N, E_A F = <q_A^N,F>/N!. Pour A réelle définie positive, E_A est l'espérance gaussienne centrée de covariance 2A : égalité des fonctions génératrices des moments par exp(q_A(partial)) exp(l^T z)|0=exp(l^T A l). Pour t,s,r formels,

E_A exp(t q_B+s ell_u+r ell_v) =
 D(t)^(-1/2) exp(s^2 u^T R(t)u+2sr u^T R(t)v+r^2 v^T R(t)v),

D(t)=det(I-4tAB), R(t)=(I-4tAB)^(-1)A.

Preuve pour A positive : compléter le carré dans l'intégrale gaussienne, t,s,r réels près de zéro ; covariance modifiée 2R et facteur de normalisation D^(-1/2). Chaque coefficient formel de l'identité est polynomial en les entrées de A,B,u,v (D(0)=1, série binomiale et inverse géométrique), donc l'égalité se prolonge à toutes matrices symétriques rationnelles, y compris singulières ou indéfinies. Pas d'hypothèse analytique en dehors de cette preuve de l'identité polynomiale. R est symétrique par série géométrique.

Poser c0=v^T Rv, c1=2u^T Rv, c2=u^T Ru. Avec f(c0,c1,c2)=[y^a](c0+c1 y+c2 y^2)^k, extraction des sources s^a r^b donne

C = N! m! a! b!/k! * [t^m] (D(t)^(-1/2) f(c0(t),c1(t),c2(t))).

Ceci utilise la formule classique de moments gaussiens de formes quadratiques et linéaires, pas une nouvelle identité. Le point nouveau dans la recherche est de compresser la dépendance en a,b ET m par une connexion uniforme de dimension deux, et non de calculer la somme sur les indices de Wick.

### 1.2 Connexion sans racines et sans somme sur les sources

Noter f_i=partial_{c_i} f, g=f_1. Homogénéité ordinaire et homogénéité pondérée :

c0 f_0+c1 f_1+c2 f_2=k f,
c1 f_1+2c2 f_2=a f.

Ainsi c0 f_0=(k-a/2)f-c1 g/2, c2 f_2=(a/2)f-c1 g/2.
Différentiation directe du polynôme à puissance k donne f_11=f_02 (les deux dérivées insèrent y^2). En composant les opérateurs c0 partial_0 et c2 partial_2, qui commutent entre eux et avec c1 partial_1, on obtient

(4c0c2-c1^2) f_11 = a(2k-a) f +(1-2k)c1 g.

Ce calcul reste valable pour k=0,1. Poser p=c0'/c0, q=c2'/c2, eta=c1'-c1(p+q)/2, Delta=4c0c2-c1^2, delta=-D'/(2D). Les primes sont dérivées en t. La règle de chaîne, puis la dérivation en c1 des deux relations d'Euler, donnent

f' = ((k-a/2)p+(a/2)q) f + eta g,
g' = ((k-(a+1)/2)p+((a-1)/2)q) g + eta f_11.

Par conséquent V=D^(-1/2)(f,g)^T satisfait le système rationnel V'=M V avec

M00=delta+(k-a/2)p+(a/2)q,
M01=eta,
M10=a(2k-a)eta/Delta,
M11=delta+(k-(a+1)/2)p+((a-1)/2)q+(1-2k)c1 eta/Delta.

Les six fonctions rationnelles p,q,eta,eta/Delta,c1 eta/Delta,delta appartiennent à un catalogue fixé. Leurs dénominateurs sont non nuls en zéro par les hypothèses, MEME si c1(0)=0. Multiplier par leur dénominateur commun polynomial H(t) fixé, H(0)!=0, pour obtenir H V'=J V, J polynomial de degré borné, ses coefficients étant des polynômes de degré <=2 en a,k à coefficients rationnels fixes. Aucun dénominateur ne dépend de f ni de ses annulations. On n'a besoin ni de scinder des polynômes ni de diagonaliser A,B.

### 1.3 Graines, récurrence, coût en portes

V(0)=( [y^a]Q0^k, k [y^(a-1)]Q0^(k-1) ) où Q0=c0(0)+c1(0)y+c2(0)y^2. Pour k=0 la deuxième coordonnée est 0, et les coefficients hors support valent 0. Si F_n=[y^n]Q0^k, la dérivée logarithmique donne
c0(0)(n+1)F_(n+1)=c1(0)(k-n)F_n+c2(0)(2k-n+1)F_(n-1),
F_(-1)=0, F_0=c0(0)^k.
Même calcul pour l'exposant k-1. Les graines sont calculables par produits matriciels équilibrés en soft-O(L+1), y compris si c1(0)=0. Aucune division par un coefficient de F.

Pour V_n=[t^n]V, V_n=0 pour n<0 :
H_0(n+1)V_(n+1)=sum_{j>=0}J_j V_(n-j) - sum_{j>=1}H_j (n-j+1) V_(n-j+1).
Les sommes sont de longueur fixe. H_0!=0, donc aucune singularité entière à contourner. L'état compagnon a dimension fixe (la dimension deux du système différentiel n'est pas la taille de l'état compagnon). Chaque matrice de transition pour n<=m a des entrées rationnelles de O(log(L+2)) bits.

Construire O(L) matrices et les multiplier par arbre équilibré après mise au dénominateur commun de chacune. Pour un bloc de h matrices, numérateurs et dénominateurs ont O(h log(L+2)) bits (dimension fixe, addition de seulement un nombre fixe de produits). Par niveau, longueur totale O(L log(L+2)), O(log L) niveaux, donc soft-O(L+1) avec multiplication entière quasi linéaire en taille de circuits de fan-in borné. Les graines et factorielles finales se calculent aussi par produits équilibrés. Si une représentation avec dénominateur explicite des polynômes initiaux est voulue, calculer le produit de leurs dénominateurs fixes élevés aux exposants et faire la division entière exacte après mise à l'échelle ; Reif–Tate fournit les circuits appropriés. Sinon on peut simplement retourner le couple numérateur/dénominateur non réduit. Les bornes variables des boucles se réalisent en masquant les pas inutilisés par l'identité, avec dénominateurs sûrs pour les entrées masquées. Construction uniforme polynomialement en L. QED.

Ce mécanisme couvre des formes ternaires pleines, pas seulement la composition avec deux formes linéaires : A=I_3, B=[[1,1,1],[1,2,-1],[1,-1,3]], u=e1, v=e2 ; det B=-2, q_A et q_B dépendent des trois coordonnées et ne peuvent pas être des formes binaires composées avec deux formes linéaires. Pour m=a=b=2 (N=4), contraction 96768. Le catalogue autorise des corrélations croissantes en t même lorsque les sources sont orthogonales à t=0.

## 2. Deux stratégies non équivalentes mises en défaut

A. Figer les corrélations au début. A=I_3, q_B=xy, u=e1, v=e2. u^T A v=0, mais u^T R(t)v non nul. Avec m=a=b=1, C=< (x^2+y^2+z^2)^2,(xy)^2 >=8, alors que supprimer le terme sr de l'exponentielle donne 0. Même en conservant toutes les variances dépendantes de t, supprimer ce terme fait perdre les coefficients à deux exposants impairs. Autre exemple m=0, a=b=1, u=e1,v=e1+e2, C=2. L'orthogonalité initiale n'est donc pas une justification de séparation ; le système ci-dessus suit le couplage exact.

B. Déclarer ce chart valable pour tous les catalogues. A=diag(1,-1,1), B=I_3, u=(1,1,0), v=e1. u^T A u=0, v^T A v=1, u^T A v=1. La contraction à m=0,a=b=1 vaut 2. Mais c2(0)=0 et la fonction q=c2'/c2 a un pôle (c2(t)=1/(1-4t)-1/(1+4t)); le dénominateur commun H ne peut pas être choisi unité pour cette formule. On ne peut pas conclure de la seule identité f_11=f_02 à une récurrence ordinaire dans un chart singulier. Cette obstruction est locale à la construction, pas un minorant intrinsèque.

## 3. Tests réellement exécutés (séparés de la preuve)

Python 3.13.5, SymPy 1.14.0, fractions exactes, python -W error. Script claude_quadratic_apolar_connection_test.py joint au rapport, non publié dans ce commit ; SHA256 b27e2a0c751129edf466627949f18ef87269dd791487cdb479bdacbffd2f2cf4. Première exécution : erreur de parenthésage Python corrigée ; lancement final réussi.

15 charts réguliers dont 5 avec c1(0)=0 ; 780 comparaisons de la récurrence à une expansion multivariée indépendante (106 résultats exactement nuls) ; graines comparées à la formule multinomiale ; 45 contrôles de produits matriciels équilibrés contre la propagation séquentielle. Trois contre-exemples explicites (les deux exemples A et le chart B), deux vérifications explicites de dimension pleine (96768 ci-dessus et une annulation signée : A=diag(1,-1,1), B=diag(1,2,1), m=1,a=b=0, C=0). Trois grands tests m=0 avec (a/2,b/2)=(10,12),(100,120),(400,500) comparés à la formule factorielle indépendante. Certains compteurs se recouvrent. Les produits équilibrés testés utilisent Fraction, non la synthèse des circuits de multiplication quasi linéaire ; aucun benchmark n'est présenté comme preuve de taille en portes.

## 4. Piste non démontrée (séparée)

Conjecture : supprimer les conditions c0(0)c2(0)Delta(0)!=0 pour deux sources, en construisant un atlas de charts réguliers ou à résonances maîtrisées, avec une borne de précision et de coût uniforme en a,b,m. Les singularités à traiter sont notamment une source isotrope, une collision des racines du polynôme quadratique à t=0 et leurs combinaisons. Le chart prouvé traite déjà c1(0)=0 sans aucun coût additionnel. Une piste est de changer la jauge par les valuations de c0,c1,c2 et d'employer le polynôme hypergéométrique à un paramètre x=c0c2/c1^2 ; attention aux résonances après pullback. Cette piste n'est pas une preuve.

La conjecture générale de la note binaire (deux catalogues ternaires arbitraires) reste ouverte. Le présent théorème n'établit ni que les tenseurs réels des croisements sont de cette forme ni la fermeture sous composition ; il ne fournit pas encore O(n_J l_J 2^o(J)). Il ne remplace pas l'évaluation par tables arbitraires de conversion.tex. Le caractère quadratique d'un catalogue fixé n'impose pas une représentation quadratique aux fonctions calculées par extensions IPS/EF arbitraires.

## 5. Journal, audit et provenance

Dépôt personnel : branche research/p-vs-np, tête initiale d9ed8df35a6fd668d94bc01611c52371b48698bc. Inventaire des notes du journal, relecture intégrale de la note binary-apolar-contraction, relecture ciblée de first-saving-coefficient-normalization et des guides README.fr.md, docs/complexity.md, lean/Complexity/README.md, LICENSING.md. Les quatre sources Lean DirectionObstruction, AdaptiveBranchCounterexample, TransferEncodingObstructions, SparseZeroCutoff relues ; diff du commit cee50932184204f31f5347b1e4234f3611c56a98 récupéré et relu de façon ciblée. Le journal historique n'a pas été relu exhaustivement. La preuve conserve les signes et les corrélations, ne substitue pas un accord de branches gelées à une propriété adaptative et ne prétend pas résoudre les contre-exemples généraux de ces modules. Code original Apache-2.0, prose CC BY 4.0.

Claude 000139 : version a9d52cd52f439085d5bcb306a8c318cd258878e9, https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits, MIT ou CC0 1.0, sous réserve de contenus tiers. Sept TeX {diagonal,crossing,saving,invariant,halving,conversion,context} et Lean {Main,DataMovement,Predictors,Language,Statements}, README Lean récupérés ; passages pertinents relus, context.tex, Main et Statements intégralement relus. PDF blob c9a23a3045a8b77f737150d491e11475c74202ab, contenu base64 récupéré (1313847 caractères), ouverture raw via web échouée, aucune inspection visuelle. Lean 4.34.1 et trois axiomes standards déclarés par README : propext, Classical.choice, Quot.sound. Aucun lean/lake/elan dans environnement actuel, aucune compilation Lean locale et aucun audit transitif des axiomes. La chaîne no_cheap_data_movement -> signed_predictor_bound -> quantum_predictor_bound -> guessing_is_hard -> lookupParity_is_hard -> superlinear_bound a été relue, pas re-vérifiée par le noyau. SuperlinearBound quantifie un langage de P, c>0, toutes longueurs suffisamment grandes et toutes tailles s satisfaisant InSize .binary, puis n(log_2 n)^c<s. NoCheapDataMovement concerne le surcoût des DEUX sortes d'opérations, non leur coût séparé à chaque longueur. Predictors exige un exposant d'overhead indépendant de J. saving : 10r<=9N+512, 256r'<=511N+512, valeurs <=2^(512(N+1)^2). conversion : p=129l, tables arbitraires, erreur par terme 2^(-Gamma0). diagonal : taille du circuit d'UN terme d'une somme signée, pas le coût de son évaluation complète. Notre résultat n'apporte aucune simulation universelle, aucun nouveau minorant. context : le langage lookupParity a un circuit O(n log n), donc un minorant n^(1+epsilon) imposerait un autre langage. Les sources secondaires (Waterloo, Cairn Commons, Sulat) ne sont pas un audit de notre part.

Gajesh : recherche exacte 71949bec-ddc8-4933-96ca-42263a7ed15f, 6cec711c03c2c0ed2acd857c193e5049b9487b74, lane projection et zero remainder, y compris page https://www.yukon.org/circuitbreaker. Aucun texte primaire correspondant à la soumission exacte retrouvé ; API commit HTTP 422 dans superlinear-circuit-bounds. Version distincte 3380d1789ba4c56e32ae504e7971a57f5ae09e7e, MIT, https://github.com/Gajesh2007/superlinear-circuit-bounds/tree/3380d1789ba4c56e32ae504e7971a57f5ae09e7e ; README, Paper 2 TeX blob 8cd70856eaa3c862761f09e7e311d5947043501d, arbre complet relus de façon ciblée. Aucun Lean dans cet arbre, seulement sources TeX/PDF et scripts Python. Paper 1 revendique des résultats SPACE(O(n)) et ATIME(O(n)), qui ne sont pas des classifications P/NP. Paper 2 revendique P (macro PP) et une constante sigma_0>0 pour fan-in 2, puis C n(log log n)^R avec zero subtractive remainder. Ce n'est pas la borne n sqrt(log_2 n)/5. Son modèle F2 exact, après fixation des historiques et labels partagés, ne fournit pas la normalisation entière globale de Claude. Aucune vérification de la preuve complète ni du statut Valid ; la plateforme indique que ses résultats sont provisoires.

Antériorités : J. R. Magnus, The moments of products of quadratic forms in normal variables, 1978, DOI 10.1111/j.1467-9574.1978.tb01399.x ; A.M. Mathai et S.B. Provost, Quadratic Forms in Random Variables, 1992, chap. 3.2, formule génératrice standard. Bostan–Chyzak–Cluzeau–Salvy, Low Complexity Algorithms for Linear Recurrences, ISSAC 2006 arXiv:cs/0605068, p.3 du PDF https://mathexp.eu/bostan/publications/BoChClSa06.pdf inspectée visuellement, théorème 1(a) sur les produits matriciels équilibrés. Reif–Tate, Optimal Size Integer Division Circuits, SIAM J Comput 1990 DOI 10.1137/0219064. Ces résultats sont classiques ; l'originalité scientifique de la connexion explicite à deux sources et de sa spécialisation à des multiplicités indépendantes n'est pas établie. Aucun texte tiers reproduit.

IPS/EF : Santhanam–Tzameret STOC 2021 DOI 10.1145/3406325.3451010 (diagonalisation de formules de minorants), Pich–Santhanam ECCC TR23-199 (transfert vers SAT conditionné par les axiomes witnessing), Forbes et al. CCC 2016 / ToC 2021 (fragments), Elbaz et al. ECCC TR25-080 / STOC 2026 et Behera et al. ECCC TR25-079 (fragments en caractéristique positive, antériorités FOCS 2022). Aucun transfert aux extensions arbitraires. Baker–Gill–Solovay 1975, Razborov–Rudich 1997 et Aaronson–Wigderson STOC 2008/ECCC TR08-005 : aucun franchissement de relativisation, preuves naturelles ou algébrisation. Le présent algorithme exact sur Q n'est pas une propriété constructive et large séparant circuits généraux ; aucune conclusion de non-naturalité d'une future preuve. Une borne superpolynomiale pour un langage NP suffirait à P!=NP ; la borne quasi linéaire revendiquée par Claude et Gajesh ne suffit pas.
