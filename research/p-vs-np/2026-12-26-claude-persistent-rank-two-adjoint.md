# 26 décembre 2026 — Dégénérescence persistante : factorisation algébrique et connexion adjointe

Statut : démonstration écrite, non vérifiée par Lean, nouveauté non établie. Prose CC BY 4.0, script original Apache-2.0. Suite de 8dfd30d72ee71b3298afd49322957d0562380f78. Difficulté unique : mineurs identiquement nuls, au-delà du déplacement du centre. Aucun minorant nouveau.

## Théorème

Soit R(t) symétrique rationnelle de taille r, régulière en 0, de rang <=2 SUR Q(t) (pas seulement en un point), D(t) rationnelle régulière en 0, D(0)=1. Calculer C=[t^m]D^(-1/2)[x^beta] exp(x^T R x), beta_i,m entiers >=0. Pour catalogue fixé et r fixé, complexité binaire soft-O(K+m+1), K=sum beta_i, circuits uniformément constructibles en temps polynomial en K+m+1 (ou borne publique sur ces paramètres). Les rangs 0 et 1, les lignes nulles et les mineurs principaux identiquement nuls sont permis. Plus précisément, si la matrice et les fonctions rationnelles sont données par polynômes rationnels denses de degré <=d et hauteur b bits par coefficient, le coût est soft-O((K+m+1) poly(r,d+1,b+1)). Le polynôme dans cette dernière majoration n'est pas optimisé ; le résultat est un couple d'entiers représentant exactement le rationnel, sans obligation de réduction. Il ne s'agit pas d'une borne en la longueur binaire de K.

## 1. Factoriser sans modifier les variables de la cible

Si K impair, C=0. Poser k=K/2 et prendre Q dénominateur commun de R, Q(0)!=0, P=QR polynomial ; F=[x^beta](x^T P x)^k/k!, degré M<=k max(deg P). C=[t^m]F Q^(-k)D^(-1/2). Le cas P=0 est immédiat.

Sur le corps Q(t), une forme quadratique de rang 1 est produit de deux formes linéaires rationnelles (éventuellement proportionnelles). Au rang 2, compléter un carré puis factoriser dans E=Q(t)(s), s^2=Delta(t) non nul ; si Delta est carré, prendre E=Q(t). Il suffit de choisir un vecteur constant v parmi les e_i,e_i+e_j tel que q(v)!=0, de soustraire la forme q(v)^(-1)(v^T P x)^2, puis de factoriser le reste de rang 1. Le rang 1 s'écrit scalaire fois carré par choix d'un pivot diagonal non nul. Cela fournit des coefficients A_i,B_i de deux formes dans E sans changer la cible x^beta. Les coefficients sont obtenus par un nombre constant d'opérations rationnelles par entrée, plus une extraction de racine carrée si elle existe dans Q(t). Pour q=(sum A_i x_i)(sum B_i x_i),

    F=(k!/prod beta_i!)[y^k] prod (A_i y+B_i)^beta_i.

Ne pas prétendre que l'identité de factorisation est nouvelle (cf. hafniens de faible rang). L'apport est la connexion régulière et le calcul binaire paramétré de la contraction en t.

Si A_i=B_i=0 et beta_i>0, résultat nul ; si beta_i=0, omettre ce facteur. Extraire les facteurs purement monomiaux et constants, puis grouper les racines identiques DANS E. Il reste

    f=[y^h] U(t) prod (y-a_i(t))^n_i

avec h=k moins le degré monomial extrait, racines distinctes et non nulles, nombre s_0<=r. U produit de puissances de fonctions non nulles ; lambda=U'/U. Si h<0, résultat nul. Les multiplicités n_i peuvent être 0 ; h<=K. Les racines, fonctions de base et leurs différences sont indépendantes de beta.

## 2. Connexion logarithmique sans division par n_i-1

Poser V(y)=U prod (y-a_i)^n_i, f_0=[y^h]V, f_j=[y^h]V/(y-a_j), expansion formelle en y=0. On conserve f_j même lorsque n_j=0. Pour H_ij=[y^h]V/((y-a_i)(y-a_j)), i!=j,

    H_ij=(f_i-f_j)/(a_i-a_j).

Dérivation en t donne f_0'=lambda f_0-sum n_i a_i' f_i et

    f_j'=lambda f_j-sum_(i!=j) n_i a_i' H_ij-(n_j-1)a_j' H_jj.

L'opérateur y d/dy sur V/(y-a_j) multiplie son coefficient y^h par h, donc

    (h-sum n_i+1) f_j=sum_(i!=j)n_i a_i H_ij+(n_j-1)a_j H_jj.

Combiner directement les deux égalités SANS isoler H_jj, ce qui donne

    f_j'=[lambda-(a_j'/a_j)(h-sum n_i+1)] f_j
         +sum_(i!=j) n_i ((a_j'/a_j)a_i-a_i') (f_i-f_j)/(a_i-a_j).

Le système f'=Mf de dimension s_0+1 est valable aussi pour n_j=1 (terme double absent) ou n_j=0 (série rationnelle). Aucune division par une valeur de la somme. Ceci est une connexion logarithmique classique de type Gauss-Manin, dans une présentation adaptée aux coefficients entiers variables.

## 3. Descente au centre régulier et graines

Choisir a rationnel non nul, évitant les pôles et zéros des fonctions de base, racines et différences, les zéros de Q,D, et les pôles/zéros de Delta. En extension quadratique, éviter les zéros et pôles des normes non nulles des expressions concernées. Ces ensembles sont finis. Les dégénérescences identiques ont été traitées par factorisation et fusion, non par choix du centre.

Si E quadratique, écrire M=M0+s M1, M0,M1 rationnels, et W=(f,s f). Alors

    W'=[[M0,M1],[Delta M1,M0+(Delta'/2Delta) I]] W.

La dimension <=2(r+1), le système est rationnel et régulier en a. Les graines sont calculées dans Q(s(a)) (degré <=2) : pour f_j, exponent n_j-1, pour f_0 exposants n_i. Chaque graine est un coefficient d'ordre h d'un produit univarié à racines non nulles. Dérivée logarithmique de dénominateur prod (y-a_i(a)), non nul en y=0 ; récurrence scalaire de largeur <=s_0+1, coefficient directeur (n+1) times constante non nulle. Graine constante U(a) prod (-a_i(a))^n_i, ajustée par division par -a_j(a) pour f_j. Calcul par puissances binaires et produits matriciels équilibrés ; pas de calcul dense de tous les coefficients. La coordonnée f_0 est rationnelle comme fonction de t (multipliée par k!/prod beta_i!), car F polynomial rationnel. Au besoin, extraire sa coordonnée rationnelle dans Q(s(a)), ou utiliser le corps Q si la valeur est un carré rationnel. Pas de test numérique de cancellation.

## 4. Contraction adjointe en t

Réutiliser le mécanisme de 8dfd30d72ee71b3298afd49322957d0562380f78, rappel complet : mettre la connexion sous H_p W'=J_p W, H_p(a)!=0. Décaler t=a+z. La récurrence compagnon donne X_(j+1)=A_j X_j et p_j=[z^j]F(a+z)=e^T X_j (le facteur factorial peut être appliqué à la fin). Seul f_0 est polynomial, les autres coordonnées ne le sont pas nécessairement. w_j=[t^m](t-a)^j S, S=Q^(-k)D^(-1/2). Choisir H multiple de t,Q, numérateur et dénominateur de D, H(a)!=0, G=t^(-m-1)S, K_0=H'+HG'/G polynomial. L'annulation du résidu de d/dt(H(t)(t-a)^jG) donne

    0=j sum h_n w_(j-1+n)+sum k_n w_(j+n),

où h_n,k_n sont les coefficients au centre a. Isoler w_(j-1) avec diviseur jH(a)!=0. Fenêtres W_j=B_j W_(j+1), graines terminales par dérivée logarithmique régulière en 0. Soit f le sélecteur premier poids et C0=e f^T ; U_M=C0 W_M et U_j=A_j^T U_(j+1)+C0 B_j W_(j+1). Le produit triangulaire [[A_j^T,C0 B_j],[0,B_j]] donne X_0^T U_0=somme p_j w_j, avec M=borne de degré de F. Pas d'inversion des transitions, ni déplacement de la série infinie. Toutes les valeurs nulles et contributions signées sont préservées.

## 5. Coûts et dépendance du catalogue

Pour catalogue fixe, chaque matrice a taille fixe et entrées de O(log(K+m+2)) bits hors graines ; O(K+m+1) facteurs. Dénominateur commun par matrice, sans réduction par PGCD. Dans un bloc de h facteurs, hauteur O(h log(K+m+2)); produits équilibrés et multiplication entière quasi linéaire donnent la borne. Les graines et factorielles sont du même ordre. En champ constant quadratique, la multiplication d'éléments nécessite un nombre constant de multiplications d'entiers de même ordre (représentation à dénominateur commun).

Pour catalogue variable : Q a degré et hauteur polynomiaux en r,d,b en prenant le produit des dénominateurs. L'élimination de rang <=2 ci-dessus utilise seulement deux pivots et des expressions de longueur fixe pour chaque A_i,B_i, donc degrés/hauteurs polynomiaux. Test de carré dans Q(t) par réductions de fractions, racine carrée polynomiale et test carré rationnel, en temps polynomial ; fusion par identité dans le corps de degré <=2. Les O(r^2) différences et leurs normes ont degrés/hauteurs polynomiaux. Les centres entiers exclus sont au plus la somme de leurs degrés, donc on trouve a de taille binaire logarithmique en un polynôme du catalogue. Les dénominateurs communs des entrées de M, H_p et J_p sont produits de polynomialement nombreuses expressions de degrés/hauteurs polynomiaux ; la largeur compagnon est dimension fois ordre mémoire, donc polynomiale. Les matrices de graines et des poids ont la même propriété. Chaque facteur a hauteur poly(r,d,b)+O(log(K+m+2)) après multiplication des dénominateurs de ses polynomialement nombreuses entrées. Le nombre de facteurs est O((K+m+1) poly(r,d,b)), y compris M<=k deg P et les graines multiples. A chaque niveau équilibré, multiplication de matrices naïve à dimension polynomiale, avec arithmétique entière rapide et hauteur linéaire en nombre de facteurs du bloc. D'où soft-O((K+m+1) poly(r,d+1,b+1)). Construction des matrices et du circuit uniformes, en temps polynomial dans les tailles énoncées. Les boucles peuvent être complétées par identités avec dénominateurs sûrs en dehors de leur intervalle actif. QED écrit.

Conséquence conditionnelle pour les stages : si r,d,b=2^{o(J)}, K+m=O(l_J) par tenseur et O(n_J) tenseurs, ce calcul LOCAL satisfait le budget O(n_J l_J 2^{o(J)}) à facteurs polylogarithmiques près, si ces facteurs sont eux-mêmes 2^{o(J)}. Rien ne prouve ces hypothèses ou que les tenseurs réels restent de rang <=2. La propriété de rang est une hypothèse algorithmique et non un minorant par rang statique.

## 6. Deux échecs non équivalents

(A) Fusionner deux sources lorsque leur seul mineur principal 2x2 est nul. P=[[1,1,1],[1,1,0],[1,0,1]] a det=-1, mineur (1,2)=0, mais coefficients x1*x3=2, x2*x3=0. La fusion sur x1+x2 détruit la dépendance au troisième indice.

(B) Figer la racine algébrique au centre plutôt que descendre sa dérivation. q=(x+y+z)^2-(1+t)(x-y+2z)^2 ne se scinde pas sur Q(t) car 1+t n'est pas un carré. En a=3, sqrt(1+a)=2 ; figer cette valeur donne coefficient x^2=-3 constant, tandis que le vrai coefficient est -t et a dérivée -1. La descente doit inclure Delta'/2Delta. Les deux obstructions ne sont pas des minorants intrinsèques.

Verrou : rang >=3 avec un mineur principal identiquement nul et couplage aux autres sources (exemple A) ; la factorisation binaire ne s'applique pas et le centre régulier Euler de la session précédente n'existe pas. Conjecture : une connexion de largeur poly(r,d,b), régulière en un centre générique après réduction structurelle et avec graines quasi linéaires en K, pour toutes les formes quadratiques rationnelles, sans scission binaire. Aucune preuve de fermeture des tenseurs de saving/conversion sous cette représentation. Un budget polynomial en paramètres locaux n'est pas un budget uniforme en J sans borne sur ces paramètres.

## 7. Tests effectivement exécutés

Python 3.13.5, SymPy 1.14.0, fractions exactes, python -W error. Script autonome claude_persistent_rank_two_test.py, SHA256 bb9a70c709b6aee9adabec69adbfac172672eae2799ad1174c2e3d0ad1cf7e9f. 4 familles de rang <=2 (3 scindées dont racines identiques et facteurs monomiaux, 1 non scindée), 29 fusions, 1450 pas de propagation Taylor (y compris descente), 1276 coefficients de Taylor comparés au développement de q^k/k!, 1276 coordonnées descendues comparées, 1148 poids inverses, 464 contractions, 42 zéros exacts. Deux contre-exemples ci-dessus contrôlés. Les tests de descente reconstruisent M0,M1 à partir des deux branches en jets ; ne vérifient pas la construction générale symbolique de H_p ni la complexité. Les contractions testées utilisent les jets denses d'ordre 10 et les poids inverses ; pas de synthèse du produit compagnon équilibré ni de circuits. Le script est joint au rapport, non inclus dans ce commit.

## 8. Provenance et audit

Mission : README.md, docs/complexity.md, lean/Complexity/README.md et LICENSING.md sur research/p-vs-np ; quatre modules personnels lus intégralement, diff cee50932184204f31f5347b1e4234f3611c56a98 examiné. Inventaire du journal et dernière note lus ; relecture exhaustive du journal non effectuée. Les obstructions DirectionObstruction, AdaptiveBranchCounterexample, TransferEncodingObstructions et SparseZeroCutoff ne sont pas des minorants généraux. Aucun lean/lake dans l'environnement.

Claude : anthropics/crypto-notes, version a9d52cd52f439085d5bcb306a8c318cd258878e9, licences racine LICENSE-MIT et LICENSE-CC0 récupérées, https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits . Sept TeX et Main, DataMovement, Predictors, Language, README Lean et lean-toolchain récupérés et examinés de façon ciblée. Le PDF blob c9a23a3045a8b77f737150d491e11475c74202ab identifié dans l'arbre ; ouverture web raw impossible, pas de capture visuelle. Lean 4.34.1 et trois axiomes standards déclarés (propext, Classical.choice, Quot.sound), non audités transitivement ; aucune compilation locale. Main relie signed_predictor_bound, quantum_predictor_bound, guessing_is_hard, lookupParity_is_hard puis superlinear_bound. DataMovement établit une disjonction sur translations/consultations ; Predictors quantifie le surcoût k avant J. La taille d'une représentation de terme de diagonal/halving est distincte du coût d'évaluation de toute la somme. Conversion requiert des tables arbitraires. Le coût local ci-dessus ne les implémente pas universellement. Context.tex ligne 18 confirme O(n log n) pour le langage de P : un minorant n^(1+epsilon) nécessite un autre langage. P inclus dans NP et P/poly ; borne superlinéaire pour P n'implique pas P!=NP.

Gajesh Naik, manuscrit distinct, version 3380d1789ba4c56e32ae504e7971a57f5ae09e7e, MIT, https://github.com/Gajesh2007/superlinear-circuit-bounds/tree/3380d1789ba4c56e32ae504e7971a57f5ae09e7e . Arbre, README, licence, paper2 TeX récupérés. Aucun Lean dans l'arbre. Le README ligne 36 mentionne zero subtractive remainder pour C n(log log n)^R ; paper2 revendique une diagonalisation sur F2 et packing par lanes, pas notre contraction entière/rationnelle. Le commit exact 6cec711c03c2c0ed2acd857c193e5049b9487b74 retourne encore HTTP 422. Recherches du SHA, soumission 71949bec-ddc8-4933-96ca-42263a7ed15f, lane projection sans source primaire correspondante ; n sqrt(log_2 n)/5 non validé, capture Valid non probante. Pas de preuve reprise comme acquise.

Antériorités : Aomoto, Configurations and Invariant Gauss-Manin Connections of Integrals I (1982), DOI 10.3836/tjm/1270214894 ; algorithme hafnien de faible rang (cf. documentation The Walrus, https://hafnian.readthedocs.io/en/stable/algorithms.html), factorisation/contraction non nouvelle ; Bostan-Chyzak-Cluzeau-Salvy ISSAC 2006 https://arxiv.org/abs/cs/0605068 pour produits équilibrés. L'originalité du couplage paramétré des deux dynamiques n'est pas établie. Santhanam-Tzameret STOC 2021 https://eccc.weizmann.ac.il/report/2021/138/ (équivalence pour formules itérées IPS/VP-VNP), Pich-Santhanam https://eccc.weizmann.ac.il/report/2023/199/ (transfert EF conditionnel), Hakoniemi-Limaye-Tzameret https://eccc.weizmann.ac.il/report/2026/070/ (ROABP-IPS), Alekseev CCC 2021 https://doi.org/10.4230/LIPIcs.CCC.2021.21 (calcul polynomial avec extensions ; aucun EF général déduit). Baker-Gill-Solovay 1975 DOI 10.1137/0204037, Razborov-Rudich ECCC TR94-010, Aaronson-Wigderson ECCC TR08-005 : aucune preuve de franchissement des trois barrières. Les calculs locaux ne démontrent ni un transfert IPS/EF arbitraire, ni une borne générale super-quasi-linéaire, ni P!=NP.
