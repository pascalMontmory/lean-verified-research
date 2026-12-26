# 26 décembre 2026 — Centre décalé et contraction adjointe bidirectionnelle

Statut : preuve écrite, non vérifiée par Lean ; nouveauté non établie. Prose CC BY 4.0, code original Apache-2.0 selon LICENSING.md. Suite de 73a5f86ca6449405286cd3559483bf0f2666448f. Une difficulté : dégénérescence initiale simultanée de la connexion à trois sources. Aucun minorant nouveau.

## Théorème (écrit)

Soit R(t) une matrice symétrique r×r rationnelle fixée, régulière en 0, r fixé, dont **aucun mineur principal non vide n'est identiquement nul** dans Q(t). Soit D(t) rationnelle fixée, régulière en 0, D(0)=1. Pour beta dans N^r et m dans N, tous bornés par L, calculer exactement

    [t^m] D(t)^(-1/2) [x^beta] exp(x^T R(t)x).

Il existe des circuits booléens uniformément constructibles en temps polynomial en L de taille soft-O(L+1), résultat rationnel représenté par un couple d'entiers (pas nécessairement réduit). Les mineurs de R(0) peuvent tous s'annuler sauf ceux imposés par la matrice elle-même ; aucune régularité de Gram en zéro n'est supposée. La dimension r et tous les degrés et coefficients des fonctions sont fixés. Somme impaire de beta : zéro.

Application à la contraction apolaire <q_A^N,q_B^m produit ell_{u_i}^{beta_i}> : quand 2N=2m+|beta|, prendre D=det(I-4tAB), R_ij=u_i^T(I-4tAB)^(-1)Au_j, multiplier par N! m! produit beta_i! (identité de la note précédente). Sinon zéro. Aucune hypothèse de positivité. Par exemple pour trois sources canoniques, A inversible et B=I, R(t) ~ -I/(4t) à l'infini : les mineurs principaux ne sont pas identiquement nuls, même si les sources sont isotropes en zéro.

## 1. Séparation du polynôme fini et du poids

Poser k=|beta|/2. Choisir un dénominateur commun polynomial Q(t), Q(0)!=0, et P=QR, matrice polynomiale. Alors F_beta(t)=[x^beta](x^T P(t)x)^k/k! est un polynôme de degré <= M=k max_ij deg P_ij (ou choisir une borne fixe O(L)). La cible est [t^m] F_beta(t) S(t), S=Q^(-k) D^(-1/2). Choisir un rationnel a non nul, indépendant des multiplicités, évitant les racines de tous les mineurs de P et des numérateurs/dénominateurs de Q,D. Un tel a existe par hypothèse ; recherche finie et effective. Ecrire p_j=[s^j]F_beta(a+s), w_j=[t^m](t-a)^j S(t). Identité exacte FINIE : cible = somme_{j=0}^M p_j w_j. Ne pas déplacer la série infinie S autour de a.

## 2. Propagation directe des p_j

Au centre a, la connexion de la note 73a5f86 est régulière. Rappel / extension à r fixé : les r quadratiques E_i=x_i d_i(x^T P(a+s)x) ont seulement le zéro commun 0 au centre, car un zéro de support U non vide donnerait P(a)_{UU}x_U=0. Elles forment donc une suite régulière, série de Hilbert du quotient (1+z)^r. Tous les monômes de degré >r se réduisent en combinaisons des E_i. Un bloc de Macaulay inversible choisi au centre donne les coefficients rationnels de réduction, réguliers en s=0. Sur les coordonnées Z_(beta-gamma)=[x^(beta-gamma)] exp(x^TPx), gamma de degré pair <=r, la relation d'Euler (beta_i-eta_i) Z_(beta-eta)=somme_b b_i c_b Z_(beta-eta-b) (b de degré 2) réduit les décalages de degré pair >r par pas de 2. Dérivation augmente le décalage de 2 ; fermeture en dimension fixée. Pour r=3, sept coordonnées. Dénominateur commun H_p(s) de degré fixe, H_p(0)!=0, numérateurs de degré fixe et affines en beta. La récurrence compagnon donne X_(j+1)=A_j X_j et p_j=e^T X_j, entrée des matrices O(log(L+2)) bits.

Graine X_0 : création ascendante par pas de multi-indice b de degré 2 (construire beta en groupant les coordonnées répétées par paires). Pour un décalage gamma non >=b, choisir i avec gamma_i<b_i et appliquer Euler en divisant par beta_i-gamma_i>0. Chaque terme utile diminue le défaut somme_i max(0,b_i-gamma_i), initialement <=2. Une fois gamma>=b, réduction graduée à beta-b. Le nombre d'opérations par pas est constant. Partir de beta=0. Cette construction, développée dans 73a5f86 pour r=3, vaut pour r fixé avec les mêmes arguments, sans division par une valeur Z. O(L) matrices de taille fixe.

## 3. Propagation inverse des poids w_j

Poser G=t^(-m-1) S, choisir H(t) polynomial fixe divisant au sens de dénominateurs : H multiple de t et de Q et des numérateur/dénominateur de D, de telle sorte que K=H'+H G'/G soit polynomial. K a degré fixé et coefficients affines en m,k, puisque G'/G=-(m+1)/t-k Q'/Q-D'/(2D). H(a)!=0 par choix du centre.

Résidu formel d'une dérivée =0. Pour chaque entier j>=1,

    0 = Res_t d/dt (H(t)(t-a)^j G(t))
      = j sum_r h_r w_(j-1+r) + sum_r k_r w_(j+r),

où H(a+s)=somme h_r s^r, K(a+s)=somme k_r s^r. On isole w_(j-1) en divisant par j h_0, toujours non nul. Si d=max(deg H-1,deg K,0), W_i=(w_i,...,w_(i+d)) vérifie W_i=B_i W_(i+1). Les coefficients de B_i ont O(log(L+2)) bits. Les d+1 graines terminales à i=M se calculent individuellement par une récurrence scalaire régulière : (t-a)^j Q^(-k)D^(-1/2) a une dérivée logarithmique rationnelle de degré fixe dont le dénominateur peut être choisi non nul en 0. La graine constante (-a)^j Q(0)^(-k) se calcule par exponentiation entière. O(L) transitions par graine, nombre de graines fixe.

## 4. Couplage sans inverser A_j ni B_j

Soit f le sélecteur du premier poids et C=e f^T. Définir U_M=CW_M, puis U_j=CW_j+A_j^T U_(j+1). Alors X_j^T U_j=p_j w_j+X_(j+1)^T U_(j+1), d'où la cible X_0^T U_0. Le passage est le produit triangulaire

    (U_j,W_j)^T = [[A_j^T,C B_j],[0,B_j]] (U_(j+1),W_(j+1))^T.

Aucune inversion de la matrice compagnon, aucune division par une somme signée, aucun calcul de la totalité des coefficients p_j ou w_j dans le circuit. Les deux sens de propagation sont essentiels : la récurrence des poids en sens direct peut avoir une singularité positive.

## 5. Coût binaire

Les quatre produits (création, graines terminales, couplage, factorielles éventuelles) ont O(L) facteurs chacun, à dimension fixe et entrées rationnelles de O(log(L+2)) bits. Mettre chaque matrice sur un dénominateur entier commun, sans PGCD. Dans un bloc de h facteurs, les numérateurs et dénominateur ont O(h log(L+2)) bits. Arbre équilibré, multiplication entière quasi linéaire et O(log L) niveaux : soft-O(L+1) par produit. Les graines de taille soft-O(L+1) et les produits finaux ne changent pas cette borne. On peut fixer M=O(L) indépendamment de beta (les coefficients supplémentaires sont exactement nuls). Les boucles d'autres longueurs sont masquées ; les dénominateurs sont choisis sûrs en dehors des intervalles actifs. Circuit uniformément constructible en temps poly(L), pas poly(log L). QED écrit.

## 6. Deux échecs non équivalents, et verrou

A. Propager les poids vers l'avant. Pour S=1, a=1, m>=1, H=t, K=-m, la relation est j w_(j-1)+(j-m)w_j=0. Au pas j=m, w_(m-1)=0 mais w_m=1 ; impossible de le déduire par cette transition. En sens inverse le diviseur j est non nul.

B. Déplacer la série infinie entière et tronquer au degré de la cible. S=1/(1-t), a=2, m=0 : sa constante au nouveau centre vaut -1 au lieu de 1 au centre original. Les termes omis ne sont pas formellement négligeables. Notre déplacement concerne seulement le polynôme F_beta, et le poids est conservé dans sa série originale.

Verrou restant : un mineur principal identiquement nul, p. ex. R(t)=[[1,t,1],[t,1,t],[1,t,1]], dont les lignes 1 et 3 sont identiques. Aucun centre ne rétablit la suite régulière. Conjecture : traiter toutes les matrices rationnelles symétriques fixées par une contraction adjointe à largeur bornée et un nombre O(L) de facteurs de O(log L) bits, même si les mineurs sont identiquement nuls. Ce n'est pas une impossibilité de compression, seulement un domaine non couvert. L'application aux tables arbitraires de conversion.tex et la fermeture sous les stages restent ouvertes. Pas de nouveau minorant de circuits décisionnels.

## 7. Tests exacts réellement exécutés

Python 3.13.5, SymPy 1.14.0, python -W error, script claude_shifted_center_test.py. 3 familles polynomiales singulières à t=0 et régulières en a, 23 créations, 32 transitions directes, 47 coefficients décalés comparés, 160 transitions inverses, 235 poids comparés, 75 contractions (18 exactement nulles), 3 produits de blocs équilibrés. Cas gaussien indépendant : A=[[0,1,1],[1,0,2],[1,2,0]], B=vv^T, v=(1,1,1), trois sources canoniques, N=3,m=1,beta=(2,1,1), contraction=3840. Ce dernier contrôle vérifie la réduction gaussienne et l'existence du centre, pas toute la chaîne matricielle sur ce résolvant. Deux contre-exemples ci-dessus contrôlés ; un choix de centre initialement mauvais (racine de D) a été corrigé. Un test supplémentaire du résolvant B=I a dépassé le temps disponible et a été retiré du script final. Le script utilise aussi des développements denses comme oracles indépendants ; pas de synthèse de circuits. Les tests concernent r=3 uniquement.

## 8. Provenance et audit

Mission : README.md, docs/complexity.md, lean/Complexity/README.md, modules DirectionObstruction, AdaptiveBranchCounterexample, TransferEncodingObstructions, SparseZeroCutoff récupérés sur research/p-vs-np ; diff cee50932184204f31f5347b1e4234f3611c56a98 relu. Inventaire des notes du journal et dernière note récupérés ; relecture exhaustive du journal non effectuée. Les obstructions formalisées ne prouvent aucun minorant général. Lean/lake absents dans l'environnement ; aucune compilation locale.

Claude, anthropics/crypto-notes, version a9d52cd52f439085d5bcb306a8c318cd258878e9, licences racine MIT et CC0, https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits . Sept TeX et Main, DataMovement, Predictors, Language, Statements, README Lean récupérés et examinés de façon ciblée. PDF blob c9a23a3045a8b77f737150d491e11475c74202ab récupéré en base64, ouverture web impossible ; pas de vérification visuelle. Lean 4.34.1 et trois axiomes standards déclarés (propext, Classical.choice, Quot.sound), non audités transitivement ici. La halving porte sur la taille du circuit d'un terme, non sur l'évaluation de la somme. La conversion demande des consultations groupées arbitraires ; le nouveau calcul ne les implémente pas universellement. Predictors impose un exposant indépendant de J ; notre dimension constante dépend du catalogue et ne donne pas le budget global O(n_J l_J 2^{o(J)}). context.tex indique O(n log n) pour le langage de P utilisé : aucun n^{1+epsilon} possible pour celui-ci. P contenu dans NP et P/poly ; un minorant superlinéaire pour P n'implique pas P!=NP.

Gajesh Naik, manuscrits distincts du 15 décembre 2026, MIT, version 3380d1789ba4c56e32ae504e7971a57f5ae09e7e : https://github.com/Gajesh2007/superlinear-circuit-bounds/tree/3380d1789ba4c56e32ae504e7971a57f5ae09e7e . Arbre, README, licence et passages du TeX paper2 récupérés ; aucun Lean dans cet arbre. Requête du commit exact 6cec711c03c2c0ed2acd857c193e5049b9487b74 retourne 422. Recherche de la soumission 71949bec-ddc8-4933-96ca-42263a7ed15f et lane projection sans source primaire correspondante ; ne pas valider n sqrt(log_2 n)/5. Manuscrit accessible revendique borne polylogarithmique existentielle pour P, avec parités locales sur F2 après fixation des historiques et labels partagés ; différent de nos coefficients entiers/rationnels et de la sémantique réelle de Claude. Aucune copie de preuve non auditée.

Antériorités : Bostan-Chyzak-Cluzeau-Salvy, ISSAC 2006, https://arxiv.org/abs/cs/0605068 (produits équilibrés et calcul compact de récurrences) ; Taylor shift et récurrences adjointes classiques, combinaison et coût de ce calcul scalaire étudiés ici, nouveauté non établie. Santhanam-Tzameret STOC 2021 https://eccc.weizmann.ac.il/report/2021/138/ (équivalence pour formules itérées IPS/VP-VNP), Pich-Santhanam https://eccc.weizmann.ac.il/report/2023/199/ (transfert EF conditionnel), Hakoniemi-Limaye-Tzameret FOCS 2026 https://eccc.weizmann.ac.il/report/2026/070/ (ROABP-IPS), Alekseev CCC 2021 / ToC 2026 https://toc.cs.uchicago.edu/articles/v022a004/ (calcul polynomial avec extensions, pas EF général). Baker-Gill-Solovay 1975 DOI 10.1137/0204037, Razborov-Rudich ECCC TR94-010, Aaronson-Wigderson ECCC TR08-005 : aucune preuve de franchissement des trois barrières. La méthode locale est non-oraculaire mais ne démontre aucun transfert IPS avec extensions arbitraires.
