# 2026-12-22 — Remplissage compact des syzygies par Frobenius

Statut : preuve écrite, non vérifiée par Lean, originalité non établie. Résout le verrou de la note ips-constructive-syzygy-transport en caractéristique positive parfaite (générateurs booléens), et plus généralement pour toute liste d'axiomes sur un corps fini contenant les axiomes booléens. Ne donne pas de séparation P/NP ni VP/VNP.

## Audit cumulatif et littérature
Sur research/p-vs-np, récupérés README.fr.md, docs/complexity.md (62 déclarations), quatre modules Lean DirectionObstruction (cd142f560d90b36500a2729513aeccdc863dcef1), AdaptiveBranchCounterexample (581edc2793977fddac45297f441c8e1f24930e99), TransferEncodingObstructions (187268314042a664080c447f4dc2a140f13afde6), SparseZeroCutoff (c5e8b46b2417942218a5327c97db716f0b132544), les quatre notes datées du journal et le diff du commit cee50932184204f31f5347b1e4234f3611c56a98. Lecture ciblée des énoncés, limites et du transport précédent (intégral). Les quatre modules sont des obstructions délimitées, non des bornes générales. Les quatre notes constituent le journal; aucun nouveau fichier de mission autonome dans le dossier. Le verrou explicite de la dernière note est le remplissage compact d'une syzygie arbitraire, non seulement le transport particulier.

Références : Grochow–Pitassi, JACM 2018, https://arxiv.org/abs/1404.3820 (cosets de certificats et syzygies, implication IPS vers VP/VNP). Exactitude classique de Koszul : https://encyclopediaofmath.org/wiki/Koszul_complex. Hakoniemi–Limaye–Tzameret, STOC 2024, https://eccc.weizmann.ac.il/report/2024/079/ (barrière fonctionnelle); mêmes auteurs, FOCS 2026, https://eccc.weizmann.ac.il/report/2026/070/ (10 mai 2026, roABP seulement; publication FOCS indiquée sur https://www.doc.ic.ac.uk/~itzamere/Pub.html). Forbes–Shpilka–Volk, STOC 2017, https://arxiv.org/abs/1701.05328 (preuves naturelles algébriques). Recherches ciblées sur Frobenius, homotopies de Koszul et complexité des syzygies, notamment travaux sur l'action de Frobenius sur les complexes de Koszul. Aucun énoncé identique de coût de circuit trouvé; recherche non exhaustive. Les identités de Frobenius et le cadre de Koszul sont classiques; le résultat de taille ci-dessous ne doit pas être annoncé comme une priorité établie.

## 1. Théorème principal (et version généralisée)
R=K[x_1,...,x_n], K parfait de caractéristique p>0. Si S=(S_i) est calculé par un DAG arithmétique multi-sorties de taille s et vérifie sum_i b_i S_i=0 avec b_i=x_i^2-x_i, alors une matrice alternée H, H_ii=0, H_ji=-H_ij, S=Hb, est calculable par un DAG sans division de taille O(ns+n^2+n log p). Pas de borne sur le degré de S requise. Les constantes de K sont autorisées, y compris les racines p-ièmes des constantes du circuit. Pour K=F_q, q puissance de p, prendre q à la place de p, sans modifier les constantes. Les opérations portent sur des polynômes formels, non sur des fonctions de points du corps fini.

Plus généralement, soit q=p^a, K parfait, et g=(g_1,...,g_m) de taille l à coefficients dans le sous-corps F_q de K (ou q=p). Les n premiers générateurs a_i=g_i sont b_i=x_i^2-x_i ou x_i, dans leur coordonnée respective. Pour tout S de taille s tel que g^T S=0, il existe une matrice alternée H et des coefficients W_j tels que
    S = H g + sum_j W_j V_j
où les V_j sont des syzygies FIXÉES par le seul circuit de g, indépendantes de S, données ci-dessous (V_j=0 pour j<=n). Taille totale partagée O(n(s+l)+n^2 m+m^2+(n+m)log q), sans division. Pour le seul système séparé, la formule spécialisée de la section 4 améliore ce coût à O(ns+n^2+n log q). Ainsi deux relèvements quelconques de petite taille d'une même cible peuvent être reliés par une combinaison compacte des syzygies indiquées, y compris en présence d'axiomes redondants.

## 2. Frobenius : remplissage universel d'un cycle déformé
Poser r_i=x_i^q. Pour chaque générateur a_i, a_i(r_i)=a_i^q et x_i-r_i=a_i c_i; c_i=-sum_{k=0}^{q-2} x_i^k pour a_i=b_i, c_i=1-x_i^(q-1) pour a_i=x_i. Calcul en O(log q) par carrés et somme géométrique.

Soit U le circuit de S où chaque constante a est remplacée par son unique racine q-ième dans K (si K=F_q, U=S). Alors U_i^q=S_i(r), et g^T U=0 car g est fixé par le Frobenius des coefficients. Poser T_i=g_i U_i, R_i=sum_{j>=i} T_j, R_{m+1}=R_1=0. Définir
    L_i = sum_{k=0}^{q-2} R_i^(q-2-k) R_{i+1}^k.
Ce quotient de différence de puissances est calculable sans division par récurrence binaire de taille O(log q), en maintenant conjointement les deux puissances et la différence divisée. En particulier la formule reste valide si T_i=0. De Frobenius,
    T_i^q=R_i^q-R_{i+1}^q,
donc comme identité universelle en deux variables en caractéristique p,
    T_i^(q-1)=R_i^(q-1)+R_{i+1} L_i.
Construire F_ij=U_i U_j L_i pour i<j, F_ji=-F_ij, F_ii=0. Alors
    (Fg)_i
      =U_i [R_{i+1}L_i - sum_{j<i} T_j L_j]
      =U_i [R_{i+1}L_i+R_i^(q-1)]
      =g_i^(q-1) U_i^q.
La seconde égalité télescope car T_j L_j=R_j^(q-1)-R_{j+1}^(q-1) et R_1=0. Aucun inverse de polynôme. Noter B_j=g_j^(q-1), S'=diag(B)S(r). Ainsi S'=Fg, coût O(s+m^2+m log q+l). Pour q=2, L_i=1 et F_ij=U_i U_j; la symétrie hors diagonale est bien une matrice alternée en caractéristique 2. Ceci est le mécanisme nouveau par rapport au transport précédent : le cycle restant, qu'on ne savait pas remplir, est maintenant rempli par une identité universelle.

## 3. Retour au cycle initial pour une liste arbitraire contenant les a_i
Poser x^(i)=(r_1,...,r_i,x_{i+1},...,x_n). Pour tout circuit A, d_i A=(A(x^(i-1))-A(x^(i)))/a_i, calculé sans division comme dans la note précédente : d_i x_i=c_i, autres entrées et constantes zéro; d_i(uv)=u^- d_i v+v^+ d_i u. Un passage par porte par i, avec deux spécialisations. Écrire g^i=g(x^(i)), S^i=S(x^(i)). Soit e_i le vecteur unité de longueur m. Définir A_i=Id-sum_{k<=i} e_k(d_k g)^T. Alors g^T A_i=(g^i)^T, A_0=Id. Les vecteurs A_i S^i sont des cycles.
Pour v_i=A_{i-1} d_i S, la règle du produit donne
    (g^(i-1))^T d_i S + (d_i g)^T S^i=0.
D'où
    A_i S^i - A_{i-1} S^(i-1)
       = -a_i v_i - e_i(d_i g)^T S^i
       = (e_i v_i^T-v_i e_i^T)g.
Poser K=sum_{i=1}^n(e_i v_i^T-v_i e_i^T), alternée. Alors A_n S(r)-S=Kg.

Pour j=1,...,m définir
    V_j=(1-B_j)e_j-sum_{i<=n} e_i d_i g_j.
C'est une syzygie puisque g_j-g_j(r)=sum a_i d_i g_j et g_j(r)=g_j^q. Pour j<=n, V_j=0 (seul d_j g_j=1-B_j est non nul). Et
    A_n S(r)-S'=sum_j V_j S_j(r).
Par conséquent
    S=(F-K)g+sum_j V_j S_j(r).
Toutes les matrices sont alternées même en caractéristique 2. Le calcul de tous les d_i coûte O(n(s+l)); chaque v_i coûte O(im) par produits scalaires partagés, assemblage de K O(nm), de F O(m^2); calcul des puissances et c_i O((m+n) log q). Les W_j=S_j(r) sont calculés par un seul circuit partagé. Les V_j ne dépendent pas du cycle S. Cette représentation est une combinaison compacte d'un système explicite de générateurs du module des syzygies (Koszul et V_j), non un système de base libre.

## 4. Cas séparé : borne plus fine
Pour les seuls a_i, A_i est diagonal (entrées B_j=a_j^(q-1) pour j<=i, sinon 1). Ainsi K_ij=d_i S_j-B_i d_j S_i pour i<j, exactement le transport de la note précédente. V_j=0 et S=(F-K)a. Coût O(ns+n^2+n log q), sans matérialiser aucune matrice dense à chaque étape. Pour deux coefficients Q,Q' avec la même cible, S=Q'-Q donne la matrice de transport. Pour n=1, S=0 puisque l'anneau est intègre.

Pour des définitions d'extension z_j-h_j(X,z_<j), passer à w_j=z_j-h_j par automorphisme triangulaire à circuits partagés (comme note précédente); les générateurs deviennent b_i(X), w_j. La version séparée s'applique alors, puis retour dans les coordonnées originales. Pour des axiomes additionnels dans F_q, la version générale s'applique après changement de coordonnées. Pour une liste redondante, on ne prétend pas que les seules syzygies de Koszul suffisent : V_j sont nécessaires en général.

## 5. Tentatives et limites
La contraction classique par réduction x_i=0,1 crée deux branches à chaque coordonnée; une contraction par le champ de vecteurs b_i/(2x_i-1) d/dx_i introduit des dénominateurs et l'inversion d'un opérateur non maîtrisée. Une déformation vers les générateurs linéaires, suivie d'une troncature en degré, ne donne qu'un résidu de degré élevé (pas d'annulation exacte). Frobenius permet d'éviter à la fois la normalisation canonique et ces inversions, grâce au remplissage universel du cycle déformé.
Caractéristique zéro : l'additivité des puissances échoue déjà avec T_1=t,T_2=-t et q=2, où sum T_i^2=2t^2. Le mécanisme ne s'y transfère pas. Corps imparfaits : le passage à la clôture parfaite est possible, mais la descente de circuits sans explosion n'est pas démontrée. Cas q fixe : si les degrés des entrées sont bornés polynomialement, les degrés du remplissage aussi (substitutions de degré q et produits de degré polynomial); si q varie, seule la borne en taille logarithmique en q est affirmée, pas une borne en degré logarithmique. Le modèle autorise toutes les constantes du corps; en modèle sans constantes arbitraires il faut compter le coût de leurs racines.
Il s'agit d'une construction sur promesse de syzygie formelle; aucun algorithme déterministe de test d'identité n'en résulte. Le remplissage ne construit pas un premier certificat pour une CNF insatisfaisable. Ce n'est pas une borne inférieure IPS, et ne franchit pas les barrières de relativisation, preuves naturelles, algébrisation. Le verrou initial est résolu dans le domaine indiqué; le prochain verrou est la caractéristique zéro, ou une obstruction de complexité à l'obtention du premier représentant (plutôt qu'au déplacement entre deux représentants compacts).

## 6. Contrôles effectués
Python/SymPy, seed 20261222, script ips_frobenius_syzygy_check.py. 18 cas symboliques sur F_2,F_3,F_5 (72 composantes), générateurs booléens et variante avec un générateur linéaire, liste avec axiome supplémentaire, modes incluant des combinaisons de V_j et de Koszul. Quotients exacts et égalités de polynômes, pas seulement évaluations. 288 cas par évaluation de DAG (1146 composantes, 545 évaluations d'un générateur de base à zéro) sur F_2,F_3,F_5,F_7,F_101,F_65537 et F_4; F_4 testé avec q=4 et avec q=2 et racines des coefficients. Vérifié le cycle de départ, chaque V_j, le remplissage Frobenius et le retour, sans division aux points singuliers. Tous les contrôles exécutés ont réussi. Les cycles tests sont construits à partir de syzygies connues; ce ne sont ni une preuve ni une exploration exhaustive. lean/lake absents dans l'environnement : aucune compilation Lean.
