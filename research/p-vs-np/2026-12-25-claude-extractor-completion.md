# 25 décembre 2026 — Complétion d'extracteur et translations indexées au budget de lignes minimal

Statut : preuve écrite d'un lemme intermédiaire inconditionnel à partir d'un théorème classique publié ; tests exacts exécutés sur des modèles finis ; nouveauté non établie ; aucune compilation Lean. Prose CC BY 4.0, script Apache-2.0. Pas de nouvelle borne inférieure de circuits ou de preuves.

## 1. Difficulté unique

La note anchored-output-multicover distingue le coût conjoint de toutes les sorties de celui d'un décodeur indexé. La note cayley-anchor ne traite pas i=k, n=2Q, Q=2^k, avec le budget de 2k+1 bits de ligne (L=2^i n=2Q²). Pour des translations gamma_j: U={0,1}^{2k+1} -> F2^k, on exige pour tout tuple de listes non vides R_j, de taille maximale r<Q/4,

    X(R) = #{(u,a): a+gamma_j(u) in R_j pour tout j} < nr. (*)

Les additions sont XOR et les lignes sont comptées avec multiplicité. Nous relâchons UNIQUEMENT le nombre de copies, de k+4 à 2^{O(log² k)}. Il n'y a pas d'augmentation du nombre de lignes, ni de bits de site. Le résultat ne préjuge pas du coût O(k polylog k) en portes du décodeur demandé.

## 2. Théorème de complétion (preuve écrite)

Pour tout k suffisamment grand, on peut construire explicitement une famille de D=2^{O(log² k)} translations dont une est identiquement nulle, calculables par requête en temps polynomial en k, avec le budget de 2k+1 bits de ligne, telle que X(R)<nr/4. Plus précisément, pour chaque ensemble S de Q/2 lignes distinctes, il existe une copie où l'image de S a strictement plus de Q/4 éléments.

Ingrédient publié, vérifié au niveau de son énoncé et de la remarque forte : Guruswami–Umans–Vadhan, Unbalanced expanders and randomness extractors from Parvaresh–Vardy codes, JACM 56(4), 2009, théorème 5.14, remarque 5.15 et note 6, pages 20:22–23 (https://salil.seas.harvard.edu/sites/g/files/omnuum4266/files/salil/files/acm2009.pdf ; version antérieure théorème 4.21/remarque 4.22 ; CCC 2007, ECCC TR06-134). Un extracteur fort explicite à erreur epsilon=1/64 extrait, hors graine, l'entropie moins une constante absolue, avec graine b=O(log² k) pour une source de N=2k+1 bits et min-entropie k-1. En tronquant si nécessaire, choisir un entier constant c>=3 et une sortie E(u,j) de p=k-c bits, telle que (j,E(U_S,j)) soit epsilon-proche de l'uniforme au sens de la distance statistique. Ici U_S est uniforme sur S, j uniforme indépendant. Les paramètres cachés ne sont pas explicitement optimisés.

**Compléter les fibres.** Pour chaque j,y de longueur b,p, poser S_jy={u in S:E(u,j)=y}. La taille moyenne des fibres est 2^{c-1}. Appeler bonne une fibre de taille au moins h=3*2^{c-3}. Si une fibre est mauvaise, son déficit de probabilité par rapport à l'uniforme sur (j,y) excède un quart de la probabilité uniforme de ce couple. La somme des déficits est la distance statistique, au plus 1/64. Au moins 15/16 des couples sont donc bons.

Construire une famille de hachages H_tau: F2^N -> F2^c, telle que pour x!=y,

    Pr_tau[H_tau(x)=H_tau(y)] <= (5/4) 2^{-c}.

Construction explicite : m=ceil(log2(8cN)), corps K=F_{2^m}. Pour chaque ligne de la matrice de hachage, prendre deux éléments uniformes indépendants x,y de K et les N bits v_q=<bits(x^q),bits(y)> (q=0,...,N-1). Pour tout vecteur non nul z de N bits, le biais de <z,v> est la proportion de racines du polynôme somme_q z_q X^q, au plus (N-1)/2^m<1/(8c). Le hachage est formé de c lignes indépendantes ainsi construites. La probabilité de collision est au plus 2^{-c}(1+1/(8c))^c <= 2^{-c} exp(1/8) < (5/4)2^{-c}. L'indice tau a 2mc=O(log k) bits. Il n'est PAS stocké dans u. Calcul de K uniforme : tester des polynômes binaires unitaires de degré m par division par tous les unitaires de degré au plus m/2 ; m=O(log k), donc temps polynomial. Le reste de l'évaluation est arithmétique finie de taille polynomiale. Cet ingrédient est AGHP, FOCS 1990/RSA 1992, https://www.wisdom.weizmann.ac.il/~oded/annot/node55.html.

Pour une bonne fibre, choisir h éléments distincts T (choix pour la preuve seulement, aucun calcul de S dans l'algorithme). Le nombre de valeurs distinctes de H_tau(T) est au moins h moins le nombre de paires en collision, puisque chaque classe de taille z perd z-1<=binom(z,2) valeurs. Donc l'espérance en tau est au moins

    h - binom(h,2)*(5/4)*2^{-c}
    >= (3/8 - 45/512)*2^c = (147/512)*2^c.

Poser C_{j,tau}(u)=concat(E(u,j), H_tau(u)), k bits. Les images des fibres de préfixes différents sont disjointes. En faisant la moyenne en j,tau,

    E_{j,tau}|C_{j,tau}(S)| >= (15/16)*(147/512)*2^p*2^c
                             = (2205/8192)*Q > Q/4.

Il existe donc une copie ayant plus de Q/4 images distinctes. Aucune hypothèse de linéarité de E, ni de distribution particulière de S. On n'énumère PAS les fibres pour calculer une sortie.

**Ancrage.** Prendre gamma_0=0, et les gamma_{j,tau}=C_{j,tau}. Pour un a fixé dans R_0, si au moins Q/2 lignes u satisfaisaient toutes les contraintes, choisir S parmi elles de cette taille. Alors C_{j,tau}(S) serait inclus dans R_{j,tau}+a pour chaque copie, de cardinal <=r<Q/4 : contradiction. Pour a hors R_0 aucune ligne n'est admissible. En sommant,

    X(R) <= (Q/2-1)|R_0| < (Q/2)r = nr/4.

D=1+2^{b+2mc}=2^{O(log² k)}. On peut dupliquer des copies si besoin pour satisfaire un nombre minimal. Un index de copie de O(log² k) bits est fourni au décodeur, et une seule destination est calculée. Le caractère explicite de GUV est polynomial en la longueur de sa source et de sa graine ; ainsi le coût en temps est poly(k), et une simulation booléenne polynomiale existe, mais aucun majorant quasi linéaire en portes n'est obtenu ici. QED (écrit, non noyau-vérifié).

## 3. Tentative distincte réfutée : complément fixe

Compléter E(u,j) par le même hachage linéaire H0 de c bits pour toutes les copies ne suffit pas, même pour un extracteur parfait sur les préfixes. Le noyau de H0 contient au moins L/2^c lignes. Prendre toutes les listes égales au sous-espace des mots de k bits dont les c derniers bits sont nuls, y compris R_0. Elles ont taille r=Q/2^c<Q/4. Pour toute ligne du noyau et tout a dans ce sous-espace, toutes les destinations y restent, quel que soit E. D'où X/(nr)>=2^{k-c}, qui viole (*) pour k>=c. Ceci réfute seulement le critère rectangulaire ; une impossibilité effective de capacité n'est PAS déduite dans ce cas, car la taille des listes est trop grande par rapport au facteur de capacité A de la construction. Le problème est la répétition de la même information résiduelle, et non la qualité marginale de l'extraction.

## 4. Intégration conditionnelle au réhébergement signé

Dans recursive-weighted-rehosting, section 3, chaque copie de ligne a b_line=t(i+4) ports, au plus (16t+1)b_line n hôtes de base, degré droit <=2^i et expansion |N(S)| >= (1-1/t)b_line min(|S|,n). Le lemme de pelage pondéré utilise seulement (*) pour les listes des sites occupés, pas le nombre d=i+4 de copies. Avec D copies, B=b_line D ports totaux, A=(16t+1)B, les mêmes inégalités de charges impliquent une arête sûre dans chaque ensemble non vide (pour M'>=8M, W<=2nQM, capacité M't/(t-1)). En effet, si toutes les arêtes sont non sûres, chaque site occupé impose poids >M'n, les listes ont taille <Q/4, et la copie maximisant le nombre r de sites impose W(S)>M'nr, alors que (*) et w<=M' impliquent W(S)<M'nr. L'involution signée conserve donc la somme, sous les hypothèses du lemme précédent.

Pour la première étape i=t=k, le nouveau A vaut 2^{O(log² k)}, et le nouvel indice i_1=ceil(log2 A)=O(log² k), sans hausse de la capacité individuelle hors le facteur k/(k-1). Pour toutes les étapes suivantes, i_j<=i_1, le budget de Cayley-anchor 2(i_j+3)ceil(log2(3k))<=k+i_j+1 est satisfait pour k assez grand, car log³ k=o(k). Reprendre le nombre de copies d_j=i_j+4 et la récurrence précédente, avec t_j=i_j pour i_j>=64 et t_j=2 à l'étape terminale. Le produit des capacités reste <4 fois 8M et les hôtes finaux <=296274n. Le produit des degrés entrants est 2^{sum i_j}=2^{k+O(log² k)} ; le produit des nombres de ports est 2^{O(log² k)} (première étape puis la somme géométrique des i_j). Sous les lemmes écrits antérieurs sur O7/O8/O9 et leurs hypothèses, on obtient donc un facteur de degré 2^{k+O(log² k)} et non 2^k poly(k). Les translations de toutes les couches sont uniformes, mais les graphes de ligne sont encore non uniformes ; aucun calcul des listes inverses n'est fourni, aucune réduction de crossing/saving n'est certifiée. Les coûts des fonctions locales et de la conversion restent à démontrer. Ce compromis ne réalise pas la conjecture complète ; il sépare la difficulté du budget de lignes de celle du nombre de copies.

## 5. Tests réellement exécutés

Python standard, graine 20261225, script tests/claude_extractor_completion_test.py, commit 567d432d61a3a7b59e406a4b1ac09a6a8913955a, blob 57795265e9ada01512da546e73520a2a56515c39 (identique au git hash-object du script exécuté), SHA256 0025c162f374cb96dffdc374e8633563b0bbfb6390257472e44783151508a09b.
- 116 vérifications exactes du nombre de racines et de la probabilité de collision AGHP sur GF(128) ;
- 25 tests de complétion de préfixes équilibrés ou presque équilibrés artificiels, sur domaines miniatures k+1 bits, avec une famille complète de hachages par multiplication de corps ; calcul exhaustif des supports et distance statistique exacte ;
- 495 sous-ensembles de huit lignes parmi douze, contrôle exhaustif d'une famille miniature de translations ;
- 100 rectangles forcés, comptage direct de X, contrôle de l'ancrage ;
- trois contre-exemples de complément fixe sur les vrais domaines saturés k=5,6,7 ; (k,X,nr)=(5,1024,256),(6,8192,1024),(7,65536,4096).
Toutes les assertions réussissent. Le script ne met PAS en oeuvre l'extracteur GUV, ni ne teste ses garanties universelles. Il ne valide pas les coûts du réhébergement entier.

## 6. Audit cumulatif, provenance et portée

Mission relue. Branche initiale b394900f84086a1fa118696a96de444574ec69b9 ; arbre du journal recensé, anchored-output-multicover intégralement relu, cayley-anchor, polynomial-shift-congestion et recursive-weighted-rehosting récupérés et inspectés de manière ciblée ; pas de relecture exhaustive de tout le journal. README, docs/complexity et LICENSING consultés. Commit cee50932184204f31f5347b1e4234f3611c56a98 et son diff (rank-branching) relus. Quatre sources Lean intégralement récupérées sur la branche : DirectionObstruction cd142f560d90b36500a2729513aeccdc863dcef1 ; AdaptiveBranchCounterexample 581edc2793977fddac45297f441c8e1f24930e99 ; TransferEncodingObstructions 187268314042a664080c447f4dc2a140f13afde6 ; SparseZeroCutoff c5e8b46b2417942218a5327c97db716f0b132544. Le résultat ne suppose ni reconstruction par moments/axes, ni égalité de branches non prises, ni marquage scalaire conservant les annulations, ni projection de rang un. Le catalogue est explicitement limité à des résultats restreints.

Claude : https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits ; README racine relu, double licence MIT ou CC0 1.0, matériel tiers exclu. Sept TeX récupérés et inspection ciblée des énoncés/coûts : diagonal fe58bacea7d610b36c2717eeeaedc864ff636745, crossing c5ffc7df780c2f424207183c8bc5c569fd30a3c7, saving bc297a6f7408439b61a6318b90ee5e6b71c3c149, invariant 2cbc186cd6dad95a74692782b93436ea294cfcd1, halving 41ea3683479d840f6d52de5ef8d165841d006a5b, conversion 89bd6ff5b882c7079ed35564f19dd0308d0e32d9, context 72df9d0602eeb72371a07f65afc913d5e46955af. Les quatre Lean Main 27beba2cb492c7ade3aecbf3b598063ac65009b5, DataMovement 77648d81edb1bdabe6f4c1bf9123960d0dddffc2, Predictors b3baa77183f7866417de4e35420002ae51f16b71, Language d11ad80cc80abcf0b684f9e1ded4d5f83c77082b et Statements bb96f48ed64fa3fe3aa8445b9c86ec57ea1212f2 récupérés ; imports et déclarations inspectés. README Lean annonce Lean 4.34.1 et trois axiomes propext, Classical.choice, Quot.sound, pas d'audit transitif indépendant ; aucun sorry/admit explicite repéré dans ces fichiers par recherche textuelle. Le README distingue le manuscrit de la formalisation (mesures et constantes différentes). PDF blob c9a23a3045a8b77f737150d491e11475c74202ab, tentatives raw/GitHub échouées, PDF non inspecté. command -v lean/lake/elan n'a trouvé aucun exécutable ; aucun build ni #print axioms exécuté. Une annonce secondaire de build réussi ne vaut pas exécution locale. Notre construction ne modifie aucun fichier Lean de Claude et n'est pas couverte par sa certification annoncée.

Le modèle Claude est une somme signée dyadique avec approximations possibles ; le coût de conversion en portes, distinct de la charge des fils, est crucial. DataMovement -> Predictors -> Language conduit à une revendication de borne n(log n)^c pour un langage P et toutes grandes longueurs. Context.tex confirme l'algorithme de tri O(N log N) pour ce langage : aucun N^{1+epsilon} pour ce même problème. P inclus P/poly ; une borne superlinéaire pour P n'implique pas P≠NP.

Gajesh : recherche renouvelée UUID 71949bec-ddc8-4933-96ca-42263a7ed15f, SHA 6cec711c03c2c0ed2acd857c193e5049b9487b74, zero remainder, lane projection. Pas de document exact retrouvé ; appels commit dans Gajesh2007/math et superlinear-circuit-bounds renvoient 422. Version distincte https://github.com/Gajesh2007/superlinear-circuit-bounds/tree/3380d1789ba4c56e32ae504e7971a57f5ae09e7e : arbre vérifié, deux PDF, deux TeX, scripts Python, aucun Lean ; licence MIT blob 818ad99def63efcabb9afff9cb350baaffdddb6e. Abstracts des deux TeX relus : paper1 5dfdc2ff43a1ec7081ce6e03e3e2a6f081f0fe29 traite SPACE[O(n)] et ATIME[O(n)] avec grilles exactes F2 ; paper2 8cd70856eaa3c862761f09e7e311d5947043501d revendique un langage P hors n(log n)^sigma pour toutes grandes longueurs. Ces revendications ne sont pas auditées intégralement. P ne découle pas des seules classes de paper1. Borne n sqrt(log2 n)/5 de la soumission exacte non vérifiée ; aucune capture Valid prise comme preuve.

Antériorités : GUV CCC 2007/JACM 2009/ECCC TR06-134 (ci-dessus), AGHP FOCS 1990 ; Ta-Shma–Umans CCC 2012 DOI 10.1109/CCC.2012.25 (perte d'une fraction sous-constante, pas constante absolue) ; Cheng–Wu ECCC TR24-040 révision du 11 mai 2026 (AC0/NC1, fraction constante perdue) ; Xun–Zuckerman CCC 2025 https://doi.org/10.4230/LIPIcs.CCC.2025.6 (graine courte pour taux d'entropie élevé, sortie Omega(k), pas k-O(1)). Recherche arXiv/ECCC/STOC/FOCS/CCC sur dispersers, list recovery à grandes listes et extracteurs à perte d'entropie constante. La construction est une application de techniques classiques, priorité non établie ; une construction plus directe de disperser fort pourrait l'impliquer. Ne pas traiter la borne quasi-polynomiale comme optimale. Grochow–Pitassi FOCS 2014 https://arxiv.org/abs/1404.3820 : EF simule IPS sous hypothèse de preuves EF efficaces des axiomes PIT ; pas de transfert fourni ici.

Barrières : Baker–Gill–Solovay 1975 DOI 10.1137/0204037, Razborov–Rudich ECCC TR94-010, Aaronson–Wigderson STOC 2008/ECCC TR08-005. La construction des translations est une propriété finie d'expansion, pas une propriété naturelle de fonctions décisionnelles ; aucun argument non-relativisant de séparation, aucune extension algébrique d'oracle, aucun franchissement établi. Pas d'implication P vs NP, ni IPS/EF général.

## 7. Conjecture restante

Pour i=k et n=2Q, conserver les 2k+1 bits de ligne, obtenir (*) avec D=k+4 (ou O(k) comme étape intermédiaire), et un circuit à accès par copie j de taille O(k polylog k) calculant gamma_j(u). La complétion prouve la faisabilité au budget de lignes, mais déplace le coût vers les indices de copie. Réduire ce coût sans revenir à un complément fixe ni à la matérialisation conjointe. Même avec un tel décodeur, il faudra les graphes de ligne explicites, le coût des gardes et de la conversion ; le transfert IPS/EF demanderait une extraction de ce décodeur à partir d'un certificat arbitraire, qui n'est pas démontrée. L'objectif de dépasser le quasi-linéaire sur un problème décisionnel exige toujours un autre langage que lookupParity.
