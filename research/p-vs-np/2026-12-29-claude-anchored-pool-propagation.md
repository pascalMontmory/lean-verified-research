# 29 décembre 2026 — Propagation ancrée des erreurs dans les compactions signées récursives

Statut : preuve mathématique écrite ci-dessous ; tests exacts exécutés séparément ; non compilée en Lean, nouveauté bibliographique non établie. Hors catalogue des preuves formelles. Texte original CC BY 4.0, script original Apache-2.0 selon LICENSING.md. Parent observé bd0b7f4bdf57dd3d28434b5c450b78afdd422338. Aucun nouveau minorant général.

## Difficulté unique

Suite de marked-mode-amplification : une erreur arbitraire, même symétrique, peut être amplifiée exponentiellement par le pool. Mais l'erreur réellement produite par la récursion de Conversion n'est pas arbitraire. La conjecture testée est qu'il existe une classe d'erreurs stable sous le pool, dont la propagation peut être contrôlée sans payer 10N bits de précision à chaque étape. Résultat positif pour la récursion avec évaluation terminale exacte : on conserve une décomposition en interactions ancrées, pondérées par les erreurs locales. Ce n'est pas une borne sous-exponentielle pour la norme uniforme de l'opérateur. Aucun changement de circuit ni de témoins n'est nécessaire pour ce raffinement de l'analyse.

## 1. Modèle exact et lemme de propagation

Soit G un multigraphe biparti à N gauches et M droits, degré gauche <= d. Poser a=2^d. Les sélections p injectives à droite, leur support gauche C(p), la première arête sélectionnée f_p(j) de chaque j de C(p), et les modes B inclus dans C(p), sont exactement ceux de Construction rem:pool de selections.tex. Pour un alphabet X avec 0 distingué, I,R:X -> R (réels), I(0)=R(0)=1, |I|<=1, |I-R|<=delta, poser Delta=I-R. L'opérateur linéaire T_R agit sur une fonction F de M arguments par

    T_R F(x)=sum_(p injective) sum_(B subset C(p))
        (-1)^(|p|+|B|) prod_(j notin B) R(x_j) F(y),
    y_(f_p(j))=x_j pour j in B, y_v=0 sinon.

Supposer une décomposition ancrée de F :

    F(y)=sum_(A subset [M]) H_A(y_A) prod_(v notin A) I(y_v),             (1)

avec H_A nul dès qu'un de ses arguments vaut 0 (condition vide pour A vide) et |H_A|<=h(|A|). Toute F possède une telle décomposition unique par inclusion-exclusion : H_A(y_A)=sum_(L subset A) (-1)^(|A|-|L|) F(y^L) prod_(v in A minus L) I(y_v), où y^L est nul hors de L. Aucune division par I, valable même si I s'annule.

Alors T_R F a une décomposition de même forme sur les gauches, dont les coefficients H'_U satisfont

    |H'_U| <= a^u sum_(s=0)^u binom(u,s) delta^(u-s) h(s), u=|U|,      (2)

avec h(s)=0 pour s>M.

Preuve. Pour p fixé, un terme H_A de (1) n'est non nul que si A est inclus dans f_p(B), par ancrage. Comme f_p est injective sur C=C(p), A=f_p(S) pour un unique S inclus dans C, et les modes autorisés sont B contenant S. Les sources S sont donc forcées en mode 1. Les autres sources de C donnent, en sommant les deux modes, R-I=-Delta, tandis que hors de C le facteur est R. Le résultat est, au signe près,

    H_(f_p(S))(x_S reordonne) prod_(j in C minus S) Delta(x_j)
       prod_(j notin C) R(x_j).

Développer chaque R hors de C en I-Delta. Chaque terme a maintenant la forme (1) sur les gauches avec support U contenant C et S, et u-s facteurs Delta. Il est ancré puisque Delta(0)=0. Pour U et S fixés, le nombre de p possibles avec C inclus dans U est au plus 2^(d u)=a^u (sous-ensembles des arêtes issues de U, sans même imposer l'injectivité) ; le choix de Delta hors de C est imposé par U. Additionner sur les binom(u,s) choix de S et utiliser |Delta|<=delta. QED écrit. Cette estimation conserve la localisation des erreurs, y compris si elles dépendent des emplacements droits et pas seulement de leur occupation.

## 2. Source des erreurs et composition exacte

Soit une chaîne G_i, i=0..T-1, N_i gauches et N_(i+1) droits, degré <=d, un même I et des R_i normalisés comme ci-dessus, delta_i bornant leurs erreurs locales. Écrire P_i^exact(x)=prod_(j=1)^N_i I(x_j). Supposer que les sommes de signes c_A des sélections de support A valent 1 pour |A|<=t_i. Le résultat de pool-stopping-precision donne

    E_i=T_i P_(i+1)^exact-P_i^exact
       =sum_(U non vide) (-1)^|U| q_U prod_(j in U) Delta_i(x_j)
                                       prod_(j notin U) I(x_j),
    q_U=prod_(v droit)(1-d_U(v)).

Indépendamment de la formule q_U, le coefficient vaut sum_(A subset U) (-1)^(|U|-|A|) c_A ; il s'annule pour 1<=|U|<=t_i et son module est <=a^|U| car |c_A|<=(a-1)^|A|. Donc la source E_i satisfait (1) avec h_i(u)=(a delta_i)^u pour u>t_i et 0 sinon.

Définir F_T=P_T^exact et F_i=T_i F_(i+1). Par linéarité,

    F_0-P_0^exact=sum_(j=0)^(T-1) T_0 ... T_(j-1) E_j.                (3)

Ce développement est de l'analyse, PAS une proposition de calcul explicite des termes exponentiellement nombreux.

Pour une source E_j, appliquer (2) en remontant. Une enveloppe de la forme
    h(u)=sum_(s>t_j) binom(u,s) B^s D^(u-s)
est envoyée sur une enveloppe de même forme avec B'=aB, D'=a(D+delta_i). En effet, binom(u,r)binom(r,s)=binom(u,s)binom(u-s,r-s), puis le binôme ordinaire. Partir de B=a delta_j, D=0 à la couche j. À la couche 0,

    B_j=a^(j+1) delta_j,
    D_j=sum_(i=0)^(j-1) a^(i+1) delta_i.

La sommation des composantes ancrées, en utilisant |I|<=1 et la même identité binomiale, donne finalement

    |F_0-P_0^exact| <=
       sum_(j=0)^(T-1) sum_(s>t_j)^N_0
          binom(N_0,s) B_j^s (1+D_j)^(N_0-s).                       (4)

Cette borne dépend de l'ordre des interactions réellement produites par la récursion. Elle ne s'applique pas à un F_T arbitrairement perturbé sans contrôler sa décomposition.

## 3. Application quantitative à Conversion

Dans la construction de Claude, d=8, a=256, d0=2^35, N_i=N/2^i en utilisant les capacités J_i et le bourrage des emplacements manquants par 0 ; t_i=floor(N_i/d0). Prendre delta_i=2^(-P*2^i), P>=64, comme dans la progression de précision de Conversion. Les tables éventuelles sont incluses dans l'argument de I, qui reste la même fonction à chaque étape ; les indicateurs garantissent I(0)=R_i(0)=1. La dernière couche est évaluée exactement.

Pour s>t_j, N/s<d0 2^j. Comme binom(N,s)<=(eN/s)^s et e<4,

    binom(N,s) B_j^s <= q_j^s,
    q_j=2^(-P*2^j+9j+45)<=2^(-(P-45)*2^j)<=1/2.

La deuxième inégalité suit de 9j+45<=45*2^j. Donc la somme sur s est <=2*2^(-(P-45)*N/d0). De plus D_j<=2a*2^-P (les termes successifs ont un ratio <=1/2), et log2(1+D_j)<=2D_j<=4a*2^-P<=1/d0. Appliquer (4) :

    |F_0-P_0^exact| <= 2T * 2^(-(P-46)*N/d0).                       (5)

Pour une erreur cible 2^-Gamma, il suffit donc de P>=max(64,46+(d0/N)(Gamma+log2(2T))), en arrondissant vers le haut. Ce raffinement remplace la pénalité additive 10 J_i+2 par étape dans l'analyse de Conversion par une perte de 46 N/d0 bits plus log2(2T) dans l'exposant final, par rapport à PN/d0. La borne reste exponentielle en N pour une précision locale fixe : elle ne contredit pas marked-mode-amplification. Elle ne modifie pas les coûts de gates/variables de Step 5, n'implique pas que les paramètres de l'oracle de lookup puissent réellement être abaissés au-dessous de ceux de sa définition, et ne supprime pas le terme Gamma_0=w+129ln2^m 2^k+n, qui provient du nombre de termes et reste dominant dans la preuve. L'amélioration n'est donc pas un nouvel exposant de minorant.

## 4. Tentatives distinctes et verrou

(a) Norme uniforme seule : échec démontré dans marked-mode-amplification (même pour erreur symétrique et unilatérale). (b) Conservation stricte de l'ordre de chaque interaction : fausse, même pour N=2, M=1 et une arête de chaque gauche vers l'unique droit. Prendre I=1, R(0)=1, R(nonzero)=1-delta, F(0)=0, F(nonzero)=epsilon. Alors T_R F(x)=epsilon([x1!=0]R(x2)+[x2!=0]R(x1)) et sa composante ancrée sur les deux arguments non nuls vaut -2 epsilon delta. Les interactions s'étendent, mais le coût de chaque extension est une erreur locale. (c) La propagation pondérée (2) contrôle justement ces extensions sans supposer de factorisation exacte du produit approché.

Conjecture restante, NON validée : obtenir un mécanisme analogue pour des opérations de transformation de réseaux où un même argument est fusionné avec plusieurs autres ou dupliqué, avec un coût de propagation dépendant des interactions effectivement nouvelles et non de la taille totale. Cela exige de préserver la relation entre les supports ancrés et les sources à travers Saving et les opérations de réhébergement ; notre preuve exige l'injectivité des destinations et ne s'y applique pas automatiquement. Pour dépasser les bornes quasi linéaires, il faut aussi un problème explicite différent du réordonnancement (majorant O(n log n)).

## 5. Tests exacts réellement exécutés

Python 3, Fraction, seed 20261229, script claude_anchored_pool_propagation_test.py livré séparément dans la session. 33 chaînes de deux ou trois pools (tailles jusqu'à 8 -> 4 -> 2 -> 1), 70 graphes au total en incluant le contre-exemple, 1548 sélections, 1599363 termes de modes évalués, 1740 contrôles de coefficients de source par produit des degrés droits indépendant, 2352 contrôles d'interactions propagées, 1536 contrôles de la somme des sources et de la borne finale, 650 contrôles de formes fermées et d'inégalités arithmétiques. Zéros possibles de I, valeurs négatives, arêtes parallèles et niveaux non strictement binaires inclus ; toutes les assertions réussies. Les tests à j<=255 ne construisent pas les grands graphes de Claude. Aucune mesure de circuit, ni compilation Lean.

## 6. Audit de provenance et portée

Mission relue. Branche personnelle exclusive research/p-vs-np ; journal recensé par l'API Contents et relecture ciblée de marked-mode-amplification, pool-stopping-precision, sparse-crossing-defect-repair, dyadic-tail-interactions, weighted-signed-rehosting, recursive-weighted-rehosting ; pas de relecture exhaustive. README, docs/complexity.md, LICENSING.md consultés. Quatre sources Lean intégrales : DirectionObstruction cd142f560d90b36500a2729513aeccdc863dcef1 ; AdaptiveBranchCounterexample 581edc2793977fddac45297f441c8e1f24930e99 ; TransferEncodingObstructions 187268314042a664080c447f4dc2a140f13afde6 ; SparseZeroCutoff c5e8b46b2417942218a5327c97db716f0b132544. Commit historique cee50932184204f31f5347b1e4234f3611c56a98 et son diff relus. Ces modules ne démontrent pas (2).

Claude : https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits ; README racine confirme MIT ou CC0 1.0, matériel tiers exclu. Sept TeX prioritaires récupérés (diagonal fe58bacea7d610b36c2717eeeaedc864ff636745, crossing c5ffc7df780c2f424207183c8bc5c569fd30a3c7, saving bc297a6f7408439b61a6318b90ee5e6b71c3c149, invariant 2cbc186cd6dad95a74692782b93436ea294cfcd1, halving 41ea3683479d840f6d52de5ef8d165841d006a5b, conversion 89bd6ff5b882c7079ed35564f19dd0308d0e32d9, context 72df9d0602eeb72371a07f65afc913d5e46955af). Lecture ciblée des énoncés ; conversion.tex et selections.tex (43eb52ad3cf2567878182a488d83849c12ca4516) relus intégralement. PDF identifié, deux URLs GitHub et raw inaccessibles via web : aucune inspection PDF. Quatre Lean récupérés et déclarations inspectées : Main 27beba2cb492c7ade3aecbf3b598063ac65009b5, DataMovement 77648d81edb1bdabe6f4c1bf9123960d0dddffc2, Predictors b3baa77183f7866417de4e35420002ae51f16b71, Language d11ad80cc80abcf0b684f9e1ded4d5f83c77082b. Aucun sorry/admit/axiom ajouté détecté textuellement dans ces fichiers ; ce n'est pas un audit transitif. README annonce Lean 4.34.1 et propext, Classical.choice, Quot.sound. Lean, Lake, Elan absents de PATH dans cette session. Pas de build ni #print axioms exécuté. La borne annoncée pour un langage de P est n(log n)^c pour tout n assez grand, c>0 non explicité. Saving réduit l'énergie des fils ; Conversion doit compter les portes du terme, non le temps de sommation ; la diagonalisation repose sur un décalage 1/2 modulo les entiers.

Gajesh : https://github.com/Layr-Labs/circuitbreaker-llm-verifier/pull/1152 ; PR du 15 décembre 2026 20:04:21 UTC, fermée non fusionnée, replay 71949bec-ddc8-4933-96ca-42263a7ed15f, tête 6cec711c03c2c0ed2acd857c193e5049b9487b74, huit fichiers soumis sans Lean. bound.json, submission.json, proof.md, transfer.md récupérés, lecture ciblée. B2 exact non uniforme, fan-out et profondeur libres, 16 fonctions binaires, compte les portes ; langage total annoncé NP, témoins <=(N+2)^500, horloge <=(N+2)^10000. Borne annoncée N sqrt(log2 N)/5 ; reste explicite vide, lane_endpoint d'exposant 1. L'approche revendique une dualité exacte sur F2 et un transfert par tables de corps fini ; pas de contrôle d'erreurs réelles analogue à (4). Licence non établie (LICENSE absent au commit). Aucun usage de la capture Valid comme preuve. Pas de validation intégrale de la preuve. Ces deux minorants, même corrects, ne séparent pas P de NP.

Antériorités : décompositions ancrées pondérées, Dick–Gnewuch https://arxiv.org/abs/1210.4223 (analyse numérique, pas même opérateur) ; Asharov et al. Oblivious Parallel Tight Compaction, ITC 2020 DOI 10.4230/LIPIcs.ITC.2020.11 ; Alon–Capalbo unique-neighbor expanders FOCS 2002 et Hsieh et al. STOC 2024 (citations de la note précédente) ; Kabanets et al. Mining Circuit Lower Bound Proofs for Meta-algorithms, CCC 2014 DOI 10.1109/CCC.2014.34 ; Grochow–Pitassi FOCS 2014 et Grochow https://arxiv.org/abs/2306.02184. Recherches ECCC/arXiv/STOC/FOCS/CCC ciblées ; nouveauté non établie, le binôme et l'ancrage sont classiques, la portée visée ici est le contrôle de l'erreur récursive de cet opérateur précis. Aucun franchissement des trois barrières (relativisation, preuves naturelles, algébrisation) établi. IPS exige des identités polynomiales exactes et une extension arbitraire peut ne pas respecter nos supports ancrés ; le contrôle de norme réelle ne constitue ni une identité IPS ni un minorant Extended Frege. La simulation inverse d'IPS par EF est liée aux axiomes PIT. Pas de transfert général revendiqué.
