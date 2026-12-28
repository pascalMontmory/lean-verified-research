# 28 décembre 2026 — Compaction signée : amplification exponentielle même pour une erreur symétrique, unilatérale et nulle sur le bourrage

Statut : preuve mathématique écrite, tests exacts exécutés séparément ; non compilée en Lean, nouveauté bibliographique non établie, hors catalogue formel. Prose originale CC BY 4.0, code original Apache-2.0 selon LICENSING.md. Parent observé 2fd39d8d7d34659e7f5caf8af198cc41430588cc. Pas de nouveau minorant général.

## Difficulté unique

La note pool-stopping-precision améliore l'erreur du pool lorsque l'évaluation à droite est exacte. Mais Conversion, étape 4, utilise une amplification 2^(10 J_i) de l'erreur du produit à droite. Peut-on remplacer ce facteur par 2^o(N) si l'erreur est symétrique, unilatérale, nulle sur le bourrage et nulle pour les faibles occupations ? Non pour cette classe, même avec des approximations locales exactes. L'obstruction suivante vaut pour TOUS les graphes satisfaisant le lemme des sélections signées, pas seulement un graphe mal choisi. Elle vise directement la stabilité de la compaction itérée, non un test de moments de la fonction cible.

## 1. Théorème écrit : amplification par marquage des modes

Soient N sommets gauches, M<=N/2 sommets droits, un multigraphe biparti fini, et t entier, 1<=t<=M. Les arêtes parallèles sont distinctes. Une sélection p est injective à droite ; A(p) est l'ensemble des gauches touchés. On suppose que pour tout A de taille au plus t,

    sum_(p:A(p)=A) (-1)^(|p|+|A|) = 1.                                  (S)

Cette propriété est celle de selections.tex pour t=floor(N/d0), d0=2^35, sur les graphes de compaction pleins (prendre N pair suffisamment grand, par exemple k=0). Chaque choix de mode B subset A(p) envoie l'argument de chaque j de B par sa première arête sélectionnée. L'injectivité donne exactement |B| emplacements occupés si tous les arguments gauches sont un même mot non nul x. Les autres emplacements ont l'argument zéro. Prendre I(y)=R(y)=1 pour tout y, y compris 0. Le signe du terme est (-1)^(|p|+|B|), exactement comme dans Construction rem:pool. Notons T_G(F) la somme signée avec F évalué sur les M arguments droits au lieu de leur produit exact. Alors T_G(1)=1 : pour p non vide, la somme des signes sur B est (1-1)^|A(p)|=0 ; le choix vide donne 1.

Pour tout epsilon dyadique dans (0,1], choisir L=ceil(log2 binom(M,t)), et définir sur TOUTES les listes de M arguments

    F(y_1,...,y_M) = 1 - epsilon * 2^(-L) binom(m(y),t),
    m(y)=nombre d'arguments non nuls ; binom(m,t)=0 si m<t.

F est symétrique sous toute permutation, 1-epsilon<=F<=1, exacte pour m<t (y compris tous les arguments nuls), et dyadique. Elle ne dépend ni du routage ni du graphe. Pourtant sur l'entrée où tous les gauches reçoivent x non nul,

    T_G(F)-T_G(1) = -epsilon * 2^(-L) binom(N,t).                          (1)

Preuve. Dans le développement de T_G de binom(m,t), interpréter binom(|B|,t) comme le nombre de sous-ensembles marqués S subset B de taille t. Intervertir les sommes finies sur S,p,B. Pour S fixé et p tel que S subset A(p), la somme des signes sur les B contenant S est

    (-1)^(|p|+t) (1-1)^(|A(p) minus S|).

Elle vaut zéro à moins que A(p)=S. Dans ce dernier cas elle vaut (-1)^(|p|+t). La somme sur ces p vaut 1 par (S). Chacun des binom(N,t) marquages contribue donc exactement 1. Cela prouve (1), sans hypothèse sur le degré, la géométrie des arêtes ou leurs symétries.

Puisque 2^L <= 2 binom(M,t) et binom(N,t)/binom(M,t)=prod_(i=0)^(t-1)(N-i)/(M-i) >= (N/M)^t >= 2^t,

    |T_G(F)-1| >= epsilon * 2^(t-1).                                     (2)

Pour t=floor(N/2^35) et N grand, c'est 2^Omega(N) fois epsilon, bien que la constante soit très petite. La version rationnelle avec dénominateur binom(M,t) donne exactement le facteur binom(N,t)/binom(M,t). Le choix dyadique ci-dessus évite toute division non dyadique. L'assertion de stabilité uniforme sous les quatre propriétés énoncées est donc fausse.

Cette erreur n'est pas une boîte noire arbitraire : le numérateur est un compte de sous-ensembles de t emplacements actifs. Une description locale peut deviner M bits de marquage et tester leur compatibilité et leur cardinal ; on ne revendique pas que sa réalisation au dénominateur imposé satisfait les budgets précis de Conversion. En particulier, F n'est pas affirmé être le résultat de la compaction récursive réelle de Claude. Avec I=R=1, on pourrait simplement calculer le produit exactement. Le contre-exemple réfute une hypothèse insuffisante de régularité, pas le théorème de Claude ni toute amélioration possible.

## 2. Une direction positive, distincte, et son verrou

Si au contraire F factorise EXACTEMENT en un produit de M valeurs J(y_v), avec J(0)=1, |J|<=1 et sup_y |J(y)-I(y)|<=eta, alors T_G(F) est précisément le pool ayant J comme valeur exacte et R comme approximant. Appliquer le résultat de pool-stopping-precision : en notant delta=sup|I-R|, d le degré gauche maximal et s0 le plus petit ensemble bloquant, l'écart de T_G(F) au produit des I est au plus

    N eta + sum_(s=s0)^N binom(N,s) [2^(d/2)(delta+eta)]^s.

En effet, l'identité de la note précédente donne le second terme pour le couple J,R, puis télescoper les N produits de J et I (facteurs bornés par 1) donne N eta. Ce critère factorisé peut être étendu aux mélanges signés de tels produits dont les poids totalisent 1, en multipliant le majorant par la norme l1 des poids. Ce n'est pas une construction de petit circuit : il manque une décomposition uniforme, de norme l1 sous-exponentielle, avec erreur locale suffisamment petite, conservant le bourrage, et stable sous l'itération à coût O(l_J 2^o(J)) par hôte et O(l_J) témoins. Le contre-exemple (1) montre pourquoi on ne peut remplacer cette condition par la seule symétrie et exactitude sur les petites occupations. Conjecture à tester, NON validée : les approximants de lookup réellement construits dans Conversion admettent une telle représentation avec un budget compatible. Ne pas supposer que le mélange se factorise à nouveau après une compaction.

## 3. Tests exacts réellement exécutés

Python 3, seed 20261228, script claude_pool_amplification_test.py fourni séparément dans la session. Évaluateur indépendant : pour chaque sommet droit énumérer absence d'arête ou une arête incidente distinguée, puis toutes les parties B du support gauche. Additionner les signes par nombre d'arguments actifs et séparément par support de p. Contrôler l'identité de marquage pour chaque t=1..M, puis (1) et (2) quand (S) tient. 93 graphes, dont 12 de degré gauche exactement 8 avec arêtes parallèles ; 339203 sélections, 3339497 choix de modes, 271 identités de marquage, 95 contrôles dyadiques admissibles, et 32 inégalités binomiales exactes à N=2^35 t, t=1..32 (pas de construction de ces grands graphes). Toutes les assertions ont réussi. L'exemple 8..15 de la note précédente est inclus. Aucun Lean, Lake, Elan dans PATH. Pas de compilation ni de mesure de circuit.

## 4. Audit des sources, antériorités, limites

Mission relue. Branche personnelle exclusive research/p-vs-np ; arbre au parent recensé (162 chemins sous research/p-vs-np, dossier compris), dernière note pool-stopping-precision relue, relecture ciblée de coherent-period-adic-diagonal et succinct-list-diagonal, pas de relecture exhaustive. README, docs/complexity.md, LICENSING.md récupérés. Quatre sources Lean récupérées avec inspection ciblée des déclarations : DirectionObstruction cd142f560d90b36500a2729513aeccdc863dcef1 ; AdaptiveBranchCounterexample 581edc2793977fddac45297f441c8e1f24930e99 ; TransferEncodingObstructions 187268314042a664080c447f4dc2a140f13afde6 ; SparseZeroCutoff c5e8b46b2417942218a5327c97db716f0b132544. Commit historique cee50932184204f31f5347b1e4234f3611c56a98 retrouvé et diff inspecté. Ces obstructions antérieures concernent notamment la perte de dépendance adaptative et l'annulation après changement d'encodage ; elles ne démontrent pas (1).

Claude : https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits ; licences MIT et CC0 retrouvées au commit. Sept TeX prioritaires récupérés, lecture ciblée ; selections.tex 43eb52ad3cf2567878182a488d83849c12ca4516 et conversion.tex 89bd6ff5b882c7079ed35564f19dd0308d0e32d9 examinés intégralement, notamment modes, injectivité, bourrage I(0)=1 et Gamma_(i+1)=Gamma_i+10J_i+2. Saving est une réduction exacte de l'énergie et Halving a des coûts de témoins et de portes ; on ne confond pas taille par terme et temps d'évaluation. Les quatre Lean prioritaires récupérés et inspection des déclarations : Main 27beba2cb492c7ade3aecbf3b598063ac65009b5, DataMovement 77648d81edb1bdabe6f4c1bf9123960d0dddffc2, Predictors b3baa77183f7866417de4e35420002ae51f16b71, Language d11ad80cc80abcf0b684f9e1ded4d5f83c77082b. Aucun sorry/admit/axiom trouvé textuellement dans ces quatre fichiers, pas un audit transitif. README annonce Lean 4.34.1 et propext, Classical.choice, Quot.sound ; non revérifié. PDF identifié, URLs GitHub et raw inaccessibles via web, donc aucune analyse de PDF. Source annonce un langage P et une borne n(log n)^c pour tout n assez grand, c>0 non explicité, avec variantes prédiction et quantique ; context.tex donne un majorant O(n log n) pour le langage particulier.

Gajesh : https://github.com/Layr-Labs/circuitbreaker-llm-verifier/pull/1152 ; PR du 15 décembre 2026, 20:04:21 UTC, fermée non fusionnée, replay 71949bec-ddc8-4933-96ca-42263a7ed15f. Commit https://github.com/Layr-Labs/circuitbreaker-llm-verifier/commit/6cec711c03c2c0ed2acd857c193e5049b9487b74 vérifié, huit fichiers sans Lean. bound.json et proof.md via diff ; autres six sources récupérées et inspection ciblée. Le modèle B2 exact non uniforme, fan-out et profondeur libres, compte les portes, et le langage universel est NP avec témoins <=(N+2)^500 et horloge <=(N+2)^10000. Garantie annoncée N sqrt(log2 N)/5 ; reste vide dans bound.json, lane_endpoint d'exposant 1. La preuve passe par une dualité de sommes exactes sur F2, des graphes de comparaison et une compression conditionnelle de traces, pas par l'amplification réelle de Claude. Aucun transfert automatique de (1) vers ce modèle. Licence de la soumission non établie (LICENSE absent à ce commit). Capture Valid, scores et vérification de format ne constituent pas une preuve. Pas de validation intégrale du manuscrit. Les deux bornes, même correctes, sont compatibles avec P=NP.

Antériorités : Alon–Capalbo, Explicit unique-neighbor expanders, FOCS 2002 DOI 10.1109/SFCS.2002.1181884 ; Hsieh et al., Explicit Two-Sided Unique-Neighbor Expanders, STOC 2024 DOI 10.1145/3618260.3649705 ; Kabanets–Kolokolova, Compression of Boolean Functions, ECCC TR13-024 https://eccc.weizmann.ac.il/report/2013/024/ ; Oliveira, Algorithms versus Circuit Lower Bounds, ECCC TR13-117 ; Sum-Of-Squares Lower Bounds for the Minimum Circuit Size Problem, CCC 2023 (résumé retrouvé, pas d'audit PDF) ; Grochow–Pitassi, FOCS 2014 https://arxiv.org/abs/1404.3820 ; Grochow https://arxiv.org/abs/2306.02184 ; Aaronson–Wigderson, STOC 2008 (algébrisation). Recherches ECCC/arXiv/STOC/FOCS/CCC effectuées, pas de revendication d'originalité : le marquage et l'annulation sont classiques, la conséquence pour la stabilité de ce pool est le résultat de cette session.

Le calcul est purement local et ne démontre aucun franchissement de la relativisation, des preuves naturelles ou de l'algébrisation. IPS exige des identités polynomiales exactes, et la simulation d'IPS par EF est liée aux axiomes PIT. L'amplification réelle n'est pas un minorant IPS ; une extension arbitraire peut directement calculer le numérateur de F sans respecter cette représentation en modes. Aucun transfert aux extensions arbitraires établi. Pour dépasser les bornes quasi linéaires, il faut toujours un autre problème explicite que le réordonnancement de Claude et un mécanisme global de halving à coût maîtrisé.
