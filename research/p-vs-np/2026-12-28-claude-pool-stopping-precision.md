# 28 décembre 2026 — Compaction signée : spectre exact des défauts et précision pondérée des ensembles bloquants

Statut : preuve mathématique écrite ci-dessous ; résultats d'énumération séparés ; non compilé en Lean, nouveauté bibliographique non établie. Hors catalogue formel. Texte original CC BY 4.0, script original Apache-2.0 selon LICENSING.md. Parent observé 81aa95c407f2cba1b05c077cb7a2158602ebb4bc. Pas de nouveau minorant général.

## Difficulté unique

Les notes sparse-crossing-defect-repair et rankless-lane-butterfly corrigent des facteurs entiers en transportant les rares arguments de remplacement. Claude possède déjà dans selections.tex une autre compaction, par sélections injectives signées sur graphe à degré borné, sans rang global. Peut-on caractériser exactement les défauts de cette seconde méthode et supprimer une part de la perte de précision sans augmenter le nombre de variables locales ? Ne pas confondre les approximations réelles de Conversion et les congruences entières des notes précédentes.

## 1. Théorème écrit : développement des défauts par ensembles bloquants

Soit G un graphe biparti fini de N sommets gauches J et de sommets droits K, éventuellement avec arêtes parallèles distinguées. Une sélection p est un ensemble d'arêtes, au plus une incidente à chaque sommet droit, sans restriction de cardinal à gauche. A(p) est l'ensemble des sommets gauches touchés. Pour chaque j, I_j est la valeur exacte, R_j l'approximant, D_j=I_j-R_j. Le pool exact (évaluation exacte aux sommets droits, comme dans lem:pool) est

    Q = sum_p (-1)^(|p|+|A(p)|) prod_(j in A(p)) D_j prod_(j notin A(p)) R_j.

Poser d_B(v)=nombre d'arêtes de B vers v, q_B=prod_(v in K)(1-d_B(v)). Appeler bloquant tout B non vide tel qu'aucun d_B(v) ne vaut 1. Ce sont les stopping sets classiques des graphes de Tanner.

Identité formelle dans tout anneau commutatif :

    Q - prod_j I_j = sum_(B non vide) (-1)^|B| q_B prod_(j in B) D_j prod_(j notin B) I_j.       (1)

Preuve. Pour A fixé, soit c_A la somme des signes des sélections dont l'ensemble touché est exactement A. En autorisant une sélection quelconque dont les sources sont dans B, la somme de (-1)^|p| se factorise indépendamment sur les sommets droits : à v, une possibilité vide de poids 1 et d_B(v) possibilités de poids -1. Elle vaut q_B. Par inclusion-exclusion imposant que tout sommet de A soit touché, c_A=sum_(B subset A)(-1)^|B| q_B. Développer Q selon A puis intervertir les deux sommes finies. Pour un B fixé, les choix A\B donnent prod_(j notin B)(R_j+D_j)=prod_(j notin B) I_j. B vide donne prod I. QED écrit. Toutes les contributions non bloquantes disparaissent exactement, sans supposer de symétrie des entrées.

Conséquence réelle. Soit d le degré gauche maximal, s0 la taille du plus petit ensemble bloquant (infini s'il n'en existe pas). Si |I_j|<=1, |D_j|<=2^-p0, alors |q_B|<=2^(d|B|/2) puisque |1-k|<=2^(k/2) pour tout entier k>=0 (vérification k<=4, induction par k+2 pour k>=3). Donc

    |Q-prod I| <= sum_(s>=s0) binom(N,s) 2^(-(p0-d/2)s).
    Si theta=(e N/s0)2^(d/2-p0)<1 : |Q-prod I| <= theta^s0/(1-theta).

Utiliser binom(N,s)<=(eN/s)^s puis la série géométrique. Si aucun bloquant, l'erreur est nulle. Le lemme de Claude garantit s0>N/d0. Sa majoration 2^(10N+1-E), E<=p0 N/d0, ne tient pas compte de ces annulations. Ici l'exposant de perte pour le pool exact est de l'ordre s0(log2(eN/s0)+d/2), au lieu de majorer uniformément par 10N. Ce raffinement ne réduit pas automatiquement le facteur 2^(10N) d'amplification d'une approximation du produit aux sommets droits lors des itérations : (1) exige précisément l'évaluation exacte à droite. Pas de modification du nombre de sélecteurs ni des transports de la construction originale.

## 2. Critère dyadique nécessaire ET suffisant

Pour h>=1 et q_B non nul, noter v2(q_B) la valuation de l'entier q_B (v2(-x)=v2(x)). Définir

    delta_h(G)=min_(B bloquant) [h|B|+v2(q_B)]

avec min vide = +infini. Alors Q=prod I modulo 2^tau pour TOUS les I_j,R_j entiers avec D_j divisible par 2^h si et seulement si tau<=delta_h(G).

Suffisance par (1), terme par terme. Nécessité : fixer I_j=1 et, pour chaque S, choisir D_j=2^h si j dans S, 0 sinon. L'erreur E(S) est la somme sur B inclus dans S des coefficients a_B=(-1)^|B| q_B 2^(h|B|) (B non vide). Si toutes les E(S) sont multiples de 2^tau, l'inversion de Möbius sur les sous-ensembles donne la même divisibilité de chaque a_B. Donc tau<=delta_h. Cette preuve ne suppose ni entrées identiques ni indépendance probabiliste. Elle vaut coefficient par coefficient après substitution dans un anneau commutatif dès que D_j appartient à 2^h R ; la nécessité est formulée sur Z.

Exemple de compression 8 vers 4 : les voisinages gauches, encodés en masques à 4 bits, sont 8,9,10,11,12,13,14,15. Tous sont distincts et non vides, donc aucun bloquant de taille 1 ou 2. Chaque triple a degré 3 sur le quatrième sommet droit ; s'il est bloquant, v2(q_B)>=1. Pour B={11,13,14}, les degrés sont (2,2,2,3) et le coefficient signé vaut -2. Pour toute taille >=4, h|B|>=4h>=3h+1. Ainsi delta_h=3h+1 pour tout h>=1, alors que le seuil par pelage seul donne 3h. Le témoin I=1 et D=2^h exactement sur ce triple donne une erreur -2^(3h+1), qui devient -1/2 à l'échelle tau=3h+2. Attention : les I,R entiers de ce témoin ne sont pas des approximants réels normalisés de Conversion.

Deux voies écartées : (i) traiter tous les bloquants comme des erreurs de valuation nulle perd le bit supplémentaire de cet exemple ; (ii) supposer qu'un graphe de compaction qui possède un voisin impair à certains endroits élimine tous les défauts est faux, comme le témoin ci-dessus le montre. Sans règle globale, la seule parité ne donne pas une égalité entière.

Limite générale de ce mécanisme : si s0 est fini, choisir B de taille s0. On a v2(q_B)<=log2|q_B|<=d s0/2. Donc

    h s0 <= delta_h <= (h+d/2)s0.

À degré gauche fixé, le gain relatif par rapport à h s0 est au plus d/(2h), qui tend vers zéro quand la précision locale augmente. Cette inégalité concerne CE pool signé, pas une borne générale sur les circuits. Elle exclut d'obtenir un gain polynomial d'échelle par la seule valuation des coefficients du pool à degré fixe.

## 3. Tests exacts réellement exécutés (pas de Lean)

Script autonome claude_pool_stopping_precision_test.py, Python 3, seed 20261228. L'évaluateur indépendant énumère pour chaque sommet droit l'absence d'arête ou une arête incidente, construit A(p), calcule le signe puis soustrait prod I. Il ne fait pas appel à (1). 100 comparaisons rationnelles exactes sur graphes de 3 à 8 sommets gauches ; 7800 évaluations entières sur tous les supports des graphes testés, vérifiant le module exact prédit et l'existence d'une erreur non nulle au module suivant. Douze témoins explicites pour h=1,...,12.

Recherche exhaustive finie : parmi les C(15,8)=6435 familles de 8 voisinages non vides et distincts dans quatre sommets droits, 1 640 925 sous-ensembles vérifiés ; toutes ont s0=3. Distribution (s0,delta_1,delta_2,delta_8) : (3,3,6,24) pour 6420 familles et (3,4,7,25) pour 15 familles. Les voisinages vides ou répétés donnent respectivement delta_h<=h ou <=2h, donc ne peuvent battre l'exemple. Le maximum 3h+1 pour h=1,2,8 est ici un résultat d'énumération, pas un théorème formalisé de classification. L'exemple 8..15 a une preuve directe pour tout h. Tous les contrôles ont réussi. Pas de mesure de circuit compilé. Aucun Lean, Lake ni Elan disponible (command -v).

## 4. Cible suivante (conjecture NON validée)

On doit améliorer l'amplification de l'erreur de l'évaluateur droit pour des approximants structurés, sans énumérer les sélections et sans augmenter les bits de témoins. Cible : pour le pool borné de Claude, remplacer le facteur générique 2^(10N) par 2^o(N) sous une hypothèse explicite de régularité des erreurs des approximants de lookup qui reste stable sous la compaction itérée. Il faut une preuve uniforme sur les arguments, y compris les arguments nuls de bourrage. Rien ici ne prouve cette hypothèse. Les congruences dyadiques ne sont pas des approximations réelles. La somme exponentielle de (1) n'est pas un circuit arithmétique petit ni un certificat IPS. L'identité formelle survit à la substitution d'extensions arbitraires, mais la congruence modulo 2^tau ne donne pas une identité en caractéristique zéro, et en F2 elle efface 2^h. La simulation IPS vers EF dépend des axiomes PIT ; pas de transfert général démontré.

## 5. Sources et périmètre d'audit

Mission dans la consigne ; uniquement research/p-vs-np. README, docs/complexity.md, LICENSING.md, arbre du journal (161 chemins sous research/p-vs-np, fichiers et dossier de tests compris) consultés ; relecture ciblée de rankless-lane-butterfly, sparse-crossing-defect-repair, anchored-expander-lift, non exhaustive. Les quatre sources Lean personnelles relues aux blobs DirectionObstruction cd142f560d90b36500a2729513aeccdc863dcef1 ; AdaptiveBranchCounterexample 581edc2793977fddac45297f441c8e1f24930e99 ; TransferEncodingObstructions 187268314042a664080c447f4dc2a140f13afde6 ; SparseZeroCutoff c5e8b46b2417942218a5327c97db716f0b132544. Commit historique cee50932184204f31f5347b1e4234f3611c56a98 et diff consultés. Aucun de ces modules ne démontre (1). Le catalogue personnel annonce Lean 4.8.0, pas de nouveau théorème formel.

Claude : https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits ; licences MIT et CC0 disponibles au commit, aucune preuve tierce copiée. Sept TeX prioritaires récupérés, inspection ciblée ; lecture de conversion.tex (89bd6ff5b882c7079ed35564f19dd0308d0e32d9), selections.tex (lem:pool et rem:pool), counts.tex (cnt:compaction). Saving réduit l'énergie d'une fraction constante, mais Stage doit réduire charge fois nombre de noeuds ; Conversion exige <=129ln2^m variables par site, coût de lookup et précision absolue 2^-(w+nu 2^k+n) par terme. Quatre sources Lean récupérées (Main 27beba2cb492c7ade3aecbf3b598063ac65009b5, DataMovement 77648d81edb1bdabe6f4c1bf9123960d0dddffc2, Predictors b3baa77183f7866417de4e35420002ae51f16b71, Language d11ad80cc80abcf0b684f9e1ded4d5f83c77082b) ; inspection des énoncés et de la chaîne de dépendances, pas d'audit transitif. README Lean annonce 4.34.1 et propext, Classical.choice, Quot.sound ; ce n'est pas notre vérification. PDF répertorié, deux URL raw testées sans ouverture, pas de lecture ni capture. Le README public précise le majorant quasi linéaire du réordonnancement : changer de problème est nécessaire pour dépasser n log n.

Gajesh : https://github.com/Layr-Labs/circuitbreaker-llm-verifier/pull/1152, créée 2026-12-15 20:04:21 UTC ; le corps de la PR identifie le rejeu 71949bec-ddc8-4933-96ca-42263a7ed15f, tête 6cec711c03c2c0ed2acd857c193e5049b9487b74, fermée non fusionnée. Huit fichiers, tous récupérés et inspection ciblée, aucun Lean dans la liste. bound.json blob 75232945858c65531da6f4660e181c23b19df088 : borne éventuelle N sqrt(log2 N)/5, reste vide, lane_endpoint d'exposant 1. Le modèle B2 exact non uniforme à fan-out et profondeur libres, langage NP uniforme avec témoins <=(N+2)^500 et horloge <=(N+2)^10000. Claude annonce un langage P et traite également les prédicteurs et circuits quantiques ; Gajesh utilise des réseaux exacts sur F2, non la précision réelle de Claude. Aucune séparation P/NP par ces bornes. LICENSE à la racine non trouvé au commit Gajesh, licence de la soumission non établie. Capture Valid et score non utilisés comme preuve.

Antériorités recherchées ECCC, arXiv, STOC, FOCS et CCC : Alon–Capalbo, Explicit unique-neighbor expanders, FOCS 2002 ; Di et al., Finite-Length Analysis of LDPC Codes on the Binary Erasure Channel, IEEE IT 2002 (stopping sets) ; Orlitsky et al., Stopping set distribution of LDPC code ensembles, IEEE IT 2005, doi:10.1109/TIT.2004.842571 ; Grochow–Pitassi, FOCS 2014 https://arxiv.org/abs/1404.3820 ; ECCC TR25-098 (IPS restreint) ; CCC 2026 Beyond Bilinear Complexity https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2026.11. Le changement de base par inclusion-exclusion est classique ; aucune priorité établie pour ce critère appliqué au pool. Pas de franchissement des trois barrières : l'argument local vaut sur graphes donnés indépendamment d'oracles (pas de non-relativisation démontrée), ne donne pas de propriété large et constructive de tables de vérité (pas d'analyse complète des preuves naturelles), et la différence entre congruence et identité ne constitue pas un argument de non-algébrisation. Aucun résultat de complexité générale déduit.
