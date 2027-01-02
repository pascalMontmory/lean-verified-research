# 2027-01-02 — Réparation binaire quadratique sans dénominateur

Statut : résultat fini, preuve écrite de la réduction et certificat exhaustif C++17 réellement exécuté, NON compilé en Lean. Nouveauté internationale non établie. Texte original CC BY 4.0, crédit Pascal Montmory ; code original Apache-2.0. Suite directe de 2027-01-02-network-code-dyadic-repair.md, tête initiale 2b91cf94a6a47f4595b8faf38ec3bce7a56cc1cd. Difficulté unique : supprimer le dénominateur dyadique dans une reconstruction complète sur F2, avec les cartes locales fixes.

## 1. Modèle et résultat

Le code de Zhang–Li–Li, arXiv:2612.32008v1 (19 décembre 2026), §V, a 15 sites, 34 arcs causaux et 11 demandes. W est l'ordre lexicographique des arcs débordants (v,d), d=1,4,6. On fixe la jauge de l'arbre de pas 1, ce qui donne 20 tensions x dans F2^20, et les 11 échanges terminaux y dans F2^11. Les coordonnées sont numérotées à partir de zéro, bits de poids faible d'abord. x != 0 implique un double relèvement connecté. Les cartes locales scalaires sont exactement celles du journal précédent.

En coordonnées augmentation et seconde feuille (a,b) dans GF(4)^11 x GF(4)^11, le transfert vaut (a,b+R_a(x,y)), avec R_a(x,y)=D_x a+diag(a)y, D_x=sum_e x_e D_e. La propagation causale établit cette formule : une permutation de feuilles conserve l'augmentation et ajoute celle-ci à la seconde feuille, donc les contributions sont linéaires en x, même lorsque plusieurs arcs sont tordus. G_{x,y} désigne l'indicateur du graphe du transfert, non sa matrice. Chaque G a un transcript fonctionnel unique. G_{0,0} est l'identité complète.

Poser Q_I(y)=prod_{j not in I}(1+y_j) sur F2, avec j=0,...,10. Le nouveau sélecteur explicite est

    f(x,y) = Q_empty + x_19 Q_{9} + (x_0+x_10) Q_{10}
             + x_9 x_19 sum_{i != 9} Q_{i,9}
             + x_0 x_10 sum_{i != 10} Q_{i,10}.                 (1)

Toutes opérations dans F2. La formule comprend 24 produits, dépend de seulement quatre bits de tension et satisfait f(0,y)=1 si y=0, 0 sinon. Elle a degré total au plus 11 et degré en x égal à 2. Théorème fini :

    G_{0,0} = sum_{x != 0, f(x,y)=1} G_{x,y}   sur F2.          (2)

Il y a exactement 10 223 615 termes, aucun dénominateur, aucun terme déconnecté. Cette identité ne revendique PAS une reconstruction sur Z ou sur Z[1/2], et ne résout PAS la conjecture de section affine du journal précédent.

## 2. Preuve de la réduction et certificat exact

Pour chaque entrée (a,b) et sortie, la fibre des paramètres donnant ce résultat est vide ou un translaté w+K_a, K_a=ker R_a (linéaire sur F2). Il suffit donc de démontrer que la somme de f sur chaque fibre est nulle. Si l'augmentation de sortie diffère de a, tous les termes sont nuls.

Lemme général : si p est une fonction booléenne représentée par un polynôme de degré total au plus d, la somme de p sur w+K, pour K de dimension h, est de degré au plus d-h en w, et identiquement nulle si h>d. En effet, substituer w+sum t_i k_i, réduire les puissances booléennes, puis sommer sur tous les t_i élimine tous les monômes sauf ceux contenant chacun des h paramètres. Le degré restant en w est au plus d-h. Si h=d, la somme est constante et, pour un produit de d formes affines, égale au déterminant des d restrictions linéaires aux k_i : le coefficient du monôme t_1...t_d est le permanent, égal au déterminant en caractéristique 2. Les termes de degré inférieur ne contribuent pas.

On vérifie donc (1) comme suit :
- h>=12 : le lemme suffit, sans énumération des fibres.
- h=11 : la somme XOR des 24 mineurs d'ordre 11 doit être nulle. Elle l'est pour chaque a testé.
- h=10 : la somme sur w+K_a est affine en w. Il suffit de vérifier w=0 et les 31 vecteurs coordonnés. Tous ces tests réussissent pour l'unique représentant exceptionnel a, encodé en base 4 par l'entier 3145725.

Pour tout c non nul de GF(4), R_{ca}=c R_a, donc les noyaux sont identiques. Le certificat traite exhaustivement zéro et les 1 398 101 représentants dont la première coordonnée non nulle vaut 1, couvrant les 4^11 augmentations. Le décompte des dimensions est : 1 noyau de dimension 10, 155 694 de dimension 11 et 1 242 407 de dimension >=12. Aucun noyau de dimension inférieure à 10. Les D_e sont reconstruits par 220 simulations causales élémentaires sur les vecteurs de base de GF(4)^11, plus les 11 simulations de référence. Les deux bits de chaque composante de R_a donnent 22 lignes binaires. L'élimination reconstruit une base du noyau ; le rang du mineur est calculé par élimination sur la restriction aux 11 coordonnées, sans réutiliser le solveur de découverte.

Le certificat vérifie 3 736 656 mineurs pour les 155 694 cas de dimension 11. Contrôle séparé de 256 sommes de fibres de dimension 11 par énumération directe ; 32 sommes de fibres de dimension 10 par énumération directe. En plus, les 1024 paramètres du noyau exceptionnel sont simulés sur le réseau causal à deux feuilles, pour vérifier la réponse effectivement nulle. Ainsi sum f G=0 point par point dans F2. En isolant les termes x=0, où f est exactement l'indicateur y=0, on obtient (2).

## 3. Obstruction au premier ordre et découverte du second ordre

La conjecture testable de cette session était : peut-on trouver f de degré total <=11, avec f(0,y)=Q_empty, dont toutes les sommes de fibres soient nulles ? Une tentative affine en x échoue, même en autorisant des coefficients arbitraires en y et des termes de degré inférieur.

En effet, si deg_x f<=1, sa partie homogène de degré 11 est nécessairement prod_j y_j + sum_{e,i} c_{ei} x_e prod_{j != i} y_j. Sur un noyau de dimension 11, les mineurs imposent une équation linéaire en les 220 inconnues c_{ei}. Une combinaison XOR explicite de 105 équations donne 0=1 : le mineur pur y somme à 1, et chacun des 220 mineurs mixtes somme à 0. La liste des 105 augmentations est incorporée au certificat, qui vérifie cette contradiction indépendamment de la procédure de recherche. Cela exclut TOUT le premier ordre en x sous la borne de degré total 11, non les polynômes de degré total arbitraire, ni la conjecture de graphe d'une section affine.

La seconde tentative autorise les paires x_e x_{e+10} (0<=e<10) avec les produits de neuf variables y. L'exploration exacte des équations linéaires avec 770 inconnues a donné (1), puis le certificat autonome a vérifié la formule, sans faire confiance à cette recherche. Les approches diffèrent : les annulations de fibres binaires permettent un sélecteur qui n'est pas le graphe d'une application affine, et les termes quadratiques ne sont pas un simple changement de signes. L'ancienne obstruction à deux voies simultanées reste valable avec des tensions communes et sans mélange des cartes.

## 4. Coût explicite et limite asymptotique

Les 4 bits utilisés par f et les 11 bits y donnent 156 motifs admis, vérifiés exhaustivement. Les 16 autres bits de tension sont libres. Un index de 24 bits suffit (8 bits pour un motif fixe, 16 bits libres ; rejeter x=0 et les index invalides). D'où 156*65536-1=10 223 615 termes. Au plus deux échanges terminaux dans chaque terme ; un échange utilise quatre bits de largeur physique concaténée (deux sens, deux bits GF(4)). Les 68 arcs actifs du double relèvement ont chacun largeur 2, coût quadratique 272. Les échanges agrégés ont coût au plus 64, donc coût actif <=336, au lieu de 384 dans la reconstruction dyadique précédente (sur un anneau différent). Les 114 arêtes communes précédentes restent un support suffisant, sans revendication de minimalité. Si l'index doit être diffusé sur l'arbre commun de 29 arêtes, une borne conservatrice ajoute 29*(24^2+2*24*2)=19488, total <=19824 avant toute réduction de degré.

Le coût 336 reste supérieur à 272 pour l'identité déconnectée. Le degré maximum du support n'est pas ramené à quatre. Il manque toujours la famille uniforme avec C+L=o(sqrt(log m)), et la tensorisation à tensions communes est bloquée par le témoin à deux voies. Aucune conclusion asymptotique, aucun nouveau minorant de circuits. Prochaine difficulté précise : mélanger les voies avec cartes conjointes tout en conservant une annulation de fibres calculable de faible degré ET une économie de charge vérifiable. La suppression du dénominateur sur Z, si recherchée pour Claude, est une question distincte.

## 5. Exécution et provenance

Certificat : tests/network_code_binary_repair.cpp (Apache-2.0), blob Git 5322480af280f32365b25ee25321ee46ea9978bc. Compilation exécutée avec g++ 14.2.0 (Debian), -std=c++17 -O3 -Wall -Wextra -Werror ; toutes assertions réussies, 3.53 s lors de l'exécution finale. Pas de flottants, pas d'aléa dans le certificat. Commande : g++ -std=c++17 -O3 -Wall -Wextra -Werror tests/network_code_binary_repair.cpp -o /tmp/binary_repair && /tmp/binary_repair. Ne pas compiler avec -DNDEBUG, qui supprimerait les assertions. Cette preuve finie repose sur une réduction écrite et une vérification exhaustive exécutée, pas sur Lean.

Mission relue, README.md, docs/complexity.md, quatre modules prescrits, commit cee50932184204f31f5347b1e4234f3611c56a98 et notes cumulatives dyadic-repair et signed-lifts consultés ; journal global non relu exhaustivement. Les obstructions DirectionObstruction, AdaptiveBranchCounterexample, TransferEncodingObstructions et SparseZeroCutoff interdisent de confondre ces identités avec un test universel, des transcriptions adaptatives, un codage arbitraire ou une compression déterministe générale.

Claude : anthropics/crypto-notes, note 000139 au commit a9d52cd52f439085d5bcb306a8c318cd258878e9. Sept TeX prioritaires et quatre Lean principaux récupérés et inspectés à nouveau ; README MIT ou CC0 1.0, Lean 4.34.1. PDF raw inaccessible au rendu ; lean/lake absents ici, aucune compilation Lean ni audit transitif des axiomes réalisé. README de la note annonce seulement propext, Classical.choice, Quot.sound ; ce n'est pas une vérification indépendante. Main enchaîne no_cheap_data_movement, signed_predictor_bound, quantum_predictor_bound, guessing_is_hard, lookupParity_is_hard, superlinear_bound. DataMovement établit une alternative entre deux transports, pas deux minorants indépendants. La disjonction translation/lookup de halving et les coûts des lookups dans conversion restent à satisfaire. Notre formule binaire ne fournit pas la demi-unité dyadique modulo les entiers requise par diagonal.tex. Le résultat annoncé en P est quasi linéaire et compatible avec P=NP.

Gajesh : source primaire https://github.com/Layr-Labs/circuitbreaker-llm-verifier/pull/1152, créée 2026-12-15 20:04:21 UTC, fermée ; tête 6cec711c03c2c0ed2acd857c193e5049b9487b74, submission 71949bec-ddc8-4933-96ca-42263a7ed15f confirmée (replay db91ec1c-6ea5-4798-bae0-24a49353c4b0). Huit fichiers récupérés au SHA, sections et manifestes inspectés. B2 exact une sortie, toutes grandes longueurs, langage NP uniforme total, borne annoncée n sqrt(log2 n)/5, remainder.terms=[], lane_endpoint(1), checks vide, pas de Lean parmi les huit fichiers. Licence spécifique non établie ; aucune reproduction de texte tiers. Geometry §1 définit les sommes ordinaires de tenseurs sur F2 ; (2) est maintenant du bon type algébrique, mais n'établit pas l'économie quadratique asymptotique de compression ni l'existence des graphes de walks. La borne plus forte n^(1+nu) de diagonal.md est conditionnelle à walks ; la déclaration finale quasi linéaire ne sépare pas P et NP. Aucun statut Valid traité comme preuve, audit complet des six arguments non réalisé.

Antériorités recherchées : Zhang–Li–Li arXiv:2612.32008v1, 2610.09367 ; dépendance linéaire locale (LLD), élimination de Gauss, sommes booléennes et algèbre extérieure sont des outils classiques. Grochow–Pitassi FOCS 2014, arXiv:1404.3820 ; Forbes–Shpilka–Tzameret–Wigderson CCC 2016, arXiv:1606.05050 ; Chen–Hu–Ren ECCC TR25-184 ; Aaronson–Wigderson STOC 2008 ; Razborov–Rudich STOC 1994 ; Baker–Gill–Solovay. Recherche ECCC/arXiv/STOC/FOCS/CCC ciblée, non exhaustive ; aucune priorité revendiquée. Le nouveau résultat propre au journal est le sélecteur concret (1) et le certificat fini de son minimal ordre en x sous degré total <=11. Une identité de tenseurs se conserve par contraction avec un contexte F2, mais cela ne borne pas la taille des substitutions d'extensions arbitraires en IPS/Extended Frege. Aucun transfert, franchissement des trois barrières ou séparation P/NP n'est revendiqué. Note maintenue séparée du catalogue formellement vérifié.
