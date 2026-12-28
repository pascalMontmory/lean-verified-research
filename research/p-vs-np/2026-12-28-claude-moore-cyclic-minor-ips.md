# 28 décembre 2026 — Relèvement IPS direct par mineurs cycliques de Dickson, sans témoin de factorisation

Statut : preuve mathématique écrite, non compilée en Lean ; tests exacts exécutés, nouveauté bibliographique non établie. Texte original CC BY 4.0, script Apache-2.0 selon LICENSING.md. Difficulté unique : supprimer la factorisation D=UV^T du relèvement IPS précédent sans introduire de choix de pivots. Aucun minorant général ni réduction de coût B2 revendiqués.

## 1. Théorème

K=F_q, q=2^l, E=F_(q^m), Q=q^m, m>=2, 1<=r<m, alpha_0,...,alpha_(m-1) une base fixe de E/K. D est une matrice m x m d'inconnues sur K (ou de polynômes après substitution). M_ia=alpha_a^(q^i) est la matrice constante de Moore, inversible. Poser H=M D M^T, S_t=H_(0,t) pour 0<=t<m et, pour r<=t<m,

    Delta_t=det(H_(i,(t+j) mod m))_(0<=i,j<=r).

Prémisses sur K : les coordonnées des r syndromes S_0,...,S_(r-1), des m-r mineurs E-valués Delta_r,...,Delta_(m-1), et f_ab=D_ab^q-D_ab. Il existe un DAG arithmétique multi-sorties sur K, sans divisions par des inconnues, de taille O(m^5 + m^3(r+1)^6 + m^4(1+log q)), dont chaque sortie C_ab est linéaire homogène dans les placeholders et vérifie FORMELLEMENT C_ab(D;0)=0, C_ab(D;S,Delta,f)=D_ab.

Les mineurs sont des prémisses explicites, PAS des faits gratuitement disponibles : ils s'annulent sous une promesse rank_K(D)<=r, mais le théorème n'exige ni ne construit une factorisation de D. Il reste valide après substitution dans toute K-algèbre commutative si les prémisses sont certifiées. Le cas r=m ne nécessite pas de mineurs mais n'est pas une compression.

## 2. Démonstration : défauts de Frobenius

Les calculs intermédiaires sont dans E[D]. Pour les placeholders e_ab des f_ab, définir, pour 0<=h<=m,

    W_ab,h(e)=e_ab sum_(0<=k<h) f_ab^(q^k-1).

W_ab,0=0 ; W_ab,h(f)=D_ab^(q^h)-D_ab par télescopage. Poser

    R_ij(e)=sum_ab M_ia M_jb W_ab,i(e).

En caractéristique deux R_ij(f)=H_ij-S_((j-i) mod m)^(q^i), puisque les coefficients de M sont dans E et q^m fixe ces coefficients. Le même calcul avec W_ab,m et les coefficients M_0a M_tb certifie S_t^Q-S_t ; noter ce certificat T_t(e). Toutes ces corrections sont linéaires dans e. On ne remplace jamais le Frobenius sur les inconnues formelles par une simple permutation des coordonnées.

## 3. Propagation directe sans témoins

Initialiser P_t=s_t (placeholder de S_t) pour t<r. Pour t>=r, prendre le bloc B_t dont le déterminant est Delta_t. Remplacer successivement ses entrées strictement sous la diagonale par 0, et les entrées diagonales par S_t^(q^i). Ne pas toucher les entrées supérieures. Pour j<i, l'indice k=t+j-i satisfait 0<=k<t (pas de retour cyclique dans ce demi-triangle), et

    H_(i,(t+j) mod m)=S_k^(q^i)+R_(i,(t+j) mod m)(f).

La différence de cette entrée avec sa cible a donc pour certificat P_k*S_k^(q^i-1)+R_(i,(t+j) mod m)(e). Pour j=i, la différence a pour certificat R_(i,(t+i) mod m)(e). Chaque remplacement dans un déterminant donne exactement la différence de l'entrée multipliée par son cofacteur dans le bloc hybride avant remplacement. Ces cofacteurs sont des polynômes en D uniquement. Télescoper les O((r+1)^2) remplacements. Si A=sum_(i=0)^r q^i, le déterminant final triangulaire est S_t^A. Soustraire au placeholder d_t de Delta_t les cofacteurs multipliés par les certificats des différences : on obtient un certificat J_t de S_t^A. Comme A<=Q-1,

    P_t=S_t^(Q-A) J_t - T_t(e)

certifie S_t, et reste linéaire homogène dans les placeholders. Par induction tous les P_t sont construits sans pivot ni inverse d'une expression en D. Les signes moins valent plus en caractéristique deux.

Attention : sur l'extension des scalaires, la première ligne de H seule ne détermine pas D. Reconstituer chaque entrée par le certificat

    Z_ij=P_k S_k^(q^i-1)+R_ij(e), k=(j-i) mod m.

Après substitution des prémisses Z=H. Appliquer la transformation constante M^-1 Z (M^-1)^T, puis prendre les coordonnées sur K ; la coordonnée de 1 (ou une combinaison linéaire fixe si la base ne contient pas 1) donne D_ab. Les placeholders E-valués sont eux-mêmes des combinaisons des m placeholders K-valués. Cela produit exactement les deux identités IPS sur K, sans supposer que les inconnues prennent leurs valeurs dans K pendant la preuve.

## 4. Coût et limite de la compression

Représenter E dans une base polynomiale fixe ; multiplication naïve O(m²) portes K, additions O(m). H et la transformation inverse coûtent O(m³) opérations E. W_ab,h : partager les préfixes des puissances f^(q^k-1) via a_(k+1)=a_k^q f^(q-1) ; O(m³(1+log q)) portes K. Pour chaque i calculer d'abord la ligne des sommes sur a, puis multiplier par M^T pour tous j : O(m³) opérations E pour l'ensemble des R_ij ; même majorant pour T_t. Préparer S_k^(q^i-1) par la même récurrence, et S_t^(Q-A) par exponentiation binaire : O(m²(1+log q)) opérations E. Pour chacun des m-r blocs, O((r+1)^2) cofacteurs, chacun calculable par le circuit déterminantal sans division de Berkowitz (majorant O((r+1)^4)). Total annoncé sur K, en partageant le DAG. Constantes de corps fixes autorisées. Aucun calcul de déterminant exponentiel n'est requis dans le DAG théorique ; le test Python utilise l'expansion par permutations sur de petites tailles.

Si les prémisses disponibles sont tous les mineurs ordinaires (r+1) x (r+1) de D, Cauchy-Binet fournit Delta_t=sum_(I,J) det M[R,I] det M[C_t,J] det D[I,J], R={0,...,r}, C_t=(t,...,t+r) modulo m avec l'ordre indiqué. C'est un certificat linéaire en les mineurs, sans nouveaux témoins, mais cette voie paie jusqu'à O(m³ binom(m,r+1)^2) portes K et autant de prémisses potentielles à un facteur près. Pour r variable, ce n'est pas un budget acceptable pour Stage. Le nouveau théorème ramène le problème à m-r mineurs structurés certifiables, non à une factorisation de rang global. Les r syndromes et m-r mineurs représentent encore m² équations scalaires au total ; aucune économie automatique d'information. Le coût arithmétique n'est ni le coût des tables locales ni une borne B2.

## 5. Deux contournements non équivalents réfutés

(A) Supprimer l'un des mineurs Delta_t (t>=r) sans autre information. Prendre H égal à la permutation cyclique H_ij=1 si j-i=t modulo m, zéro sinon ; D=M^-1 H (M^-1)^T est non nulle et dans K : H^q=H est invariant par décalage simultané des indices, et M^q est M avec décalage cyclique des lignes, d'où D^q=D. Tous les S_s, s<r, valent zéro. Delta_t=1 ; tous les autres Delta_s valent zéro car leurs ensembles de colonnes diffèrent de l'intervalle cyclique décalé des r+1 lignes (si r=m-1 il n'y a qu'un mineur). Donc chaque mineur est individuellement indispensable dans CETTE liste si l'on n'ajoute pas d'autres prémisses. Ceci n'est pas un minorant sur tous les tests possibles.

(B) Supprimer les f_ab au motif que les mineurs expriment le rang. Sur E, prendre H ayant une seule entrée 1 en (1,0), D=M^-1 H (M^-1)^T. D est non nulle, de rang un, et S_0,...,S_(r-1) et tous les Delta_t s'annulent. Les f_ab ne s'annulent pas tous. Les seuls mineurs ne donnent donc aucune identité IPS universelle D=0 avec ces syndromes. Une vérification sur K ne suffit pas pour l'extension des scalaires. La preuve ci-dessus corrige exactement le défaut, mais il faut fournir la preuve de booléanité des extensions lorsqu'elles sont seulement sémantiques (voir ips-semantic-extension-booleanity).

## 6. Tests effectivement exécutés

Script autonome claude_moore_cyclic_minor_test.py (joint séparément au rapport, non inclus dans le commit), SHA256 ebbbe1db2d8625d426c04e09c73c3c492696acf5679af14ed35feeece348fe66. Exécuté par python -B -W error, succès : 1620 contrôles numériques exacts (substitution, zéro, additivité des placeholders) sur D arbitraire dans E, 8620 vecteurs de syndromes exhaustifs sous S_0=...=S_(r-1)=0, 14 témoins d'indispensabilité, 9 témoins d'extension de corps, 4 identités formelles de sorties sur F4[D] pour q=2,m=2,r=1, 490 monômes contrôlés pour linéarité homogène dans les placeholders. Couples (q,m)=(2,2),(2,3),(2,4),(4,2),(4,3), tous 1<=r<m. Les tests symboliques sont avant réduction par les équations de corps. Ce n'est pas une compilation Lean ni une mesure de coût B2.

## 7. Audit cumulatif et sources

Branche research/p-vs-np, tête initiale 2d5a31911850383ff6882c5ebb239e538b79134f. Mission dans la consigne, README.md, docs/complexity.md, LICENSING.md consultés ; quatre modules Lean demandés relus intégralement, blobs DirectionObstruction cd142f560d90b36500a2729513aeccdc863dcef1, AdaptiveBranchCounterexample 581edc2793977fddac45297f441c8e1f24930e99, TransferEncodingObstructions 187268314042a664080c447f4dc2a140f13afde6, SparseZeroCutoff c5e8b46b2417942218a5327c97db716f0b132544. Commit historique cee50932184204f31f5347b1e4234f3611c56a98 et début du diff consultés. 137 notes datées recensées ; dernière note moore-linear-ips-recurrence relue intégralement, relecture ciblée de moore-transpose-scalar-extension, ips-semantic-extension-booleanity, ips-algebraic-witness-descent. Pas de réaudit exhaustif du journal ; ces modules ne constituent pas une séparation P/NP.

Claude : anthropics/crypto-notes, note 000139, version a9d52cd52f439085d5bcb306a8c318cd258878e9, https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits ; MIT ou CC0 selon README racine. Sept TeX demandés et degree.tex, quatre modules Lean demandés, README Lean et toolchain récupérés, lecture ciblée. Saving donne une diminution d'énergie exacte ; Halving paie restauration et approximation ; Conversion paie tables et témoins ; Predictors quantifie un exposant k indépendant de J. Degree impose une transposition de vecteurs arbitraires et ne garantit ni rank(D)<=r ni Delta_t=0 sur toutes les histoires. La borne annoncée est n(log n)^c pour un langage P et des circuits B2/quantum ; context.tex donne explicitement un majorant O(n log n) pour le langage de tri, donc aucun minorant de puissance possible pour ce langage. README Lean annonce 4.34.1 et propext, Classical.choice, Quot.sound ; ce n'est pas une vérification transitive indépendante. PDF récupéré en base64, blob c9a23a3045a8b77f737150d491e11475c74202ab, deux tentatives d'ouverture web échouées ; aucune page inspectée. Lean, Lake, Elan absents, accès git par DNS en échec : aucune compilation exécutée.

Gajesh : https://github.com/Layr-Labs/circuitbreaker-llm-verifier/commit/6cec711c03c2c0ed2acd857c193e5049b9487b74, PR https://github.com/Layr-Labs/circuitbreaker-llm-verifier/pull/1152 fermée non fusionnée ; replay 71949bec-ddc8-4933-96ca-42263a7ed15f confirmé dans le corps de la PR. bound.json blob 75232945858c65531da6f4660e181c23b19df088, coefficient 1/5, exposant log 1/2, remainder explicit([]), lane_endpoint(1), NP uniforme total, B2 exact à une sortie, toutes grandes longueurs. Huit fichiers du commit, aucun Lean ; LICENSE absent à ce chemin, licence spécifique non établie. Proof.md, diagonal.md, transfer.md, walks.md consultés à nouveau, diff partiel geometry/compression. Le minorant de puissance du calcul H_M à requêtes mathématiques est conditionnel à la construction de graphes obtenue sous hypothèse de petites tailles ; dans la preuve il sert à une contradiction pour la borne quasi linéaire NP. Ce n'est pas une borne de puissance inconditionnelle pour NP. La capture Valid et les métadonnées ne valident pas la preuve mathématique. Notre certificat en caractéristique deux ne transfère pas automatiquement les sommes entières signées de Claude, ni la géométrie des prix de Gajesh ; une préservation de somme entière exige une vérification exacte des indicatrices, pas une égalité seulement modulo 2.

Antériorités : Wu–Liu, Linearized polynomials over finite fields revisited, arXiv:1211.5475 (algèbre des matrices de Dickson) ; https://link.springer.com/article/10.1007/s12095-020-00449-9 (critères et mineurs de Dickson en décodage) ; Berkowitz 1984, Information Processing Letters 18, 147–150. La structure de Dickson et les déterminants sont classiques ; l'apport examiné est le certificat IPS direct, explicite et linéaire, avec correction des puissances et reconstruction des entrées, et non l'invention du code. Recherche ECCC/arXiv/STOC/FOCS/CCC : Grochow–Pitassi TR14-052, FOCS 2014 ; Forbes–Shpilka–Tzameret–Wigderson CCC 2016, DOI 10.4230/LIPIcs.CCC.2016.32 ; Elbaz et al. TR25-080 / arXiv:2506.17210 ; Govindasamy–Hakoniemi–Tzameret FOCS 2022 ; Hakoniemi–Limaye–Tzameret STOC 2024. Priorité scientifique non établie. Barrières Baker–Gill–Solovay DOI 10.1137/0204037, Razborov–Rudich ECCC TR94-010, Aaronson–Wigderson TR08-005 : aucune traversée démontrée. Un certificat algébrique de conséquence ne donne ni simulation générale par EF ni minorant IPS.

## 8. Conjecture séparée, non validée

Pour les histoires de Saving avant remplacement de la transposition, chercher des certificats des m-r mineurs structurés directement depuis les contraintes effectivement disponibles, plutôt que construire une factorisation. Variante plus faible mais pertinente pour les sommes signées : à entrée extérieure fixée, parmi les histoires satisfaisant S_0=...=S_(r-1)=0, partitionner les histoires parasites selon leur premier Delta_t non nul ; démontrer l'annulation entière du poids signé de chaque classe avec une représentation uniforme de coût par hôte O(l_J 2^o(J)) portes et O(l_J) témoins. Le théorème identifie exactement les classes à éliminer, mais ne prouve aucune annulation ni aucune économie dans les historiques réels. Le problème de table arbitraire et le budget de Stage demeurent ouverts. Aucune séparation P/NP, VP/VNP ni nouvelle borne polynomialement superlinéaire générale.
