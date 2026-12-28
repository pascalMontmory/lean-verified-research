# 28 décembre 2026 — Récurrence de Frobenius pour le relèvement IPS des syndromes de Moore, à rang variable

Statut : preuve mathématique écrite, non compilée en Lean ; tests de polynômes formels et d'évaluations exécutés. Nouveauté bibliographique non établie. Texte original CC BY 4.0, script Apache-2.0 selon LICENSING.md. Difficulté unique : supprimer la restriction de rang un et les inversions dépendant d'un pivot dans le transfert de la restauration de degré de Claude vers IPS. Ce n'est pas une borne inférieure de circuits ou une preuve de P≠NP.

## 1. Modèle et résultat démontré

Soient K=F_q, q=2^l, E=F_(q^m), (alpha_i) une base de E/K, 1<=r<=m. Soient u_ia,v_ja des variables, i,j=0,...,m-1, a=1,...,r, et D_ij=sum_a u_ia v_ja. Pour t=0,...,r-1, S_t=sum_ij alpha_i alpha_j^(q^t) D_ij dans E[u,v], soit rm prémisses scalaires sur K (coordonnées dans la base). Ajouter seulement mr prémisses f_ja=v_ja^q-v_ja, sur le facteur droit. Aucune équation de corps sur u. Il existe un DAG arithmétique multi-sorties sur K, sans division par une inconnue, de taille O(m^4+m^3 r(1+log q)), dont chaque sortie C_ij est linéaire homogène dans les placeholders des prémisses, et vérifie FORMELLEMENT C_ij(u,v;0)=0, C_ij(u,v;S,f)=D_ij. Toutes les sorties partagent les sous-calculs. Si D est une matrice d'inconnues séparées, ajouter les prémisses D_ij-sum_a u_ia v_ja et transporter leurs syndromes par linéarité ; même majorant. L'identité formelle reste valable après substitution dans toute K-algèbre commutative, y compris non réduite. Les constantes de corps et leur représentation fixe sont autorisées.

Le résultat généralise la section 4 de la note claude-moore-transpose-scalar-extension (tête 6479df092ed6c8a9ee3d0f914508f94826fb2684). Contrairement à une inversion de matrice de Moore des générateurs, il ne distingue jamais les rangs réels <=r. C'est un certificat de conséquence Hilbert-like, pas une simple implication point par point.

## 2. Démonstration : annihilateur monique universel, même avec générateurs dépendants

Poser U_a=sum_i alpha_i u_ia, V_a=sum_j alpha_j v_ja, B_t=sum_a U_a V_a^(q^t). Construire L_0(T)=T et, pour i=1,...,r,

    W_i=L_(i-1)(V_i),
    L_i(T)=L_(i-1)(T)^q-W_i^(q-1)L_(i-1)(T).

Par induction dans E[u,v,T], L_i(T)=sum_(j=0)^i c_(i,j) T^(q^j), c_(i,i)=1. Il annule formellement V_1,...,V_i : les anciens sont déjà annulés, le nouveau donne W_i^q-W_i^(q-1)W_i=0. Si W_i=0, la formule donne simplement L_(i-1)^q, toujours monique. Aucune division, aucune distinction de cas. Noter c_j=c_(r,j). Élever l'identité L_r(V_a)=0 à q^h et multiplier par U_a puis sommer donne, pour tout h>=0,

    B_(h+r)=-sum_(j<r) c_j^(q^h) B_(h+j).

Ainsi les r premières valeurs engendrent toutes les suivantes par une récurrence formelle d'ordre r, dont les coefficients ne dépendent pas des placeholders.

## 3. Correction du Frobenius et propagation des certificats

Pour les placeholders e_ja des f_ja, définir

    Q_(ja,h)=f_ja^(q^h-1), Q_(ja,0)=1,
    Q_(ja,h+1)=Q_(ja,h)^q f_ja^(q-1),
    Delta_t(e)=sum_a U_a sum_j alpha_j^(q^t) e_ja sum_(0<=h<t) Q_(ja,h).

Delta_t est linéaire homogène en e ; après substitution e=f, le télescopage sum_(h<t) f_ja^(q^h)=v_ja^(q^t)-v_ja donne Delta_t(f)=B_t-S_t, en définissant S_t pour tous les t<m. Pas de Frobenius appliqué gratuitement aux variables : la correction paie exactement ce défaut. Les puissances Q_h sont calculées en partageant les préfixes, sans degré borné.

Avec s_t le placeholder E-valué reconstitué à partir des m coordonnées de S_t, poser

    P_t=s_t+Delta_t(e) (t<r),
    P_(h+r)=-sum_(j<r) c_j^(q^h) P_(h+j) (h+r<m).

Par induction P_t(S,f)=B_t et P_t(0,0)=0. Toutes les expressions sont linéaires en (s,e). Alors T_t=P_t-Delta_t est un certificat de S_t pour chaque t<m. La matrice constante M_(t,j)=alpha_j^(q^t) est inversible : sinon un polynôme linéarisé non nul de degré au plus q^(m-1) annulerait tout E, de cardinal q^m. Appliquer M^-1 au vecteur des T_t. La sortie j est un certificat de sum_i alpha_i D_ij. Développer sur les coordonnées de la base pour obtenir les m² certificats sur K. Cette dernière inversion ne concerne que des constantes fixes indépendantes des variables. Si les D_ij sont séparés, poser d_ij=D_ij-sum_a u_ia v_ja et p_ij leur placeholder ; remplacer s_t au départ par s_t-sum_ij alpha_i alpha_j^(q^t)p_ij, puis ajouter p_ij à la sortie. Cela certifie D_ij lui-même.

## 4. Comptabilité des circuits

Représenter E dans une base polynomiale K[theta]/(p_m), p_m monique fixé. Addition O(m), multiplication par convolution et réduction naïves O(m²) portes de K ; conversions de base fixes. Construire les coefficients c_j par les r étapes, en partageant les puissances des V_i : O(r²(1+log q)) opérations dans E. Toutes les c_j^(q^h) successives, puis les P_t : O(mr(1+log q)) opérations dans E. Pour chaque des mr variables v_ja, calculer Q_h et les sommes préfixes en O(m(1+log q)) opérations dans K. Construire Delta_t par les sommes de m scalaires pondérés dans les m coordonnées de E : O(m³r) opérations dans K, puis O(mr) multiplications dans E pour U_a et la somme. L'inverse de Moore constant demande au plus m² multiplications dans E, donc O(m^4) portes sur K ; conversion finale O(m³). Pour D distinct, les r syndromes des p_ij coûtent O(rm³) portes en coordonnées. Total O(m^4+m³r(1+log q)), en partageant le DAG, même pour r variable. On ne suppose pas de borne sur le degré, de taille unitaire pour une puissance de Frobenius formelle, ni d'algorithme de recherche de la base en temps polynomial en log q. Ce coût n'est pas un coût de circuit B2 et ne satisfait pas a priori les budgets de Stage.

Si v est encodé par l bits certifiés booléens b dans une base de K/F2, v^q-v est une combinaison linéaire des b^q-b, qui télescopent par Frobenius à partir de b²-b. Ces preuves se composent avec le certificat (substitution de placeholders). On peut substituer des circuits algébriques arbitraires à u, et aussi à v à condition de fournir les certificats des équations f. Ne pas déclarer une extension seulement sémantiquement booléenne admissible gratuitement : note ips-semantic-extension-booleanity du 24 décembre. Le transfert ne prouve pas une simulation générale d'EF, ne résout pas PIT et ne fournit pas de borne inférieure IPS.

## 5. Deux tentatives non équivalentes et leurs échecs exacts

(A) Inverser le bloc de Moore des r générateurs : dès r=2 et V_1=V_2 (ou V_2=0), ce bloc est singulier, même si les prémisses sont parfaitement légales. L'annihilateur monique ci-dessus reste valide ; aucune normalisation par pivot n'est nécessaire.

(B) Extraire automatiquement une factorisation POLYNOMIALE globale d'une matrice de rang un depuis les seuls mineurs, sans équations de corps ni choix de pivots. Sur la famille générique D_ij=a_i b_j, m>=2, toute formule polynomiale en D appartient à A=K[a_i b_j] inclus dans K[a,b], domaine gradué avec deg(a_i b_j)=1. Si D_ij=U_i(D)V_j(D), chaque produit est non nul de degré 1 ; par intégrité les degrés maximaux s'additionnent. Toutes les U_i sont donc de même degré, toutes les V_j aussi, et l'un des deux degrés est 0. Le facteur correspondant est un vecteur constant non nul ; cela impose une dépendance linéaire constante entre deux entrées distinctes de D dans une même colonne ou ligne, contradiction. Ceci n'exclut ni les factorisations sur un corps fini avec équations de corps, ni les certificats IPS directs à partir des mineurs ; seulement cette substitution polynomiale universelle sans localisation. Elle ne permet pas d'éliminer gratuitement le témoin de factorisation.

(C) Même une seule équation de corps manquante peut casser la conséquence. Sur F4=F2(alpha), alpha²=alpha+1, prendre m=2,r=1,u=(alpha+1,1),v=(alpha,1). D non nulle, v_1²-v_1=0, v_0²-v_0!=0. Les deux coordonnées de S_0=0 sur le corps étendu s'annulent (v et u ont des composantes de Fourier-Moore disjointes). Cela se vérifie en évaluant les deux plongements des coefficients fixes, PAS en élevant les variables au carré. Cette variante précise l'obstruction de changement de corps du journal précédent. Le nouveau certificat ne suppose aucune équation sur u, mais il n'autorise pas de supprimer les f de v.

## 6. Tests effectivement exécutés

Script autonome claude_moore_linear_ips_test.py, SHA256 69c322401974f2019dfdde491fcfe22c41c21bc3e180fbd1ea8840e8dde9eecf. Exécuté par python -B -W error. 62 contrôles de colonnes en polynômes creux exacts (substitution des prémisses ou degré total exactement un dans les placeholders indépendants), 82 788 monômes de placeholders contrôlés, 2 240 évaluations (prémisses ou placeholders nuls), 2 contrôles des plongements du contre-exemple. Corps F2 et F4, extensions de degré 2 à 4 selon le corps, rangs r=1,...,m en évaluation ; expansion formelle pour les petits cas documentés dans le script. Inclut des générateurs dépendants et nuls, et des valeurs arbitraires dans E pour les variables. Les identités formelles sont comparées avant réduction des variables par leurs équations de corps. Les tests ne vérifient pas un DAG Lean ni le coût B2. Le script est joint au rapport, non inclus dans ce commit.

## 7. Audit cumulatif, provenance et limites

Tête initiale 6479df092ed6c8a9ee3d0f914508f94826fb2684 ; 136 notes datées recensées, 159 commits depuis cee50932184204f31f5347b1e4234f3611c56a98 (commit historique et début du diff récupérés). Mission dans la consigne, README.md, docs/complexity.md, LICENSING.md et quatre modules Lean demandés relus, notamment DirectionObstruction (cubic witness), AdaptiveBranchCounterexample (branche non suivie), TransferEncodingObstructions (annulations F3), SparseZeroCutoff (identités de projection rang un). Ces modules ne prouvent pas de borne générale. Lecture ciblée du journal, notamment moore-transpose-scalar-extension (intégrale), ips-semantic-extension-booleanity, ips-algebraic-witness-descent, ips-frobenius-syzygy-filling ; pas de réaudit exhaustif de 136 notes. Aucun changement de main.

Claude : anthropics/crypto-notes, note 000139, version a9d52cd52f439085d5bcb306a8c318cd258878e9, https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits ; double licence MIT ou CC0, README racine revérifié. Sept TeX prioritaires et degree.tex, quatre modules Lean prioritaires, README Lean et lean-toolchain récupérés, lecture ciblée de leurs passages pertinents et de la chaîne de théorèmes. Saving utilise l'énergie, Halving paie la restauration du degré, Conversion paie l'évaluation de tables, Predictors impose un exposant indépendant de J. Les arguments de degree.tex sont arbitraires : notre factorisation de rang borné n'est PAS une hypothèse garantie. Langage lookupParity dans P, circuits binaires/quantum, borne annoncée n(log n)^c pour c>0. Le README public reconnaît que la tâche de réordonnancement a un majorant quasi linéaire ; une nouvelle tâche est requise pour un minorant de puissance. README Lean annonce propext, Classical.choice, Quot.sound, version 4.34.1 ; pas d'audit transitif indépendant. PDF récupéré en base64, blob c9a23a3045a8b77f737150d491e11475c74202ab, ouverture web inaccessible donc aucune page inspectée. lean/lake/elan absents, git ls-remote échoue par DNS : aucune compilation exécutée.

Gajesh : https://github.com/Layr-Labs/circuitbreaker-llm-verifier/commit/6cec711c03c2c0ed2acd857c193e5049b9487b74, PR https://github.com/Layr-Labs/circuitbreaker-llm-verifier/pull/1152 fermée non fusionnée. Replay 71949bec-ddc8-4933-96ca-42263a7ed15f confirmé dans le corps de la PR ; bound.json blob 75232945858c65531da6f4660e181c23b19df088, coefficient 1/5, exposant log 1/2, remainder explicit([]), lane_endpoint(1), NP uniforme total, B2 exact à une sortie, toutes grandes longueurs. Huit fichiers modifiés, aucun Lean dans le commit ; licence propre non établie. Proof.md et transfer.md relus, diff des six fichiers de preuve inspecté partiellement ; pas de validation globale. Le minorant de puissance de H_M est conditionnel à la géométrie des graphes de walks.md et concerne un calcul à requêtes mathématiques ; le transfert NP donne le minorant quasi linéaire déclaré, pas un minorant de puissance inconditionnel pour NP. La mention Valid n'est pas une preuve. Notre relèvement caractéristique deux ne transfère ni la compression géométrique de Gajesh ni ses coûts vers EF.

Antériorités : Ore (polynômes linéarisés), Gabidulin (1985), Meyer–Loidreau (2004), https://doi.org/10.1016/j.crma.2004.10.004 ; Ben-Sasson–Etzion–Gabizon–Raviv, Subspace Polynomials and Cyclic Subspace Codes (2016), https://doi.org/10.1109/TIT.2016.2520479. L'annihilateur linéarisé et les récurrences associées sont classiques ; l'apport examiné est le relèvement formel à rang variable, unilatéral, et sa comptabilité IPS sans pivot. Recherche ciblée ECCC/arXiv/STOC/FOCS/CCC : Grochow–Pitassi ECCC TR14-052, FOCS 2014 ; Elbaz–Govindasamy–Lu–Tzameret, ECCC TR25-080 / arXiv:2506.17210 / STOC 2026 (fragments IPS sur corps finis, Forbes CCC 2024, Govindasamy–Hakoniemi–Tzameret FOCS 2022). Priorité de notre formulation non établie. Baker–Gill–Solovay DOI 10.1137/0204037 ; Razborov–Rudich ECCC TR94-010 ; Aaronson–Wigderson ECCC TR08-005. Aucune traversée démontrée des barrières de relativisation, preuves naturelles ou algébrisation. Ne pas confondre fidélité par extension des scalaires et non-algébrisation.

## 8. Conjecture séparée, non validée

Obtenir, dans les historiques EFFECTIVEMENT atteignables par Saving et Stage, une factorisation D=UV^T à rang r assez faible, accompagnée de certificats locaux des f de V, ou un certificat direct à partir des contraintes originales sans produire ce témoin, avec O(l_J) témoins et O(l_J 2^o(J)) portes par hôte, y compris coût d'évaluation des tables et échelle. Le nouveau lemme ferme le relèvement IPS conditionnel pour tout r mais ne fournit pas cette factorisation, ne réduit pas le nombre de niveaux et ne modifie pas le majorant quasi linéaire du problème de tri. Aucun nouveau minorant polynomialement superlinéaire général, aucune séparation P/NP ou VP/VNP.
