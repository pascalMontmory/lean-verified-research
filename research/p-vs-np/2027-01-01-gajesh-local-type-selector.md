# 2027-01-01 — Localiser les sélecteurs par regroupement exact des types

Statut : lemme de compilation fini, preuve écrite ci-dessous ; application géométrique conditionnelle au journal précédent et aux lemmes source de Gajesh. Conjecture de réalisation physique ouverte, nouveauté non établie, aucune nouvelle preuve Lean ni borne de circuits inconditionnelle. Prose originale CC BY 4.0, crédit Pascal Montmory ; test original Apache-2.0. Parent observé sur research/p-vs-np : 9e191c839524a2152629be4ad9813b975acafd52.

## Difficulté unique

La note 2027-01-01-gajesh-sparse-logical-refresh.md demande une somme exacte du tenseur logique de de Bruijn, degré q, D sites, avec énergie par branche <= C² a² q² D et log2 k <= L a q. Si l'on construit séparément des blocs de demandes, le nombre global de termes est le produit des nombres locaux. Même de très bonnes réalisations locales peuvent alors paraître trop coûteuses au regard de la seconde condition. Il faut préserver les annulations sans synchroniser indûment les choix locaux et sans payer chaque choix sur un arbre couvrant tous les sites.

## 1. Lemme de localisation entropique (preuve écrite)

Fixer un graphe physique fini G=(V,E), et une liste finie de blocs i=1,...,r de demandes sur des arguments distincts (les sites et les arêtes physiques peuvent se recouvrir). Pour chaque bloc, une identité EXACTE sur F2 donne W_i = somme_{j=1..k_i} T_ij ; le terme T_ij est une contraction de cartes locales, de profil entier non négatif b_ij sur E. Les facteurs et extrémités utiles de T_ij, pour tous j, et les sites des demandes de W_i doivent être contenus dans un sous-graphe connexe, muni d'un arbre couvrant local F_i, sous-ensemble des arêtes de G. Les autres arêtes utilisées par le terme ont également leurs deux extrémités dans ce sous-graphe. Noter t_i le vecteur indicateur de F_i. Un bloc à site unique a t_i=0 et la somme peut être faite localement. Largeur de base des demandes : a_0, entière positive. On ne suppose ni supports disjoints ni absence d'annulations.

Pour p_i distribution sur les k_i indices, H(p_i)=-somme p_ij log2 p_ij (0 log 0=0). Définir

    B = sup_{p_1,...,p_r} || sum_i [sum_j p_ij b_ij + H(p_i)t_i] ||_2,
    K = sum_i k_i,  R = ||sum_i t_i||_2.

Alors pour chaque entier n>=1 il existe une somme ordinaire exacte de réseaux sur G réalisant les n copies indépendantes de toutes les demandes, donc de largeur a=n a_0, telle que

    max_branches ||b_final||_2 <= n B + R,
    log2 k_final <= K log2(n+1).                         (A)

La borne dépend des supports physiques des sélecteurs, pas d'un arbre global. Les profils peuvent être différents dans les termes d'origine.

Preuve. Dans le développement de W_i^{tensor n}, regrouper les mots de longueur n sur les indices j selon leurs multiplicités c=(c_1,...,c_k), somme c=n. Pour un type fixé tous les mots ont le même total de largeur utile sur chaque arête, somme_j c_j b_ij. Leur nombre M(c)=n!/prod c_j!. Ajouter ceil(log2 M(c)) bits à chaque arête de F_i. Une carte à chaque site de l'arbre vérifie l'égalité des copies incidentes du sélecteur et la validité de son indice, puis décode le mot de ce type dans l'ordre lexicographique. Un seul choix cohérent des labels de sélecteur par mot, y compris si M=1 et que la largeur est zéro. Sur chaque arête de G, découper le payload suivant les largeurs du mot en ordre ; ses deux extrémités décodent le même mot. Les cartes locales appliquent les n cartes de ce mot sur les arguments distincts. Aucune bit libre supplémentaire : les labels d'un terme sont exactement ceux de ses cartes d'origine. Une branche de type réalise donc la somme de tous ses mots, exactement, par distributivité. La technique marche aussi avec des cartes à valeurs dans un anneau commutatif ; mais aucun transfert des normalisations rationnelles de Claude n'en découle.

Le nombre de mots d'un type est <=2^(n H(c/n)), car les mots de ce type ont chacun probabilité prod_j (c_j/n)^c_j dans n tirages indépendants de loi c/n. Ainsi le vecteur de largeur de la branche de type du bloc i est coordonnée par coordonnée <= n [sum p_ij b_ij + H(p_i)t_i] + t_i. Il y a au plus (n+1)^k_i types. Prendre le produit de ces sommes sur les différents blocs. Sur une arête utilisée par plusieurs blocs, concaténer TOUTES les copies de leurs labels, séparément ; les cartes sont des produits sur les segments distincts. Ne jamais identifier les sélecteurs de deux blocs différents. Puis distribuer les sommes. Les arguments de demande des différents blocs sont indépendants, y compris sur un même site. La norme est monotone sur le cône positif, donc le triangle donne (A) ; le nombre des tuples de types est <=(n+1)^K. CQFD.

Les cartes finies d'origine peuvent être tabulées pour chaque graphe fixé. Le décodage lexicographique d'un type peut compter les mots commençant par une lettre via les coefficients multinomiaux, soustraire leur nombre et poursuivre. Pour k_i fixé, cela demande un nombre polynomial d'opérations binaires en n (entiers de O(n log k_i) bits). La recherche des cartes ou le choix de n en fonction de D ne sont pas bornés ; on n'affirme pas que ce compilateur réalise à lui seul les budgets publics de compression.md (16)-(19).

## 2. Critère exact de prix, puis application au degré sous-polynomial

Une formule utile pour vérifier B : par dualité euclidienne, tous les vecteurs étant non négatifs,

    B = sup_{l>=0, ||l||_2=1} sum_i phi_i(l)
    phi_i(l) = L_i log2 sum_j 2^((l.b_ij)/L_i), si L_i=l.t_i>0,
    phi_i(l) = max_j l.b_ij, si L_i=0.

La formule résulte de max_p(sum p_j u_j + L H(p)) = L log2 sum 2^(u_j/L), avec maximum à la distribution proportionnelle aux exponentielles (inégalité de Gibbs, issue de log x<=x-1). L'ordre des deux suprema peut être échangé ; les blocs sont indépendants. Pour un prix non négatif la formule ne supprime pas les branches onéreuses : p peut se concentrer sur l'une d'elles. Elle évite seulement de cumuler le pire payload et le pire entropie lorsqu'ils ne se réalisent pas ensemble.

Application : reprendre D=2^(m³), q=2^(m²), et partitionner les arcs logiques de de Bruijn en blocs quelconques. En particulier les D/q suffixes de longueur m-1 définissent les blocs K_{q,q} entre les mots à suffixe fixé et les mots à préfixe fixé (copies distinctes des arguments, même si les sites coïncident). Les boucles sont locales. Si sur une suite non bornée de m on construit des identités locales telles que

    B <= C a_0 q sqrt(D)                                (B)

avec C absolu, alors choisir n pour ce graphe fixé suffisamment grand pour que R <= n a_0 q sqrt(D) et K log2(n+1) <= n a_0 q. On peut prendre n puissance de deux. Le lemme réalise exactement le tenseur de de Bruijn entier avec a=n a_0, énergie <=(C+1)² a² q² D et log2 k_final <= a q. C'est l'hypothèse physique précise du journal précédent ; on obtient sous ses autres hypothèses Gamma(D)=O((log D)^(2/3)) et le seuil d'amorçage <1/3, puis les conséquences conditionnelles annoncées. Le choix de n peut être gigantesque : le journal précédent autorise une largeur quelconque a>=1 et des cartes fixes non uniformes pour chaque D. Ce choix ne donne aucune uniformité en D.

Une condition suffisante plus facile à vérifier est

    sup_{j_1,...,j_r} ||sum_i b_i,j_i||_2 <= C_1 a_0 q sqrt(D),
    ||sum_i (log2 k_i) t_i||_2 <= C_2 a_0 q sqrt(D).

Alors (B) avec C=C_1+C_2 (la moyenne des profils est une combinaison convexe des choix joints). Les budgets d'entropie sont locaux, les charges de recouvrement ne sont PAS gratuites. Le nombre initial global de termes peut être bien supérieur à 2^(O(a_0 q)). Si un certificat du journal précédent existe déjà, prendre un bloc unique sur G avec arbre couvrant : B <= (C+L) a q sqrt D. Ainsi (B) et le certificat précédent sont équivalents à constantes absolues près, dans leur modèle existentiel sans restriction supérieure sur a. Il ne s'agit pas d'une hypothèse logiquement plus faible, mais d'une forme constructive différente qui autorise la vérification séparée de micro-identités et leur localisation sans synchronisation globale. Ne pas revendiquer une nouvelle borne inférieure sur cette seule base.

## 3. Deux stratégies écartées

A. Synchroniser les choix. Pour deux demandes d'égalité disjointes, chacune peut être écrite comme somme des deux produits de pins à 0 ou 1. Utiliser un unique bit de choix commun donne zéro sur (0,0) et (1,1) alors que le produit des égalités vaut 1. La faute subsiste même sans annulations dans chaque bloc. Le regroupement par types doit garder un sélecteur indépendant par bloc ; les types ne sont PAS un quotient des arguments de demande.

B. Diffuser tout choix sur un arbre global. Sur un chemin de 2r sommets, r égalités d'un bit sur des arêtes disjointes, chaque égalité développée en deux produits locaux de pins sans payload. La somme globale brute a 2^r termes. Diffuser r bits sur les 2r-1 arêtes coûte r²(2r-1) en énergie ; diffuser le choix de chaque bloc uniquement sur sa propre arête coûte r. Le rapport est r(2r-1). C'est une séparation des deux comptabilités pour ces représentations précises, non un minorant sur toute réalisation globale. Le regroupement par types rend compatible le coût local et le nombre de termes global asymptotique. Le routage individuel des q² demandes d'un bloc de Bruijn reste trop coûteux (obstruction du journal précédent) et (A) ne fabrique pas les cartes physiques qui manquent.

## 4. Tests exécutés

Python -W error, calcul exact en F2, script local_type_selector_test.py, SHA256 92ccc9aec04c5c8271520c1b19d12c6aa253d32f428e650ed73e8d6008195d5b, blob Git a65318773ec1c52a045e90091473ee76652fa52a. Le script est joint au compte rendu de session ; si non publié séparément, ne pas prétendre qu'il est dans ce commit. Durée mesurée 1.089 s. 38 types et 38 inégalités multinomiales exactes (sans logarithmes flottants), 1496 contractions locales comparées au développement, 4368 entrées des produits des sommes, 9360 contractions directes avec deux sélecteurs indépendants concaténés sur une arête partagée ; un contre-exemple de synchronisation et sept comparaisons d'énergie. Toutes assertions réussies. Les deux blocs miniatures ont une identité à trois termes avec supports recouvrants et annulations, des profils hétérogènes (certains bits sont des auxiliaires forcés). Pas de synthèse de bloc de de Bruijn. Le test ne certifie pas la preuve asymptotique ni le compilateur de Gajesh.

## 5. Sources et périmètre de l'audit

Dépôt : README.fr.md, docs/complexity.md, LICENSING.md récupérés ; journal précédent complet et note 2026-12-31-gajesh-selector-capacity-duality.md inspectés (la note antérieure traite une capacité et un sélecteur global, non la localisation par types ; il existe une proximité technique). Inventaire du journal consulté, pas de relecture exhaustive ni de fichier autonome mission identifié. Les quatre Lean DirectionObstruction, AdaptiveBranchCounterexample, TransferEncodingObstructions, SparseZeroCutoff ont été récupérés ; relecture ciblée. Le commit cee50932184204f31f5347b1e4234f3611c56a98 et son fichier rank-branching ont été retrouvés sur l'historique ; aucune nouvelle affirmation sur leurs bornes restreintes.

Claude, version a9d52cd52f439085d5bcb306a8c318cd258878e9, https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits : les sept TeX diagonal,crossing,saving,invariant,halving,conversion,context et quatre Lean Main,DataMovement,Predictors,Language récupérés, relecture ciblée des déclarations et dépendances. README revendique P, toutes grandes longueurs, n(log n)^c pour c>0, B2 et prédiction/quantique. Le modèle de somme signée a une normalisation par puissance de deux ; saving utilise une identité entière avec facteur 2^N et bornes sur les valeurs locales, à ne pas réduire naïvement modulo 2. Halving exige v >= (d0*kappa*ceil(log v))^c5 ; Conversion facture 4*10^8 d0(T+1)(kappa0+1). Main assemble DataMovement, Predictors, Quantum et Language. README Lean annonce 4.34.1 et trois axiomes propext, Classical.choice, Quot.sound. Pas d'audit transitif ni de compilation : lean/lake/elan absents, téléchargement brut PDF inaccessible (web et DNS du conteneur), API binaire refusée. Licence du dépôt MIT ou CC0-1.0 selon les fichiers de licence, pas de copie des preuves tierces.

Gajesh2007, commit 6cec711c03c2c0ed2acd857c193e5049b9487b74, https://github.com/Layr-Labs/circuitbreaker-llm-verifier/commit/6cec711c03c2c0ed2acd857c193e5049b9487b74 : huit fichiers retrouvés, pas de Lean dans la liste du commit. PR 1152, créée 2026-12-15 20:04:21 UTC, fermée non fusionnée, replay 71949bec-ddc8-4933-96ca-42263a7ed15f -> db91ec1c-6ea5-4798-bae0-24a49353c4b0 confirmé. bound.json et proof.md annoncent le langage uniforme NP total B2, une sortie, fan-out libre, n sqrt(log2 n)/5, reste vide (zéro) et lane_endpoint(1), pas d'exposant strictement supérieur à 1. Témoin <=(N+2)^500, horloge <=(N+2)^10000, témoins hors entrées du circuit. geometry.md §1 (3) groupe déjà les mots par multiplicités et facture un arbre global ; compression.md §1 utilise des codes préfixes pondérés. Le présent lemme utilise des nombres exacts de mots par type ET des arbres locaux indépendants, puis stabilise la largeur pour restaurer le plafond global des termes. Ce n'est pas une nouvelle preuve de (3) ou (16) ; l'ensemble des six preuves n'a pas été vérifié ligne par ligne. Licence spécifique Gajesh non confirmée ; pas de texte source reproduit. Valid non utilisé comme preuve.

Antériorités : méthode des types classique, voir Csiszár, The method of types, IEEE TIT 1998 ; Christandl–Vrana–Zuiddam, Universal points in the asymptotic spectrum of tensors, arXiv:1709.07851 ; Asymptotic Rank Speedup Theorems, Revisited, CCC 2026, https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2026.36 ; Kabanets–Kolokolova, ECCC TR13-024 (compression booléenne, modèle distinct) ; Grochow–Pitassi, FOCS 2014, IPS ; recherche ciblée arXiv/ECCC/STOC/FOCS/CCC non exhaustive. Aucun résultat de priorité internationale. Baker–Gill–Solovay 1975 DOI 10.1137/0204037, Razborov–Rudich JCSS 1997, Aaronson–Wigderson ECCC TR08-005/STOC 2008 : aucun franchissement établi. Les extensions arbitraires IPS/EF et les identités polynomiales avec coût contrôlé ne sont pas couvertes par le regroupement sémantique F2. Une borne de taille N^(1+nu) avec nu fixe resterait insuffisante pour P != NP.

## Verrou exact (conjecture, non validée)

Construire les identités de blocs d'égalité de de Bruijn sur une même famille physique de degré quatre pour D=2^(m³), q=2^(m²), avec (B) uniforme. L'avancée est que les sélecteurs des micro-identités peuvent rester locaux et que leur entropie totale est évaluée conjointement avec les payloads ; le budget global de termes n'est plus un obstacle indépendant. Aucune telle famille n'a été construite. La largeur a doit rester libre pour l'argument ; une borne uniforme sur a ou une efficacité en D demanderait un nouveau théorème.
