# 1er janvier 2027 — Rafraîchissement par mots injectifs et expansion couplée des arcs

Statut : preuve écrite d'une réduction conditionnelle nouvelle dans le journal ; nouveauté mondiale non établie, aucun minorant polynomial inconditionnel, aucune compilation Lean. Texte original CC BY 4.0 suivant LICENSING.md du dépôt ; pas de reprise de code tiers. Une seule difficulté : remplacer le certificat de rafraîchissement dense par un certificat tensoriel de degré logique polylogarithmique, sans perdre un carré du nombre de coordonnées. Ne pas confondre avec un minorant par moments ou rangs statiques : les moments de distances interviennent dans une implication géométrique de coûts de fils d'une identité tensorielle exacte, pas dans un test de la fonction cible.

## 1. Conjecture précise (non résolue)

Pour m tendant vers l'infini, q=3m, prendre X l'ensemble des mots injectifs de longueur m sur q symboles, D=(q)_m. Le graphe logique H remplace un seul symbole par un symbole absent ; degré orienté d=m(q-m)=2m². Les demandes sont a bits indépendants par arc orienté (deux arcs opposés portent deux demandes distinctes). Conjecture : pour une suite non bornée de m, il existe un entier a>=1 et un graphe physique G de degré au plus quatre sur X, une identité EXACTE sur F2 de ce tenseur d'égalités logiques comme somme de k>=1 contractions de cartes locales sur G, avec largeurs b_{je} non négatives entières au terme j, telles que

    max_j sum_e b_{je}² <= C² a² d² D,
    log2 k <= L a d,
    C+L = o(sqrt(log2 m)).

Les constantes peuvent donc être fixes ; a et les tables peuvent dépendre de m. Chaque arête de fourniture est comptée une fois (multiplicités permises). Pas d'exigence algorithmique sur la recherche des cartes, pas de calcul des contractions privées. Les signes mod 2 et les annulations entre termes doivent être préservés. Cette hypothèse ne découle pas des certificats précédents ; elle change la topologie logique et autorise une croissance modérée des constantes.

## 2. Théorème géométrique conditionnel (preuve écrite)

Fixer un tel certificat. On considère les espaces tests complets CAT(0) satisfaisant l'inégalité (3) de geometry.md de Gajesh ; si sa réalisation métrique est correcte, cela couvre ses prix admissibles. Pour placement f de X, écrire V=E_{x,y indépendants uniformes} dist(f(x),f(y))² et E_H l'énergie moyenne sur arcs orientés uniformes. Les résultats ci-dessous sur cubes et expansion valent indépendamment de la réalisation des prix.

### 2.1. Comparaison linéaire en m pour H

Dans tout CAT(0), pour un quadrilatère, la somme des deux diagonales carrées est au plus la somme des quatre côtés carrés : appliquer l'inégalité du milieu à la première diagonale pour chacun des deux autres points, puis le triangle et (r+s)²<=2r²+2s². Par induction sur la dimension, pour toute application F du cube binaire de dimension m, la moyenne des distances antipodales carrées est au plus la somme sur j des moyennes des distances carrées entre b et b xor e_j. En effet, couper selon le dernier bit ; pour chaque mot b des m-1 premiers bits, prendre le quadrilatère (b0, complement(b)0, complement(b)1, b1). La moyenne des deux diagonales est la moyenne antipodale du cube entier ; les côtés donnent exactement la moyenne des antipodales dans les deux couches, plus la moyenne des arêtes de dernière direction. Induction.

Soient U,Z un couple uniforme de mots injectifs à alphabets disjoints. Les 2^m hybrides coordonnée par coordonnée sont tous injectifs. Pour un bit de masque uniforme, ses deux hybrides antipodaux sont encore uniformes parmi les couples disjoints ordonnés (invariance et transitivité de Sym(q)). L'arête dans une direction j uniforme est uniforme parmi les arcs de H (invariance sous Sym(q) sur les arcs de direction fixe, et permutation des directions). Moyennant l'inégalité du cube :

    V_disjoint <= m E_H.

Pour U,Y indépendants uniformes, choisir Z uniformément parmi les mots injectifs n'utilisant aucun symbole de U ni Y ; il en existe car q>=3m. Les couples (U,Z) et (Y,Z) sont chacun uniformes parmi les couples disjoints, par invariance et transitivité. Le triangle quadratique donne

    V <= 4 V_disjoint <= 4m E_H.

Cette comparaison n'utilise aucune hypothèse de type de Markov pour les CAT(0).

### 2.2. Expansion simultanée des deux extrémités

Le groupe Sym(q) x Sym(m) agit sur X par permutation des symboles et des positions. Il agit transitivement sur X ET sur les arcs orientés de H : une permutation des positions aligne les coordonnées modifiées, puis une permutation de l'alphabet aligne les m+1 symboles distincts concernés.

Par Kassabov, Sym(n) admet des ensembles générateurs symétriques de cardinal borné et un trou spectral supérieur uniforme (math/0505624, Invent. Math. 170, 2007, DOI 10.1007/s00222-007-0065-y). C'est le seul théorème externe de graphes expanseurs employé ici. Le produit des deux groupes, avec union des générateurs des facteurs, a degré r borné et trou supérieur delta>0 uniforme (le noyau est la moyenne pondérée des deux opérateurs tensorisés ; chaque espace propre non constant a déficit au moins le plus petit poids multiplié par le trou correspondant). Les graphes de Schreier sur X et sur les arcs héritent de ce trou : relever une fonction par l'application orbite du groupe, dont les fibres ont même cardinalité ; moyenne, variance et énergie sont conservées. Les boucles et multiplicités des générateurs sont conservées.

Notons P le graphe auxiliaire sur X et P_A celui sur arcs ; le même générateur g agit sur les deux extrémités. Poser h(u,v)=dist(f(u),f(v)), mu=E_{arc} h. Par le triangle,

    |h(u,v)-h(gu,gv)|² <= 2 dist(f(u),f(gu))² + 2 dist(f(v),f(gv))².

Chaque marginale d'un arc uniforme de H est uniforme sur X, donc E_{P_A}(h)<=4 E_P(f). Poincaré SCALAIRE sur les arcs (normalisation énergie moyenne par arc) donne

    E_H = mu² + Var(h) <= mu² + (2/delta) E_P.

On n'a jamais supposé que P était un expanseur CAT(0) ; seul son trou scalaire est utilisé.

### 2.3. Paiement tensoriel de mu

Superposer G (complété à degré quatre par attentes) et P ; degré Delta=4+r borné, noyau K, énergie E_K. Choisir un arbre couvrant dans l'union connexe. La somme des carrés de longueurs des arêtes de fourniture, comme celle des arêtes de l'arbre, est <=Delta D E_K (majoration conservatrice). Donc longueur de l'arbre <=sqrt(Delta D(D-1) E_K). Par (3) de geometry.md, appliquée à l'identité exacte de la conjecture, puis Cauchy,

    a D d mu <= max_j sum_e b_{je} dist_e + (log2 k) longueur_arbre
             <= a D d sqrt(Delta)(C+L) sqrt(E_K).

L'arbre auxiliaire est autorisé par (3) : son coût est facturé ; aucune communication gratuite. Puis E_P <= Delta/r E_K. Ainsi

    V <= 4m [Delta (C+L)² + 2 Delta/(r delta)] E_K.

Le gain provient du couplage des extrémités et de l'inégalité de cube, pas du simple routage des demandes suivant m chemins de longueur m. Il est linéaire en m, contre m² pour une borne obtenue par composition suivie de Cauchy.

### 2.4. Degré et ordre, puis amorçage

Remplacer chaque sommet par un cycle de p ports, p puissance de deux fixe >=max(4,Delta), associer chaque arc du graphe K à un port, apparier les ports des arcs inverses ; les places restantes portent une attente. Degré trois. Pour tout placement des ports, choisir un représentant par cycle. Noter A la moyenne carrée de distance au représentant, E_I la moyenne carrée d'une arête orientée de cycle, E_J celle du matching. Chaque chemin interne a longueur au plus p, donc A<=p² E_I. Les ports occupés ont moyenne carrée au plus (p/Delta) A ; les arêtes actives ont moyenne au plus (p/Delta) E_J. Le triangle à trois segments borne E_K des représentants par 3(p/Delta)(2A+E_J) et V des ports par 3(2A+V des représentants). E_I,E_J <=3 E du graphe de ports. Ainsi la comparaison est multipliée par une constante dépendant seulement de p, avec un terme additif constant.

Compléter à la puissance de deux B suivante, B<2pD sauf égalité : attacher les nouveaux sommets comme feuilles à des anciens sommets distincts (degré trois avant cette étape), compléter tous les degrés à quatre par attentes. Projection sur les anciens sommets : chaque fibre a taille 1 ou 2, la densité de la mesure projetée est <=2, la moyenne carrée du déplacement est <=4 E du graphe final, et l'énergie sur l'ancien graphe est <=8/3 fois E finale. Le triangle à trois segments donne encore une perte absolue. Donc

    beta_B = O(m[1+(C+L)²]),  log2 B >= log2 D >= m log2(2m).

Sous C+L=o(sqrt(log m)), beta_B/log2 B -> 0. Le seuil <1/3 de 2027-01-01-gajesh-logarithmic-port-bootstrap.md est donc atteint. Sous ce lemme et la géométrie de Gajesh, une seule amorce fixe donne des graphes de degré quatre et d'ordres puissances de deux non bornés à comparaison Gamma uniforme, sans supposer de circuits de décalage bon marché. Si la suite compression-diagonale-transfert de la soumission est correcte, cela fournit un mécanisme suffisant pour un minorant NP n^(1+epsilon) inconditionnel après construction du certificat. Aujourd'hui le certificat manque ; aucun epsilon inconditionnel n'est obtenu. Aucun transfert IPS/EF général n'est démontré.

## 3. Tentatives non équivalentes et échecs exacts

A. Routage séparé des d destinations par des chemins physiques : une boule de rayon R en degré quatre a au plus 1+4 sum_{i=0}^{R-1}3^i sommets. Pour R=floor(log_3(d/8)), pour d assez grand, au moins d/2 des destinations de chaque origine sont à distance >R. La somme des largeurs, même avec multiplexage de paquets indépendants sur un chemin, est >= a D d R/2 ; Cauchy sur <=2D arêtes impose C=Omega(log d). Ce dépasse o(sqrt(log m)). Cela n'exclut PAS le codage tensoriel à annulations (conjecture). Obstruction de routage déjà connue dans sparse-logical-refresh, réappliquée ici.

B. Ne faire agir que Sym(q) : transitive sur sommets, mais conserve la coordonnée changée d'un arc ; m composantes d'arcs. Il n'y a pas de trou scalaire uniforme sur toute la distribution des arcs. Un placement réel dépendant uniquement de la première coordonnée et non constant a h nul sur toutes les autres directions, donc E_H >= m mu² par Cauchy conditionnel. La seule borne de mu ne suffit pas à remplacer E_H par O(mu²) uniformément. L'ajout d'une action expanseur de Sym(m) est essentiel dans cette preuve.

C. Nouveau mécanisme : expansion couplée sur arcs (et non seulement sur sommets) + cubes de mots injectifs. Ne donne pas une identité tensorielle par lui-même. Le verrou exact est la construction du certificat de §1 ; le degré logique 2m²=O((log D)²) est bien inférieur au degré de Bruijn 2^{Theta((log D)^{2/3})} de la note sparse-logical-refresh. Les deux conjectures ne sont pas déclarées logiquement comparables.

## 4. Tests réellement exécutés

JavaScript exact sur entiers sûrs, fonction verify publiée au commit 0d676a917385eccd08e5b31ae084eb70c8c2f650 : tests/arrangement_paired_expansion_test.js. Résultats m=1,2,3, D=3,30,504 ; d=2,8,18 ; 6,240,9072 arcs. Couples disjoints et cubes : 6,360,60480 ; 12,720,120960 inégalités de cube (droite et arbre tripode), 12,2880,1451520 occurrences d'arcs uniformément réparties avec multiplicités 2,12,160 ; orbites des arcs exhaustivement vérifiées par transpositions adjacentes, 4,12,20 inégalités de mouvement couplé ; 12 et 4320 triples de couplage rationnel pour m=1,2 (dénominateur commun). Toutes assertions réussies. Les générateurs adjacents employés dans le test ne sont PAS la famille à degré borné de Kassabov. Ces tests ne valident ni la réalisation métrique générale ni le certificat conjecturé.

## 5. Audit des sources, limitations

- Mission utilisateur relue. README et docs/complexity.md de research/p-vs-np ; quatre fichiers Lean exigés intégralement relus : DirectionObstruction cd142f560d90b36500a2729513aeccdc863dcef1, AdaptiveBranchCounterexample 581edc2793977fddac45297f441c8e1f24930e99, TransferEncodingObstructions 187268314042a664080c447f4dc2a140f13afde6, SparseZeroCutoff c5e8b46b2417942218a5327c97db716f0b132544. Commit historique cee50932184204f31f5347b1e4234f3611c56a98 accessible, note historique rank-branching consultée. Inventaire du journal et notes pertinentes sur amorçage, rafraîchissement parcimonieux, marche/repondération, obstruction de girth, coupure atomique relus ; pas de relecture exhaustive des centaines de notes. Pas de MISSION.md ni JOURNAL.md au chemin testé.
- Claude : anthropics/crypto-notes a9d52cd52f439085d5bcb306a8c318cd258878e9, note 000139 ; sept TeX diagonal, crossing, saving, invariant, halving, conversion, context et quatre Lean Main/DataMovement/Predictors/Language récupérés et inspectés par extraits (DataMovement et Language en entier). Théorème annoncé P > n(log n)^c pour un c>0 non chiffré, invariant sums signés dyadiques, approximation avec contrôle de l'erreur, diagonale 1/2 ; DataMovement est une disjonction sur translation ou lookup, pas deux minorants indépendants. Hypothèses de stage/conversion et coûts non éliminés par notre construction F2. Licence MIT/CC0, Lean v4.34.1 et axiomes usuels propext, Classical.choice, Quot.sound annoncés ; audit transitif et compilation non exécutés (lean/lake/elan absents), PDF raw inaccessible au rendu web. Pas de preuve reprise comme vérifiée. Le problème de réordonnancement a un majorant quasi linéaire ; le résultat annoncé en P ne sépare pas P et NP.
- Gajesh : source primaire https://github.com/Layr-Labs/circuitbreaker-llm-verifier/pull/1152 vérifiée directement par API GitHub : création 2026-12-15 20:04:21 UTC ; body relie explicitement le replay 71949bec-ddc8-4933-96ca-42263a7ed15f à db91ec1c-6ea5-4798-bae0-24a49353c4b0 ; head 6cec711c03c2c0ed2acd857c193e5049b9487b74, fermée non fusionnée. Correction des comptes rendus qui disaient le lien non corroboré. Les huit fichiers au SHA exact récupérés. B2 exact à une sortie, langage total NP uniforme, tous N>=N0, n sqrt(log2 n)/5, remainder.terms=[], lane_endpoint(1) : C(n)/n->infini, pas un exposant polynomial >1 déclaré. Pas de Lean ni de scripts d'audit dans les huit fichiers ; checks/experiments vides dans le manifeste inspecté ; ne pas assimiler les tests revendiqués dans le body à une vérification indépendante. Licence spécifique non établie. Notre preuve utilise (3), la classe CAT(0) des prix et le seuil antérieur : ces dépendances sont explicites, chaîne source non auditée complètement. H_M avec requêtes privées mathématiques n'est pas présenté comme P ou NP avant le transfert.
- Antériorités : Kassabov math/0503204 et math/0505624, Inventiones 2007 ; inégalité d'Enflo type 2 des CAT(0) classique. Mendel–Naor superexpanders et question de comparaison uniforme pour CAT(0) : une expansion scalaire ordinaire ne suffit pas. Prépublication du 29 décembre 2026 Reiner arXiv:2612.47259 annonçant des expanseurs cubiques symétriques, non utilisée. Recherche ECCC/arXiv/STOC/FOCS/CCC ciblée, non exhaustive ; Forbes–Shpilka–Tzameret–Wigderson CCC 2016, Grochow–Pitassi FOCS 2014, Razborov–Rudich, Aaronson–Wigderson, Chen–Hu–Ren ECCC TR25-184. Aucune priorité revendiquée pour les théorèmes externes ; nouveauté candidate = combinaison du certificat de fils, des cubes injectifs et du trou scalaire sur arcs, conduisant au seuil sous-logarithmique à degré logique polylog. Pas de franchissement établi des barrières de relativisation, preuves naturelles ou algébrisation. Aucun transfert vers IPS/Extended Frege avec extensions arbitraires. Même le minorant polynomial fixe NP envisagé ne suffirait pas à P != NP.
