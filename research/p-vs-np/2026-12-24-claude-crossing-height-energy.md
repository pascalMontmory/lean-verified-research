# 24 décembre 2026 — Compression des croisements : hauteur linéaire et constante d'énergie améliorée

Statut : preuve mathématique écrite, contrôles exacts exécutés, pas de compilation Lean, originalité non établie. Raffinement quantitatif local de Claude, pas de nouvelle borne de circuits, pas de séparation P/NP ni IPS/EF.

## 0. Audit et provenance

Mission relue. Branche initiale observée 5480fcd32862090ab0f32d2376078b8186b4ce36 ; main 22b5f0382c45a77b13d30a4354fe28f7d193f1b1. Arborescence du journal recensée, note précédente algebraic-witness-descent consultée (début/conclusion), note rank-branching et diff cee50932184204f31f5347b1e4234f3611c56a98 récupérés ; README et docs/complexity consultés. Quatre sources Lean requises relues : DirectionObstruction (cubic witness), AdaptiveBranchCounterexample (branche effective), TransferEncodingObstructions (annulations F3), SparseZeroCutoff (noyau des projections). Rien dans ces quatre sources ne démontre la compression de Claude.

Source primaire : https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits ; dépôt dual MIT/CC0 1.0, selon README racine. En particulier tex/saving.tex, blob bc297a6f7408439b61a6318b90ee5e6b71c3c149, lemmes cross, pair, proposition saving ; sources tex/diagonal, crossing, invariant, conversion, context, halving et Lean/Superlinear/{Main,DataMovement,Predictors,Language} récupérées et lecture ciblée. Le PDF existe dans le dépôt, mais ouverture web échouée ; travail sur source TeX, non sur rendu PDF. Le README Lean externe annonce 4.34.1, Mathlib, seuls axiomes propext, Classical.choice, Quot.sound. Notre version est 4.8.0 selon README. Aucun import de code externe ni affirmation de compatibilité ; lean et lake absents du runtime. Pas d'audit transitif ni de compilation indépendante.

Chaîne auditée : no_halving -> stage_of_translations -> Stage.halving_of_lookups (avec hypothèses de coût) -> no_cheap_data_movement ; cheap_data_movement_of_predictors -> signed_predictor_bound -> quantum_predictor_bound -> lookupParity_is_hard -> superlinear_bound. Invariant sums comptent les variables et arguments par site et utilisent une échelle en w bits ; la comparaison est modulo 1 avec erreur, pas une accélération d'évaluation. Le cas translation/look-up de halving.tex laisse un exposant indéterminé ; l'amélioration d'une constante ne suffit pas à le déterminer. Les réseaux de permutation ont déjà des circuits quasi linéaires.

Soumission GPT recherchée par SHA 6cec711c03c2c0ed2acd857c193e5049b9487b74, UUID 71949bec-ddc8-4933-96ca-42263a7ed15f, Gajesh2007, recherche web et GitHub search_commits (aucun résultat), lien X inaccessible. Aucun texte primaire ni Lean identifié ; ne pas assimiler à l'article distinct Superlinear Circuit Lower Bounds for Element Distinctness. Le problème CS-16 de we-solve ne liste pas cette soumission. La borne n sqrt(log_2 n)/5 et la classe NP restent alléguées, pas vérifiées. Claude concerne P et B2 (et extensions quantiques), donc aucune comparaison définitive avec la soumission GPT.

## 1. Verrou unique : améliorer la réécriture exacte de deux faisceaux

On conserve intégralement le modèle de Claude et ses deux bipartitions. La conjecture de travail est que l'interpolation décalée permet une hauteur O(N), au lieu de O(N²), tout en améliorant les deux exposants des nombres de produits. Le paramètre de hauteur est le nombre de bits logarithmique des facteurs, pas le coût de calcul du réseau.

Proposition (raffinement de Lemma cross). Pour N>=0, le tenseur 2^N [a=b][a'=b'] sur quatre mots de N bits est somme de deux familles de produits entiers. La première sépare (a,a') de (b,b'), la seconde (a,b') de (a',b). Après bourrage de zéros leurs nombres sont 2^r, 2^r', avec

r <= (7/8)N+6, r' <= (127/64)N+2,

et chaque facteur a valeur absolue <= 2^{8(N+1)}.

À comparer aux garanties publiées r<=0.9N+51.2, r'<=511N/256+2, hauteur 512(N+1)^2. Le gain ne résulte pas d'un argument de rang inférieur ; c'est une construction exacte multi-coupes.

## 2. Démonstration : coefficients décalés

Pour les bits a,a',b,b' poser iota=[a=a'][b=b'], alpha=(a-b')(a'-b), beta=2iota-alpha. Alors beta-alpha=2[a=b][a'=b'], et beta est somme de trois produits sur la seconde coupure :
[a!=b'][a'!=b]+2[a=b'=0][a'=b=0]+2[a=b'=1][a'=b=1].
Alpha est un produit sur cette seconde coupure, au plus quatre sur la première (choisir a,a'). 2iota est un produit sur la première. Facteurs de magnitude <=2.

Poser u=floor(9N/50), v=floor(8N/25), D=v-u+1. Utiliser les binomiaux généralisés (entiers pour argument entier) et
P(j)=(-1)^u sum_{l=0}^{D-1} (-2)^l binom(j-u,l).
Pour u<=j<=v le binôme ordinaire annule les termes l>j-u et donne P(j)=(-1)^j. Par Vandermonde décalé,
P(j)=sum_{i<D} c_i binom(j,i),
c_i=(-1)^u sum_{l=i}^{D-1}(-2)^l binom(-u,l-i).
L'identité de Vandermonde suit de la multiplication des séries formelles (1+z)^j(1+z)^(-u), ou de l'identité polynomiale. Aucun dénominateur dans c_i. Pour u>=1, |binom(-u,t)|=binom(u+t-1,t)<=2^{u+t}; u=0 est immédiat. Ainsi |c_i|<=D 2^{u+2D}<=2^{u+3D}. Pour 0<=j<=N, |P(j)|<=2^{N+u+3D}. C'est la réduction de hauteur : au lieu de majorer récursivement chaque coefficient, on exploite une translation de base de Newton en une seule convolution.

Pour S subset [N], écrire alpha^S produit des alpha_i (de même pour beta). La somme exacte est sum_S (-1)^|S| alpha^S beta^{S^c}. Remplacer le signe par P dans le premier morceau et garder le reste dans le second. Le premier est
A=sum_{I, |I|<D} c_|I| alpha^I (2iota)^{I^c},
par dénombrement des I subset S ; le second est
B=sum_S ((-1)^|S|-P(|S|)) alpha^S beta^{S^c},
supporté uniquement hors [u,v]. Chaque morceau a donc la décomposition souhaitée. A+B égale exactement le tenseur, sans hypothèse sur le réseau englobant ; toute contraction entière conserve cette égalité. Les termes après factorisation ont facteur <=2^N avant insertion du coefficient. Après absorption d'un coefficient dans un seul facteur, la borne <=2^{2N+u+3D+1}<=2^{8(N+1)} suit de u<=9N/50 et D<=7N/50+2. N=0 satisfait également les bornes. Pas de division sauf normalisation par 2^N, compatible avec l'échelle dyadique ; ne pas remplacer par une annulation dans F3.

## 3. Comptage exact, deux exposants améliorés

Le nombre de produits du premier morceau est au plus R1=sum_{i<D} binom(N,i)4^i. Pour i<=D-1, 32^{D-1-i}>=1 ; d'où R1<=(9/8)^N 32^{D-1}. Puis D-1<=7N/50+1, et (9/8)*2^(7/10)<2^(7/8), vérifiable par 9^200<2^635. Donc R1<=2^{7N/8+5}. Prendre le plafond du logarithme (et zéro si R1=0) donne r<=7N/8+6.

Pour le second, R2=sum_{j<u ou j>v} binom(N,j)3^{N-j}. Pour j<u, multiplier par (2/3)^{j-9N/50}>=1 ; pour j>v, multiplier par (3/2)^{j-8N/25}>=1. Les deux queues sont respectivement <=((11/3)(3/2)^(9/50))^N et <=((9/2)(2/3)^(8/25))^N. Chacune est <=2^{127N/64} par les comparaisons entières
11^1600 < 2^3463 * 3^1312,
9^1600 < 2^4263 * 3^512.
Ainsi R2<=2^{127N/64+1}, r'<=127N/64+2 (r'=0 si R2=0). Ces comparaisons évitent tout arrondi flottant.

## 4. Propagation au lemme des deux fils : M amélioré

Reprendre sans changement les deux constructions de gadgets et les estimations de Lemma pair dans saving.tex. Pour des charges p0,p1<=y, écrire n=max(p0,p1), delta=|p0-p1|, p=p0+p1, Sigma=p0²+p1² ; p²=2Sigma-delta². Une décomposition sur la seconde coupure avec exposant s donne énergie outward <=(s+1)^2/2 ; sur la première avec exposant t, énergie inward <=t²+p1². Les exposants triviaux s=t=p sont possibles par indexation d'une paire d'arguments.

Choisir H=128 (au lieu de 40*256), A0=204H², A1=20. À O(y+1) près, il faut
(A0/2)s0²+20(t0²+p1²)<=(A0+19)Sigma,
où s=s0+O(1) et t=t0+O(1) sont des majorants. On peut toujours absorber les termes linéaires et constants dans c1(y+1), avec c1 absolue.

* Si H delta>n, garder le tenseur entier dans le premier morceau et zéro dans le second, s0=t0=p. (A0/2)p²<=A0 Sigma-102n² ; 20(p²+p1²)<=100n².
* Si H delta<=n, compléter le mot court par des zéros et appliquer §1 aux n bits, puis multiplier par 2^{y-n}. Pour le premier morceau s0=p, t0=(7/8)n. Le premier terme <=A0 Sigma ; 20(1+(7/8)^2)n²=35.3125 n² < 19(1+(127/128)^2)n²<=19Sigma.
* Pour le deuxième morceau s0=(127/64)n et t0=p. p-s0>=n/128, p+s0>=n ; donc p²-s0²>=n²/128>=n²/H². On retrouve (A0/2)s0²<=A0 Sigma-102n² et le majorant 100n² pour la seconde contribution.

Ainsi le même énoncé pair vaut avec A0 et A1 ci-dessus, et la hauteur des quatre gadgets peut être bornée par O(y+1) plutôt que O((y+1)^2) : les facteurs sont de taille binaire O(n+1), la multiplication par 2^{y-n} ajoute <=y bits, et la somme de <=2^{2y+O(1)} produits ajoute O(y+1) bits. Les bornes de charge 2y+O(1) demeurent. Le cas n=0 est absorbé par la constante additive. La proposition saving choisit M=32(A0+A1). En réutilisant ses étapes de coloriage, indexation et choix de fusion sans les modifier, ce remplacement donne comme candidat M=106955392 au lieu de 684510413440, rapport ~6399.96. La preuve locale de l'inégalité est complète sur papier ; la propagation à toutes les contraintes de tameness et aux constantes de l'ensemble du formalisme n'a pas été réauditée. Ne pas annoncer une amélioration démontrée du théorème final de Claude.

## 5. Contrôles exacts exécutés

Python entier/Fraction, sans Lean. Trois comparaisons de puissances entières ci-dessus vraies. N=0..400 : 80 601 contrôles de P(j) (égalité des bases décalée et ordinaire et signe sur fenêtre), 401 paires de majorations de R1/R2, toutes réussies. 70 404 quadruplets de mots : tous les 16^N pour N=1..4 et 100 quadruplets aléatoires (seed 20261224) pour chacun de N=5,10,20,40,60. Évaluation indépendante des deux polynômes en z, produits de (2iota_i+alpha_i z) et (beta_i+alpha_i z), puis A=produit scalaire des coefficients du premier avec c_i, B=produit scalaire de ceux du second avec (-1)^j-P(j). Toutes les assertions A+B=2^N[a=b][a'=b'] réussies. 253 970 contrôles rationnels des inégalités d'énergie principales pour n=1..500, toutes charges p0,p1 dont max=n, deux orientations et deux morceaux le cas échéant. Les tests ne certifient pas les transformations de réseau ou les preuves asymptotiques.

## 6. Antériorités, limites et prochaine difficulté

Alman–Williams, Probabilistic Polynomials and Hamming Nearest Neighbors, arXiv:1507.05106 : interpolation typique connue, citée par Claude. Hrubes, A Subquadratic Upper Bound on Sum-Of-Squares Composition Formulas, CCC 2024, doi:10.4230/LIPIcs.CCC.2024.12 : deux coupures, modèle distinct. Décomposition fermionique récente https://lemmata.iol.berlin/crossing-decomposition : utile à comparer, ne pas confondre équilibre des coupures avec exigence r<N. La nouveauté de l'optimisation ci-dessus n'est pas établie ; base de Newton décalée et Vandermonde sont classiques.

Pour IPS : Santhanam–Tzameret, Iterated Lower Bound Formulas, STOC 2021, ECCC TR21-138, SIAM J Comput doi:10.1137/21M1447519, donnent une famille CNF dont l'absence de preuves IPS polynomialement bornées équivaut à VP!=VNP. C'est l'antériorité centrale à toute diagonalisation vers IPS/EF. Forbes–Shpilka–Tzameret–Wigderson CCC 2016/arXiv:1606.05050 donne les transferts pour classes restreintes et familles fonctionnelles, non pour tous les certificats. Forbes–Shpilka–Volk STOC 2017/arXiv:1701.05328 traite les barrières naturelles algébriques. Claude context.tex explique pourquoi son démontage en portes bornées ne relativise ni n'algébrise et ne fournit pas une propriété naturelle des tables de vérité. Notre raffinement hérite de cette dépendance structurelle, mais ne franchit pas à lui seul ces barrières pour IPS ou P/NP. Bibliographie ciblée non exhaustive.

Verrou suivant (ne pas répéter le calcul local) : suivre l'impact réel de la hauteur linéaire et du nouveau M à travers saving, loads, degree, conversion et halving. Identifier si l'explosion dominante provient du facteur de croissance des degrés ou de la réduction de groupe, et si une nouvelle mesure de charge préserve la tameness. Même si M baisse, aucune implication P=NP -> halving n'est établie. Une borne polynomiale de taille de circuits sous P=NP ne donne pas une surcharge sous-logarithmique, et le problème de permutation possède déjà des circuits quasi linéaires. Pour IPS/EF il faudra un nouveau mécanisme de compression compatible avec les extensions arbitraires ; ne pas identifier somme signée et certificat IPS. Le journal sépare cette preuve écrite des théorèmes formellement vérifiés.
