# 24 décembre 2026 — Transport de réfutations IPS vers des axiomes booléens épaissis en caractéristique mixte

Statut : preuve mathématique écrite, non vérifiée par Lean ; tests polynomiaux exacts exécutés ; nouveauté non établie. Simulation de systèmes de preuves, aucune nouvelle borne inférieure. Texte CC BY 4.0, code de test Apache-2.0 suivant LICENSING.md.

## 0. Difficulté et provenance

Suite de claude-ips-tangent-extraction (d635a75f3ccd9dcf9b294e4936256a8d4cc4a7c1, tête initiale confirmée). Les axiomes booléens ordinaires détruisent l'extraction tangentielle du solveur de Claude. Peut-on les remplacer par des puissances, tout en conservant la puissance de l'IPS de RÉFUTATION, même avec extensions arbitraires ? De plus, peut-on transporter ce problème vers des anneaux de caractéristique 2^r, dans lesquels un mécanisme d'annulations entières de type Claude pourrait être étudié ? La réponse est affirmative pour les réfutations, avec un budget explicite, et fausse en général pour les conséquences.

Mission relue. Arborescence du journal recensée (40 notes datées au moment de la lecture, pas de réaudit exhaustif). Dernière note tangent-extraction relue intégralement ; notes rank-branching, direct-rehosting-degree-barrier, crossing-height-energy, integral-ips-interpolation, algebraic-witness-descent, ips-frobenius-syzygy-filling, ips-adic-flattening, ips-adic-precision-obstruction, ips-integral-path-lifting, integral-degree-restoration récupérées et lecture ciblée. README.md, docs/complexity.md, LICENSING.md récupérés. Quatre sources Lean intégrales relues : DirectionObstruction, AdaptiveBranchCounterexample, TransferEncodingObstructions et SparseZeroCutoff. Commit cee50932184204f31f5347b1e4234f3611c56a98 et note rank-branching accessibles, diff récupéré. Les quatre modules ne donnent pas de borne générale.

## 1. Théorème de simulation à coût contrôlé

Soit F=(f_1,...,f_m) une liste de polynômes entiers en n variables x, considérés modulo 2. B_i=x_i²-x_i. Autoriser des extensions acycliques z_j=G_j(x,z_<j), polynômes arbitraires sans division sur F2, avec DAG total S portes binaires +,*. Les alias et les constantes 0,1 sont gratuits. Autoriser comme prémisses les équations E_j=z_j+G_j ainsi que la Booleanité ORDINAIRE B(z_j)=z_j²+z_j de toutes les extensions. Le certificat peut être non linéaire en les placeholders et avoir degré arbitraire. On mesure le nombre de portes, pas le degré formel ou la longueur binaire totale d'un fichier.

Supposons un IPS de réfutation C de s portes sur F2 pour ces prémisses et les Booleanités originales. Pour tout ell>=0, q=2^ell et r>=1, il existe un IPS de réfutation sans extensions, sur R=Z/2^r Z, des prémisses F et W_i=(x_i²-x_i)^q. Son coût est au plus

    2[s+5S+ell(n+m)] + 2 floor(log_2 r) + 4.

Les constantes nécessaires sont 0,1,-1. La réciproque, d'un IPS de t portes sur R pour ces prémisses épaissies à un IPS sur F2 avec Booleanité ordinaire, coûte au plus t+ell n. Tous les polynômes F conservent leurs représentants entiers fixés. Il n'y a pas d'hypothèse de petite taille du circuit des F pour ce théorème de transfert du certificat seul.

## 2. Preuve en trois opérations (sans expansion)

A. Éliminer les extensions sur F2. Développer leurs définitions par substitution avec PARTAGE du DAG, noté g_j(x), au coût S. Pour chaque fil a du DAG calculant une valeur g_a, construire un certificat T_a(x;b) de g_a²+g_a à partir des seuls placeholders booléens b_i des x. Initialiser T_{x_i}=b_i, T_0=T_1=0. Pour les deux types de portes :

    T_{a+c}=T_a+T_c
    T_{ac}=T_a*g_c²+g_a*T_c.

L'identité (a²+a)c²+a(c²+c)=(ac)²+ac donne l'invariant formel. Chaque T vaut 0 à b=0, et vaut g_a²+g_a lorsque b=B(x). Une porte de multiplication du DAG requiert au plus quatre portes supplémentaires ; une addition en requiert une. Le DAG conjoint coûte au plus 5S, indépendamment du degré. Substituer dans C les z_j par g_j(x), leurs placeholders booléens par T_{z_j}, et ceux des E_j par 0. Le certificat obtenu D(x;Y,b) a taille au plus s+5S et vérifie D(x;0,0)=0, D(x;F,B)=1 sur F2. Cette étape accepte les extensions ordinaires dont la dérivée ne s'annule pas, contrairement à la note tangent-extraction.

B. Épaissir les axiomes booléens, sans toucher aux autres prémisses. Poser

    H(x;Y,W)=D(x^q;Y^q,W).

Frobenius sur F2 donne F(x^q)=F(x)^q et B(x^q)=B(x)^q. Donc H(x;F,B^q)=D(x^q;F(x^q),B(x^q))=1. H(x;0,0)=0. On ne recalcule pas les puissances à chaque porte : seulement les n+m entrées, au coût ell(n+m) par carrés successifs, même si les degrés sont exponentiels. Taille t0 <= s+5S+ell(n+m). L'égalité des deux sorties est formelle, pas seulement sur les bits.

C. Relèvement en caractéristique mixte. Reprendre le DAG H avec +,* et 0,1 dans Z/2^r Z, noté Hhat. Il est faux en général que Hhat(x;0,0)=0 : une annulation modulo 2 peut être non nulle modulo 4. Corriger par

    K(x;Y,W)=Hhat(x;Y,W)-Hhat(x;0,0).

Cette correction formelle coûte au plus 2t0+1. Après substitution des prémisses, K=1 modulo 2, donc le polynôme 1-K a tous ses coefficients divisibles par 2 dans R. Le certificat final

    J=1-(1-K)^r

vaut exactement 0 lorsque tous les placeholders sont nuls et exactement 1 après leur substitution, puisque (2R[x])^r=0. L'exponentiation binaire ajoute au plus 2 floor(log_2 r) portes, plus deux soustractions. Le budget annoncé inclut un arrondi d'une porte. Aucun coefficient de haute précision ni quotient polynomial à calculer, aucune division. La preuve se déroule dans l'anneau polynomial, pas par évaluation sur le cube.

Réciproque : réduire tous les coefficients d'un certificat sur R modulo 2, puis substituer les placeholders W_i par b_i^q, au coût ell n, ce qui restaure les prémisses ordinaires. Un IPS sans extensions est évidemment permis par l'IPS avec extensions. CQFD.

## 3. Conséquence quantitative et limites (pas de borne déjà obtenue)

La puissance d'un IPS de RÉFUTATION général sur F2, extensions acycliques quelconques incluses et comptées, est donc équivalente, à facteur constant et terme additif O(ell(n+m)+log r) près, à celle du modèle sans extensions sur Z/2^r avec axiomes booléens épaissis. Pour des familles d'instances de longueur O(n) avec m=O(n), choisir ell=O(log n), log r=O(n log n) permet de travailler avec q polynomialement grand et r exponentiellement grand tout en gardant un surcoût O(n log n) en portes. Une future borne Omega(n^(1+delta)) dans ce modèle donnerait effectivement une borne de même ordre pour les réfutations IPS sur F2 avec extensions ; elle ne se limiterait pas à un fragment de faible degré. C'est une réduction de l'objectif, non la preuve de cette borne. Le paramètre r décrit la caractéristique et ne rend pas les opérations sur des entiers de r bits gratuites en complexité binaire ; la mesure est EXCLUSIVEMENT le nombre de portes arithmétiques.

Les B_i^q s'annulent sous une perturbation nilpotente de taille q autour d'une racine booléenne, au sens formel lorsque l'idéal des perturbations a puissance q nulle. Cela permet d'étudier un problème équivalent de réfutation sur des anneaux avec nilpotents. Le prochain verrou est de construire, pour une famille explicite de CNF, une extraction de complexité depuis le certificat de 1 dans ces anneaux ; le solveur tangent de Claude exploite une cible non constante et n'est pas cette extraction. Pas de nouvelle borne sur les circuits booléens, pas de passage démontré de P à NP, pas de borne EF. Une simulation polynomiale EF vers IPS ne conserve pas automatiquement une borne seulement n^(1+delta).

Deux tentatives non équivalentes et contre-exemples :
- Transférer directement toute conséquence (et donc la cible x_0 de la note précédente) avec le même budget : faux même pour l'existence. Sur F2[x], de F=x² et B=x²+x on dérive x=F+B. Pour q>=2, (F,B^q) est contenu dans (x²), donc x n'est pas dans cet idéal. Frobenius préserve la cible constante 1 mais remplace x par x^q. Pour le système homogène inversible de Claude x_0 appartient certes déjà à l'idéal linéaire ; le contre-exemple ne donne aucune borne sur le coût de son certificat.
- Déduire une identité intégrale de la famille de relèvements à toutes les précisions : faux en général, même sans limite de coût. L'idéal (3) est propre dans Z mais 3 est inversible modulo tout 2^r. On peut adjoindre les B_i^q : évaluer x=0 et réduire mod3 donne encore une obstruction. Pour les CNF booléennes contradictoires l'existence de certificats entiers est une autre question, et le coût n'est pas contrôlé par notre construction. Aucune conclusion de caractéristique zéro n'est obtenue.

Une troisième tentative naïve, relever le DAG sans la soustraction Hhat(x;0,0), échoue (684 cas exacts ci-dessous). Exemple D=x+x+Y+B, avec F=B+1 sur F2 : l'axiome formel de zéro est vrai mod2, mais le relèvement avec placeholders nuls vaut 2x mod4. La correction est indispensable.

## 4. Contrôles exacts exécutés

Python 3, dictionnaires de monômes à exposants entiers, coefficients modulo 2^r, aucune réduction x²=x ; graine 20261224. Script claude_ips_thickening_test.py joint au rapport, SHA256 524c5e250e68cdb580954c947ebb7d0d95932c2b33d23dabbc4a0e384e52d6be. 80 DAG aléatoires de cinq portes sur deux variables, deux constantes, avec + et *. Contradiction testée : F=g²+g+1, E=z+g, B_z=z²+z, certificat C=(Y+B_z+E²+E)^2+z+z. Valide formellement sur F2 et non linéaire en les placeholders. Utiliser ell=0,1,2,3 et r=1,2,3,5 ; les B_i épaissis sont les représentants entiers (x_i²-x_i)^q. Résultats : 80 identités de transport d'extension, 160 identités du certificat original, 320 identités épaissies, 1280 identités de réfutation et 1280 identités de zéro après relèvement, 684 contre-exemples au relèvement brut non corrigé. 6 contrôles de divisibilité pour la conséquence x, 64 inversions de 3 modulo des puissances de 2. Tous les contrôles de la version finale réussissent ; tests de mécanismes locaux, pas de vérification asymptotique de Claude ni de certificat sur une famille difficile.

Reproduction minimale (SymPy, indépendante du test complet) :
```python
import sympy as sp
x,y=sp.symbols('x y')
B=x*x-x
for q in (1,2,4,8):
    for r in (1,2,3,5):
        mod=2**r
        # F=x²+x+1, certificat standard D=x+x+Y+b.
        # Hhat=x^q+x^q+Y^q+W; soustraire la valeur à zéro.
        K=(x*x+x+1)**q+B**q
        assert sp.Poly(1-(1-K)**r-1,x,modulus=mod).is_zero
```

## 5. Audit Claude, Gajesh et antériorités

Claude : version a9d52cd52f439085d5bcb306a8c318cd258878e9, https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits ; licence MIT/CC0 1.0 confirmée dans README racine. Sept sources TeX demandées et quatre modules Lean prioritaires récupérés à la version indiquée, lecture ciblée. Blob PDF c9a23a3045a8b77f737150d491e11475c74202ab, raw inaccessible au visualiseur. Main relie no_cheap_data_movement, signed_predictor_bound, quantum_predictor_bound, guessing_is_hard, lookupParity_is_hard, superlinear_bound et solving_is_hard. DataMovement.lean relu intégralement : disjonction sur l'existence de Stage ; le cas favorable utilise Stage.halving_of_lookups et no_halving, l'autre stage_of_translations. Predictors amortit les overheads sur plusieurs niveaux ; Language transfère la difficulté à un langage de P. Statements annonce l'inégalité à toutes grandes longueurs et SolvingIsHard pour matrice Sparse, sous promesse d'inversibilité. Le coût source est en portes B2 non uniformes, le saving est en énergie des charges, pas directement en portes. Le contexte indique O(n log n) pour le langage de permutation et exponent c indéterminé, inférieur à 10^-14 dans la preuve papier. Aucun renforcement polynomial pour ce même langage n'est possible. Notre modèle d'anneau n'est pas celui des sommes signées réelles de Claude ; aucun transfert de ses croisements vers J n'est prouvé.

README Lean externe indique Lean 4.34.1 et uniquement propext, Classical.choice, Quot.sound. Le dépôt personnel annonce Lean 4.8.0. Vérification du PATH : lean, lake, elan absents. Aucune compilation Lean ni audit transitif des axiomes exécuté. Aucun code de Claude copié dans le catalogue Lean.

Gajesh : recherche Web de UUID 71949bec-ddc8-4933-96ca-42263a7ed15f, zero remainder, lane projection sans résultat primaire exact ; SHA 6cec711c03c2c0ed2acd857c193e5049b9487b74 retenté dans les deux dépôts Gajesh2007/superlinear-circuit-bounds et Gajesh2007/math, HTTP 422 dans les deux. Manuscrit distinct du 15 décembre à https://github.com/Gajesh2007/superlinear-circuit-bounds/tree/3380d1789ba4c56e32ae504e7971a57f5ae09e7e, LICENSE MIT confirmée ; arbre vérifié sans Lean. paper2 définit explicitement la macro PP comme mathsf P (pas la classe de majorité PP) et revendique n(log_2 n)^sigma_0, donc n(log log n)^R pour chaque R fixé, au modèle B2. Le réseau admet des facteurs locaux et charges variant arbitrairement selon les lanes. Ces revendications ne sont pas auditées intégralement et ne certifient pas n sqrt(log_2 n)/5. paper1 et la note Williams (13 décembre) sur SPACE[O(n)]/ATIME[O(n)] ne garantissent pas un langage P ou NP. Pas de capture Valid prise comme preuve.

Antériorités ciblées (non exhaustives) : Grochow–Pitassi FOCS 2014/JACM 2018 https://arxiv.org/abs/1404.3820 ; Forbes–Shpilka–Tzameret–Wigderson CCC 2016, https://theoryofcomputing.org/articles/v017a010/ (conversion IPS non linéaire, coût dépendant d'hypothèses) ; Hakoniemi–Limaye–Tzameret STOC 2024 https://eccc.weizmann.ac.il/report/2024/079/ ; Behera–Limaye–Ramanathan–Srinivasan ICALP 2025 https://drops.dagstuhl.de/storage/00lipics/lipics-vol334-icalp2025/html/LIPIcs.ICALP.2025.22/LIPIcs.ICALP.2025.22.html ; Chatterjee et al. ECCC TR25-098 https://eccc.weizmann.ac.il/report/2025/098/ et TR26-166 https://eccc.weizmann.ac.il/report/2026/166/ (fragments, simulation Frege conditionnelle ou non commutative). Les opérations Frobenius, nilpotence et substitution sont classiques. La note ips-adic-flattening précédente travaille sur les jets et puissances de l'idéal, et ips-frobenius-syzygy-filling sur les syzygies ; ne pas annoncer ces techniques comme nouvelles. Aucun énoncé identique de la simulation combinée à ce budget n'a été identifié dans la recherche ciblée. Nouveauté non établie.

Barrières : Baker–Gill–Solovay, Razborov–Rudich, Aaronson–Wigderson STOC 2008 (https://eccc.weizmann.ac.il/report/2008/005/), Chen–Hu–Ren arXiv:2511.14038. La simulation inspecte le DAG mais ne sépare aucune classe ; n'est pas un franchissement démontré de la relativisation, des preuves naturelles ou de l'algébrisation. Pas de propriété de table de vérité fournie. Pas de nouvel argument d'amplification de la borne de Claude.

Bilan : les extensions booléennes arbitraires et les puissances des axiomes ne constituent plus une restriction de puissance pour les réfutations IPS sur F2, même après relèvement à la caractéristique 2^r, au budget indiqué. La difficulté non résolue est une borne de réfutation dans ce modèle, et non le transport des certificats. Entrée séparée du catalogue Lean vérifié. Écriture exclusivement research/p-vs-np, aucun email.
