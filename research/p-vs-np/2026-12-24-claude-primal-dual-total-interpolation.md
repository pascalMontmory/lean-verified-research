# 24 décembre 2026 — Dualité totale, certificats IPS linéaires et coût de l'interpolation

Statut : preuve écrite du pont algébrique et booléen, contrôles exacts exécutés, nouveauté non établie. La borne d'interpolation dépend explicitement du théorème 1.3 de Claude, qui n'a pas été recompilé ni complètement réaudité ici. Ce n'est pas une nouvelle borne inférieure IPS, EF ou P/NP. Texte original CC BY 4.0, code original Apache-2.0 selon LICENSING.md.

## 0. Difficulté unique et reprise du journal

Après 87ff45ba38835b0b4df7174414f22db7924da349, abandonner pour cette session la troncature générique et exploiter une autre conséquence de la contradiction diagonale : la séparation entre résolution d'un système creux et vérification. Peut-on transporter cette difficulté vers la complexité des preuves sans l'hypothèse d'inversibilité, ni restriction de degré imposée au système de preuve ? Le résultat ci-dessous donne un transfert vers l'interpolation quantitative, mais montre aussi exactement pourquoi ce transfert ne donne pas une borne IPS/EF.

Mission relue dans la consigne. Tête initiale research/p-vs-np 87ff45ba38835b0b4df7174414f22db7924da349 ; main 22b5f0382c45a77b13d30a4354fe28f7d193f1b1. Arborescence du journal recensée, notes normalized-nonuniform-truncation, unequal-crossing-stage-audit, rank-branching, constructive-syzygy-transport, algebraic-witness-descent, positive-guard-transfer, disjunctive-path-division et scalar-bezout-transport récupérées et lues de manière ciblée ; pas de relecture exhaustive de toutes les preuves. README.fr.md, docs/complexity.md, lean/Complexity/README.md et LICENSING.md consultés. Les quatre sources Lean requises relues intégralement : DirectionObstruction cd142f560d90b36500a2729513aeccdc863dcef1 (témoin cubique), AdaptiveBranchCounterexample 581edc2793977fddac45297f441c8e1f24930e99 (branche non suivie), TransferEncodingObstructions 187268314042a664080c447f4dc2a140f13afde6 (marquage détruisant les annulations), SparseZeroCutoff c5e8b46b2417942218a5327c97db716f0b132544 (projection rang un). Commit cee50932184204f31f5347b1e4234f3611c56a98 accessible, note historique rank-branching consultée. Aucun de ces modules ne donne une borne générale.

## 1. Théorème de totalisation (inconditionnel)

Corps F2, n >= 1. A est une matrice n x n fixe, avec au plus trois coefficients non nuls par ligne et colonne. Les variables communes sont u,v dans F2^n. M=A+diag(u), e=(1,0,...,0).

Deux relations à témoins disjoints :

L(u,v;x): Mx=v et e^T x=0.
R(u,v;y,b): M^T y=b e et y^T v=1, b dans F2.

Pour chaque u,v exactement une de ces relations possède un témoin. En effet, U=M(ker e^T) est un sous-espace ; L signifie v dans U. Si v hors U, étendre une base de U par v, puis en une base du corps vectoriel, et choisir la forme linéaire qui s'annule sur U et vaut 1 sur v. Son représentant y satisfait M^T y dans (ker e^T)^perp=span(e), d'où b. Réciproquement tout témoin de R annule U mais pas v. Cela couvre les matrices singulières et même les seconds membres hors de l'image de M.

Sur la promesse M inversible, l'indicatrice de R est exactement la première coordonnée de M^{-1}v. La fonction totale f_A(u,v)=1 iff R possède un témoin est dans P pour une famille A calculable en temps polynomial : élimination de Gauss sur Mx=v et x_0=0. Pas de calcul de déterminant, ni de certificat d'inverse dense dans les relations.

Deux tentatives non équivalentes échouent :
- deux témoins primaux Mx=v,x_0=0 et Mz=v,z_0=1 ne sont pas disjoints : n=1, M=0, v=0 ;
- fixer b=1 dans R laisse un trou : n=1, M=0, v=1, aucun témoin primal ni dual avec b=1. Avec b libre, y=1,b=0 est un témoin. Cela est essentiel à la totalisation.

## 2. Certificat IPS de taille linéaire, puis passage exact à la CNF

Dans l'anneau polynomial F2[u,v,x,y,b], poser F_i=(Mx)_i+v_i, G_j=(M^T y)_j+b e_j, H=x_0, K=y^T v+1.

Identité formelle (pas seulement modulo les axiomes booléens) :

    sum_i y_i F_i + sum_j x_j G_j + b H + K = 1.

Les deux occurrences de y^T Mx s'annulent coefficient par coefficient, puis y^T v et b x_0 s'annulent. Avec des variables formelles de prémisses p_i,q_j,h,k, le certificat C=sum y_i p_i+sum x_j q_j+b h+k satisfait C(z,0)=0 et C(z,F,G,H,K)=1. C'est un IPS Hilbert-like de O(n) portes fan-in deux, sans division, sur toutes les entrées, sans axiome de Booleanité, et non une borne inférieure de degré.

Passage à une CNF scindée :
1. Pour chaque ligne, un produit u_i x_i et une chaîne XOR ajoutant les <=3 termes A_ij x_j, puis une égalité avec v_i. Sur le côté dual, même procédé par colonne, avec le terme b dans la colonne 0. H est une clause unitaire.
2. Pour K, n produits y_i v_i et n-1 XOR, puis une clause unitaire imposant le résultat à 1. Les nouvelles variables sont privées de leur côté respectif. Toutes les relations locales ont au plus trois variables distinctes.
3. Pour une relation locale, inclure une clause pour chaque affectation locale interdite. Pour une clause C fausse à une affectation a des variables locales, son polynôme d'annulation est delta_a=prod_{a_i=1} z_i prod_{a_i=0}(1+z_i). Le résidu local (z+ab pour AND, z+a+b pour XOR, a+b pour égalité, a+c pour une unité) est multilinéaire et vaut 1 précisément sur ces affectations ; donc il est exactement la somme des delta_a comme polynôme. C'est l'unicité de l'interpolation multilinéaire sur le cube, pas une identification de polynômes arbitraires avec leurs fonctions.
4. La somme des résidus d'une chaîne télescope, donnant F_i, G_j ou K ; le résidu de H est H. Remplacer chacun dans l'identité ci-dessus par la somme de ses polynômes de clauses. Cela donne un certificat linéaire en les placeholders de clauses, chaque occurrence ayant pour multiplicateur y_i, x_j, b ou 1. Le nombre de relations est au plus 12n+2 : 3n AND, au plus 7n XOR, n égalités binaires, n+2 unités. Au plus 43n+2 clauses (quatre par AND/XOR, deux par égalité, une par unité). La CNF a O(n) occurrences et le certificat IPS O(n) portes, même si les noms des variables et le codage binaire du circuit peuvent coûter O(n log n) bits. Il s'agit aussi d'une identité Nullstellensatz de degré total au plus quatre après expansion des clauses ; aucune borne de degré n'est utilisée pour la conséquence de taille.

La scission est conservée exactement : auxiliaires de L et R disjoints. Un interpolant vaut 0 si L est satisfaisable, 1 si R est satisfaisable. Les relations sont totales et disjointes, donc l'interpolant est unique sur tout le cube : f_A. La CNF est uniformément constructible dès que A l'est.

Substitutions arbitraires : l'identité polynomiale reste une identité après tout homomorphisme F2[z] -> F2[t] (y compris des polynômes non multilinéaires de degré arbitraire, avec partage des sous-circuits). Pour des substitutions représentées par un DAG de S portes pour toutes les variables, le certificat composé coûte O(n+S) portes en partageant le DAG. Cela ne préserve la scission d'interpolation que si les dépendances des variables restent du côté autorisé ; pas de revendication d'invariance de l'interpolant sous des extensions mélangeant les variables privées. Des définitions d'extension ajoutées comme prémisses peuvent être ignorées par ce certificat.

Pour EF, une réfutation polynomiale peut être écrite directement : déduire chaque relation de porte de ses clauses (tautologies de taille constante), multiplier les parités des lignes par y_i et celles des colonnes par x_j en utilisant la distributivité booléenne AND/XOR, développer en au plus O(n) termes, les réordonner par au plus O(n^2) échanges adjacents avec associativité/commutativité XOR, annuler les paires et conclure 0=1. Les noms d'extension rendent les sous-formules de parité partagées. Cette description donne une construction polynomiale, pas un décompte linéaire de preuves EF ni une simulation générale IPS -> EF. Aucune réfutation EF n'a été exécutée.

## 3. Corollaire quantitatif, conditionnel à la validation de la source Claude

Source primaire : https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits . Le théorème 1.3, défini par SolvingIsHard dans lean/Superlinear/Statements.lean, affirme une famille A_n uniformément calculable et Sparse, pour laquelle FirstCoordinate exige plus de n(log_2 n)^c portes pour tout n assez grand. Sparse signifie <=3 uns par ligne et colonne. FirstCoordinate est explicitement une tâche à promesse d'inversibilité, et le théorème checking_is_easy donne un vérificateur de 7n portes. Nous ne transformons pas une promesse en un langage sans la preuve de totalisation du §1.

En supposant ce théorème correct, les CNF scindées ci-dessus ont des réfutations IPS de O(n) portes, MAIS tout interpolant booléen fan-in deux, non uniforme, exige > n(log_2 n)^c portes : sur les entrées à promesse il serait un solveur de FirstCoordinate, sans aucun changement de codage des 2n bits communs. Même argument pour un interpolant quantique borné en erreur avec arité fixée. Sur F2, un circuit arithmétique qui calcule exactement f_A sur le cube correspond à un circuit booléen en remplaçant + par XOR et * par AND, donc la borne s'y applique aussi.

Corollaire de simulation : un fragment de preuve possédant une extraction d'interpolants de taille O(t+n) à partir de réfutations de taille t (en portes/inférences, variables communes conservées) ne peut pas recevoir une transformation linéaire en taille de ces certificats IPS, même non uniformément. Si t=o(n(log n)^c), contradiction. Plus généralement, pour un extracteur de coût O(t (log t)^a+n), a<c, la conversion à t=O(n) est impossible. Cela teste une condition quantitative précise sur une méthode d'interpolation ; ce n'est pas une borne de preuve générale. En mesure binaire de longueur du certificat, une borne n(log n)^c avec c<1 peut être inférieure à O(n log n), donc ne pas annoncer un échec d'extraction linéaire en longueur binaire. L'interpolation polynomiale n'est pas réfutée : le langage total est dans P.

La conjecture d'extraction linéaire universelle pour ces certificats scindés est donc incompatible avec le théorème 1.3. Ce verrou est distinct des rangs, moments, degrés, projections ou troncatures du journal. Pour dépasser les bornes quasi linéaires, il faudrait une famille de relations à vérificateurs de taille O(n) avec interpolants de complexité n^{1+epsilon}, ou un nouveau transport qui crée de la difficulté plutôt que d'hériter exactement de celle du solveur. Aucune telle famille n'a été établie. L'exemple montre en particulier que même une identité formelle très courte, robuste aux extensions, ne suffit pas à extraire un interpolant de taille comparable. Il n'y a pas de preuve de P != NP ni de borne inférieure IPS/EF.

## 4. Tests effectivement exécutés

Python standard, aucune arithmétique flottante. Matrices A exhaustives pour n=1,2,3 (530 matrices), tous u,v (33032 cas), 10852 cas inversibles, 10278 singuliers compatibles et 11902 singuliers incompatibles. Toutes les alternatives exclusives et la restriction à la première coordonnée inversible vérifiées. 530 identités CNF symboliques et 530 substitutions polynomiales aléatoires (graine 20261224) vérifiées, 15154 relations locales et 49586 clauses traitées. Les monômes sont des tuples triés conservant les répétitions (pas de réduction z^2=z), coefficients F2 par différence symétrique. Tous les contrôles réussis, deux contre-exemples minimaux également vérifiés. Script exécuté localement : SHA256 eda0f2a128a7296aaa5fa9a62b4b55a9a3224596a098c6617dd778bf31126eab. Aucune compilation Lean (lean, lake, elan absents). Le script est joint au rapport sous le nom claude_primal_dual_test.py ; le test minimal de totalité ci-dessous reproduit les 33032 cas sans dépendance.

```python
from itertools import product
from collections import Counter
def mv(rows, x):
    return sum(((r & x).bit_count() & 1) << i for i,r in enumerate(rows))
def tr(rows):
    return tuple(sum(((r >> j)&1)<<i for i,r in enumerate(rows)) for j in range(len(rows)))
c=Counter()
for n in range(1,4):
    for A in product(range(1<<n),repeat=n):
        for u in range(1<<n):
            M=tuple(r^(((u>>i)&1)<<i) for i,r in enumerate(A))
            T=tr(M)
            im={mv(M,x) for x in range(1<<n)}
            L={mv(M,x) for x in range(0,1<<n,2)}
            Y=[y for y in range(1<<n) if mv(T,y) in (0,1)]
            for v in range(1<<n):
                a=v in L
                b=any((y&v).bit_count()&1 for y in Y)
                assert a != b
                c['totality']+=1
                if len(im)==1<<n:
                    assert b==bool(next(x for x in range(1<<n) if mv(M,x)==v)&1)
                    c['invertible']+=1
                elif v in im: c['singular_consistent']+=1
                else: c['singular_inconsistent']+=1
print(c)
```

## 5. Audit externe et antériorités (portée limitée)

Claude version a9d52cd52f439085d5bcb306a8c318cd258878e9, double licence MIT ou CC0-1.0 selon README racine. Sept TeX demandés et quatre modules Lean prioritaires récupérés, lecture ciblée de diagonal, crossing, saving, halving, conversion, invariant et de la chaîne Main -> DataMovement -> Predictors -> Language ; context, Statements, Definitions et LinearSystems examinés pour le présent transfert. Le PDF n'a pas pu être ouvert par web (deux URL essayées). README Lean indique Lean 4.34.1 et propext, Classical.choice, Quot.sound ; ce n'est pas un audit transitif ni une recompilation. Main.solving_is_hard appelle solvingIsHard_of_quantumPredictorBound ; LinearSystems.lean précise que sa matrice n'est pas exactement celle de la preuve TeX, et que la première coordonnée suffit. La borne de P est pour les circuits binaires B2 non uniformes, toutes longueurs assez grandes ; la version quantique compte des portes d'arité fixée, avec conseil. Dans context.tex, la source donne une borne supérieure O(n log n) pour lookupParity ; son exposant inférieur n'est pas numériquement identifié. Il serait impossible d'obtenir n^{1+epsilon} pour ce même langage. Le théorème de solveur est distinct et son plafond n'est pas établi ici. Aucun code ni preuve externe recopié comme résultat du dépôt.

Gajesh : nouvel essai du SHA 6cec711c03c2c0ed2acd857c193e5049b9487b74 dans Gajesh2007/superlinear-circuit-bounds ET Gajesh2007/math : 422 dans les deux. Recherche UUID 71949bec-ddc8-4933-96ca-42263a7ed15f et expressions zero remainder/lane projection sans source exacte. Le site https://www.yukon.org/circuitbreaker demande une famille explicite de NP ; classement https://www.yukon.org/leaderboard provisoire, pas de preuve. Le manuscrit distinct https://github.com/Gajesh2007/superlinear-circuit-bounds/tree/3380d1789ba4c56e32ae504e7971a57f5ae09e7e du 15 décembre est MIT, contient deux TeX et des scripts Python mais aucun Lean dans l'arbre. Paper 1 revendique SPACE/ATIME avec des pertes log log n, ces classes ne sont pas incluses automatiquement dans P ou NP ; Paper 2 revendique un langage P et un zero subtractive remainder pour une borne en puissances de log log n, autorise des facteurs variables selon les lanes. La borne exacte n sqrt(log2 n)/5 de la soumission n'est pas vérifiée. Le nouvel arbre Gajesh2007/math recense de nombreuses notes distinctes ; le SHA recherché n'y est pas disponible. La publication sociale reliant le manuscrit à CircuitBreaker ne valide pas ses preuves.

Antériorités : Krajicek, Interpolation theorems, lower bounds for proof systems, and independence results for bounded arithmetic (JSL 1997), https://www.karlin.mff.cuni.cz/~krajicek/interpol.pdf ; Bonet–Pitassi–Raz, On Interpolation and Automatization for Frege Systems (SIAM J Comput 2000), https://doi.org/10.1137/S0097539798353230 ; Hakoniemi, Feasible Interpolation for Polynomial Calculus and Sums-Of-Squares (ICALP 2020), https://doi.org/10.4230/LIPIcs.ICALP.2020.63 ; Hakoniemi–Limaye–Tzameret, Hard CNF Instances for Ideal Proof Systems (ECCC TR26-070, 10 mai 2026, https://eccc.weizmann.ac.il/report/2026/070/, https://arxiv.org/abs/2605.04544), interpolation dans des fragments roABP, pas IPS général ; Santhanam–Tzameret ECCC TR21-138, https://eccc.weizmann.ac.il/report/2021/138/ ; Grochow–Pitassi FOCS 2014, https://arxiv.org/abs/1404.3820 ; Oliveira–Pudlak CCC 2017, https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2017.3 . Les alternatives de l'algèbre linéaire et le cadre d'interpolation sont classiques ; l'application quantitative à la tâche creuse de Claude n'a pas de priorité établie. ECCC TR26-313 https://eccc.weizmann.ac.il/report/2026/313/ propose un autre win-win de bornes de circuits/PIT, sans résoudre P/NP ; Ryan Williams https://people.csail.mit.edu/rrw/ai-findings.html distingue son langage SPACE/ATIME de la borne Element Distinctness en P. Recherche ciblée ECCC, arXiv, FOCS, STOC (via les antériorités IPS et le journal), CCC ; pas de recherche bibliographique exhaustive.

Barrières : Baker–Gill–Solovay, Razborov–Rudich, Aaronson–Wigderson ECCC TR08-005 https://eccc.weizmann.ac.il/report/2008/005/ ; le pont primal-dual est une implication structurelle et ne prétend franchir aucune barrière. L'inclusion P dans P/poly est compatible avec toutes les bornes citées de forme n(log n)^c. Pas de séparation NP/coNP, ni P/NP ; pas d'email.
