# 24 décembre 2026 — Obstruction de précision par un défaut unique de transposition

Statut : résultat négatif, démonstration mathématique écrite ci-dessous, tests entiers/rationnels exécutés, originalité non établie, aucune compilation Lean. Pas d'amélioration de borne de circuits. Cette note du journal ne constitue pas un théorème formalisé.

## Mission et vérifications cumulatives

Consigne de recherche relue. Tête initiale de la branche research/p-vs-np : da4edb2e412cd8051029e5d9f00ecc3700d2438e. Arborescence du journal recensée, note intégrale de restauration du degré relue : son additif polynomial en D ne change pas l'exposant puisque D est fixé dans le manuscrit de Gajesh. README, catalogue docs/complexity et quatre fichiers Lean de la branche relus : DirectionObstruction cd142f560d90b36500a2729513aeccdc863dcef1 (témoin cubique), AdaptiveBranchCounterexample 581edc2793977fddac45297f441c8e1f24930e99 (transcript effectif), TransferEncodingObstructions 187268314042a664080c447f4dc2a140f13afde6 (annulations F3), SparseZeroCutoff c5e8b46b2417942218a5327c97db716f0b132544 (sketch de rang un). Commit cee50932184204f31f5347b1e4234f3611c56a98 et son diff rank-branching accessibles et consultés. Aucun de ces résultats ne contrôle les erreurs d'une restauration approximative.

## Problème unique : peut-on remplacer la précision globale par une contractivité locale ?

Source Claude : anthropics/crypto-notes, version a9d52cd52f439085d5bcb306a8c318cd258878e9, note 000139-p-needs-superlinear-circuits. README du dépôt : double licence MIT/CC0, exceptions de tiers. Sources tex/{diagonal,crossing,saving,invariant,halving,conversion,context,degree,networks,statements,price,intro} consultées de manière ciblée ; degree.tex et halving.tex relues intégralement. PDF présent dans l'arbre mais URL raw inaccessible au visualiseur web. En particulier, degree.tex décompose la transposition en tests Shift sur ses diagonales, emploie le polynôme robuste de Sherstov, puis la compaction afin d'obtenir une erreur de produit de l'ordre de 2^(-Gamma1) avant contraction. La définition de normalisation dans networks.tex impose des tenseurs entiers dans {-1,0,1} et un exposant positif, mais ne normalise pas le nombre de configurations.

Motivation supplémentaire : Ding, Dong, Liu, Wu, Yang, Zhandry, Fast Quantum Algorithms for Collision Finding Require Exponential Memory, arXiv:2612.37740v2, 23 décembre 2026, PDF transmis par l'utilisateur (https://arxiv.org/abs/2612.37740). Dans la preuve, les opérations par blocs sont des isométries/contractions sur les états, avec mémoire limitée entre blocs. Le résultat T^(5/2) S = Omega(N) concerne les requêtes à une fonction aléatoire et non les circuits booléens généraux. Pas de reproduction de code ou de texte de cet article ; licence de réutilisation non vérifiée.

Conjecture testée (fausse) : dans la restauration de degré de sommes répétitives, une approximation uniforme de chaque translation par une contraction, même bistochastique, conservant la trace exacte de chaque transposition, permet de borner l'erreur modulo 1 après contraction par poly(charge totale) fois l'erreur locale. Cette conjecture précise serait une voie pour importer le potentiel dynamique de l'article quantique et réduire le coût de la précision. On teste la promesse forte de conservation de trace en plus de la norme, non seulement la stabilité d'un produit de matrices ouvert.

## Proposition négative (preuve écrite)

Soit m=2^p>=4, S>=1 le nombre de matrices regroupées, l>=1 la largeur de chaque entrée en bits, r=2^k le nombre de sites. Poser W=S l m² et C=2^[S l(m²+m)/2]. Il existe un réseau invariant exact à r sites, de deux nœuds de degré 2 par site, deux fils de largeur W par site, une variable auxiliaire binaire par site et un nombre constant de contraintes affines, dont la valeur est 0, et une substitution approximative des tests Shift dans sa transposition telle que :

* chaque test Shift modifié a erreur uniforme <= eps = 2/(r C^r) (dyadique) ; tous les autres sont exacts ;
* la transposition approchée A et l'exacte P sont symétriques et bistochastiques, contractions en norme euclidienne, et Tr(A)=Tr(P)=C ; ||A-P||op <= 2 l eps ;
* la valeur après substitution est exactement (1/2)(1-eps/2)^(r-1), donc sa distance à 0 modulo 1 est au moins 15/32 et au plus 1/2.

En particulier, à S,l,m fixés, la charge des fils du réseau exact est 2rW et eps décroît exponentiellement en r. Aucun polynôme de la charge totale multiplié par l'erreur locale ne borne uniformément l'erreur modulo 1 dans cette classe. Cette proposition est un résultat de stabilité négatif, pas une borne du nombre de portes.

### 1. Deux translations authentiques, une seule diagonale altérée

Indexer lignes/colonnes par F2^p, les plans binaires par i et les matrices par iota. La transposition P agit, sur la diagonale f+j=d, par f -> f+d. Choisir deux déplacements distincts non nuls t,u. Sur d=t uniquement, remplacer le test exact Shift(t,x,y) par le mélange (1-eps)Shift(t,x,y)+eps Shift(u,x,y). Pour d différent de t, laisser Shift(d,x,y) exact. C'est UNE même fonction approchée de (d,x,y), réutilisée sur tous les plans i et sites ; pas un choix adversarial différent d'un appel à l'autre. Elle respecte la définition pointwise de statements.tex. Pour tout plan i, le noyau sur la diagonale t est le mélange de deux permutations involutives. Tous les autres noyaux sont exacts ; les diagonales et plans forment des coordonnées disjointes.

A est donc un produit tensoriel de matrices de permutation ou de leurs mélanges convexes. Chaque facteur est symétrique, bistochastique, de norme opérateur <=1 ; idem pour A. Le télescopage sur les l plans altérés donne ||A-P||op <=2l eps (la différence d'un couple de permutations a norme <=2). Le noyau modifié a une représentation par somme signée dyadique : L=log2(1/eps) bits de sélection, branche u uniquement si tous les bits sont 0, sinon branche t ; moyenne 2^(-L) des tests. Coût explicite O(L+S m p) pour un test par multiplexeurs, en incluant les bits de sélection. Ceci ne construit pas un test à overhead asymptotiquement meilleur ; le coût de la précision est précisément L.

### 2. La trace est conservée exactement, mais pas la masse d'une projection

Le déplacement nul a m orbites, et chaque déplacement non nul a m/2 orbites. Sur un plan et une matrice, le nombre de coordonnées libres d'une matrice fixée par la transposition est m+(m-1)m/2=(m²+m)/2. Le remplacement de t par u préserve le nombre d'orbites. Chaque permutation du mélange complet a donc exactement C points fixes ; par linéarité Tr(A)=C.

Considérer le bit défaut b(x)=x(0,t,1,1) XOR x(t,0,1,1) (un plan et une matrice choisis). Sur les points fixes du déplacement t, b=0. Sur les points fixes du déplacement u sur la diagonale t, 0 et t sont dans deux orbites différentes (u distinct de t et de 0), donc exactement la moitié des points fixes ont b=1. Les autres plans, y compris les autres plans approximés, ont la même masse de trace C après prise en compte du plan choisi.

Définir a=sum_{x:b(x)=0} A(x,x), b_mass=sum_{x:b(x)=1} A(x,x). Alors a=C(1-eps/2), b_mass=C eps/2. Pour P ces masses sont C et 0. La masse totale n'est pas modifiée : un test fondé sur la trace seule ne voit rien.

### 3. Contraction répétitive avec un défaut unique, modulo 1

À chaque site, un nœud porte le test exact de transposition P(x,y), et l'autre le test [x=y] [zeta=b(x)] avec zeta bit de données auxiliaire. Les deux fils portent x et y, chacun W bits ; leurs deux extrémités sont à ce site. Tous les nœuds sont identiques d'un site à l'autre. Deux contraintes affines imposent sum zeta=1 (sum zeta>0 et 2-sum zeta>0) ; prendre w=1, donc tau dans {0,1} ; la troisième contrainte tau>0 fixe tau=1 et respecte le coefficient de tau autorisé (0 ou 1) ; exposant constant 1. Ainsi le réseau initial est normalisé au sens de networks.tex (tenseurs 0/1, exposant strictement positif). Il est statique de degré 2, hauteur 0 ; données indépendantes de l'entrée. Le paramètre de tameness peut être constant (p.ex. g=3, lambda=1, l0=W, n0=2r, rho0=0). Chaque nœud ne lit au plus qu'un bit auxiliaire. Le test de fermeture n'est pas une nouvelle approximation. Le graphe peut être vu aussi comme une fermeture par égalités du tenseur groupé de transposition de degree.tex ; on ne revendique pas satisfaire toutes les hypothèses du lemme route, notamment son régime des nombres de nœuds et de sa propre approximation.

Pour P, chaque zeta vaut forcément 0, donc la contrainte impose une somme vide, valeur 0. Pour A, la somme sur les r positions du défaut donne exactement

    V_A = (1/2) r b_mass a^(r-1)
        = (r C^r eps/4) (1-eps/2)^(r-1).

Choisir eps=2/(r C^r), dont l'exposant dyadique est entier puisque r,C sont des puissances de deux. On obtient

    V_A = (1/2)(1-1/(r C^r))^(r-1).

Bernoulli donne 1/2 >= V_A >= (1/2)(1-(r-1)/(r C^r)) >= (1/2)(1-1/C^r) >= 15/32, puisque C>=16. La distance modulo 1 est V_A. Toutes les valeurs locales approchées sont positives ou nulles. Pour représenter la substitution dans un réseau à tenseurs entiers, introduire les L bits de sélection par appel modifié, les tester et ajouter r l L à l'exposant. Le réseau augmenté n'est plus celui de charge 2rW ; la charge annoncée est celle du réseau exact auquel on souhaite transférer une estimation d'erreur, et le coût de la représentation des erreurs n'est pas occulté.

## Deux tentatives non équivalentes et ce qui reste

1. Télescopage contractif des opérateurs, dans un circuit ouvert : les normes locales sont bonnes et le télescopage donne effectivement O(l eps), mais fermer les fils est une trace non normalisée. Elle somme C configurations valides par site. La tentative de remplacer le contrôle de cette masse par la norme de l'opérateur échoue même dans cette famille positive.
2. Corriger la trace/masse totale avant de fermer les fils : elle est déjà correcte pour chaque site, mais une contrainte affine sur un bit par site isole une portion de la masse où se trouve l'erreur. Le défaut unique est multiplié par C^(r-1), même sans amplification des normes des matrices. Diviser la trace par C^r rendrait l'erreur petite, mais changerait la valeur modulo 1 : il faudrait remultiplier, ce qui rétablit la précision requise.

Ce n'est pas un contre-exemple à Claude : son polynôme robuste et sa compaction sont justement conçus pour payer la précision globale, et ce réseau particulier est facile à évaluer exactement par une méthode tenant compte de la topologie. La proposition exclut seulement un lemme uniforme ne tenant compte que des erreurs locales, de la contractivité et de la trace globale de chaque transposition. Elle ne réfute ni un potentiel contextuel, ni une correction structurelle des défauts, ni une méthode de compression utilisant des annulations signées. Elle ne justifie pas une impossibilité de transfert vers IPS/EF. Une nouvelle conjecture, non démontrée : construire un mécanisme de correction qui contrôle le poids des configurations compatibles avec des défauts conditionnellement au contexte, sans traiter chaque configuration et sans réintroduire le coût intégral des translations exactes. La projection sur les configurations invalides doit être prise en compte ; une correction de norme ne suffit pas. Ne pas répéter des optimisations de constantes.

## Tests exacts réellement exécutés

Python 3.13.5, fractions.Fraction, sans hasard ni virgule flottante. 48 paires de translations non nulles distinctes pour m=4 et m=8 : énumération de toutes les 2^m chaînes, vérification des points fixes et de la répartition des défauts. 6 paires pour m=4 : énumération indépendante de toutes les 2^16 matrices binaires et calcul des points fixes des permutations complètes (vérification de la bijectivité et de l'involution). 45 configurations rationnelles m=4,8,16 ; l=1,2,3 ; r=1,2,4,8,16 ; S=1 : somme exacte des 2^l choix de plans modifiés, puis somme sur les affectations admissibles des drapeaux et vérification de la formule et du seuil 15/32. 351 assertions au total, toutes réussies. Les cas m=8,16 n'énumèrent pas les matrices complètes. Aucune exécution Lean (lean et lake absents). Le script est reproduit ci-dessous dans une version condensée ; les assertions sont les mêmes que dans le script exécuté.

~~~python
from fractions import Fraction as F
from itertools import product
checks=0
def check(a):
    global checks
    assert a
    checks+=1
def shifted(x,m,t):
    return sum(((x>>f)&1)<<(f^t) for f in range(m))
for m in (4,8):
    for t,u in product(range(1,m),repeat=2):
        if t==u: continue
        c=1<<(m//2); counts=[]
        for s in (t,u):
            n=[0,0]
            for x in range(1<<m):
                if shifted(x,m,s)==x:
                    n[(x^(x>>t))&1]+=1
            counts.append(n)
        check(counts[0]==[c,0]); check(counts[1]==[c//2,c//2])
m=4
for t,u in product(range(1,m),repeat=2):
    if t==u: continue
    counts=[]
    for altered in (False,True):
        perm=[(f^u)*m+(j^u) if altered and (f^j)==t else j*m+f
              for f,j in product(range(m),repeat=2)]
        check(sorted(perm)==list(range(m*m)))
        check(all(perm[perm[i]]==i for i in range(m*m)))
        n=[0,0]
        for x in range(1<<(m*m)):
            if all(((x>>i)^(x>>p))&1==0 for i,p in enumerate(perm)):
                n[((x>>t)^(x>>(t*m)))&1]+=1
        counts.append(n)
    c=1<<((m*m+m)//2)
    check(counts==[[c,0],[c//2,c//2]])
for m,l,r in product((4,8,16),(1,2,3),(1,2,4,8,16)):
    C=1<<(l*(m*m+m)//2)
    E=l*(m*m+m)//2*r+r.bit_length()-2
    eps=F(1,1<<E); check(eps==F(2,r*C**r))
    c=1<<(m//2); rest=C//c**l; a=b=F(0)
    for modes in product((0,1),repeat=l):
        weight=eps**sum(modes)*(1-eps)**(l-sum(modes))
        fc=[c,0] if modes[0]==0 else [c//2,c//2]
        a+=weight*fc[0]*c**(l-1)*rest
        b+=weight*fc[1]*c**(l-1)*rest
    check(a+b==C); check(b==eps*C/2)
    flags=(f for f in product((0,1),repeat=r) if sum(f)==1) if r<=8 else (tuple(int(i==j) for i in range(r)) for j in range(r))
    V=sum((a**(r-sum(f))*b**sum(f) for f in flags),F(0))/2
    check(V==F(1,2)*(1-eps/2)**(r-1))
    check(F(15,32)<=V<=F(1,2))
print(checks)
~~~

## Sources, audit et limites

Lean de Claude : lean/Superlinear/Main.lean (blob 27beba2cb492c7ade3aecbf3b598063ac65009b5), DataMovement (77648d81edb1bdabe6f4c1bf9123960d0dddffc2), Predictors (b3baa77183f7866417de4e35420002ae51f16b71), Language (d11ad80cc80abcf0b684f9e1ded4d5f83c77082b) consultés par déclarations. Main enchaîne no_cheap_data_movement, signed_predictor_bound, quantum_predictor_bound, guessing_is_hard, lookupParity_is_hard, superlinear_bound. README Lean indique Lean 4.34.1, axiomes propext, Classical.choice, Quot.sound, et avertit que le formalisme ne reproduit pas chaque lemme du papier ni ses constantes ; non recompilé, dépendances transitives non auditées. Le théorème de façade concerne un langage P et les circuits B2 arbitraires ; le modèle quantique est à portes locales avec advice indépendante de l'entrée. Le modèle de Ding et al. compte les requêtes et la mémoire accessible, avec oracle aléatoire et opérations arbitraires entre requêtes : non comparable directement. Le langage précis de Claude admet O(n log n) portes selon context.tex ; il ne peut servir à démontrer une borne n^(1+delta) pour delta>0. Il faudra un autre langage, pas simplement améliorer les constantes.

Gajesh : arbre revérifié à 3380d1789ba4c56e32ae504e7971a57f5ae09e7e, https://github.com/Gajesh2007/superlinear-circuit-bounds (MIT selon audit précédent) : deux manuscrits TeX/PDF et scripts, aucun Lean dans cet arbre. Paper2 revendique un langage dans P sur circuits booléens généraux avec réseaux exacts F2, et paper1 une borne pour SPACE[O(n)]/ATIME[O(n)] ; la restauration précédente ne valide pas les théorèmes globaux. Le SHA 6cec711c03c2c0ed2acd857c193e5049b9487b74 donne HTTP 422 dans ce dépôt. Recherche web par SHA, UUID 71949bec-ddc8-4933-96ca-42263a7ed15f, zero remainder, lane projection, Gajesh et CircuitBreaker ; page https://www.yukon.org/circuitbreaker et discussion publique consultées, mais soumission exacte et preuve de n sqrt(log2 n)/5 non récupérées. Aucun statut Valid n'est utilisé comme preuve.

Antériorités : Arad–Landau, Quantum computation and the evaluation of tensor networks, arXiv:0805.0040 (2008), https://arxiv.org/abs/0805.0040 : erreur additive à une échelle dépendant du réseau ; Sherstov, Making polynomials robust to noise, STOC 2012 / Theory Comput. 2013, https://eccc.weizmann.ac.il/report/2012/037/ ; Jiang et al., Positive bias makes tensor-network contraction tractable, arXiv:2410.05414 : erreur additive vs multiplicative, pas ce contre-exemple précis. ECCC TR21-138 Santhanam–Tzameret https://eccc.weizmann.ac.il/report/2021/138/ (diagonalisation IPS), TR25-134 Lu–Santhanam–Tzameret (Frege de profondeur constante, pas EF général), TR26-277 Garlik et al. https://eccc.weizmann.ac.il/report/2026/277/ (métamathématique des bornes algébriques). Recherches arXiv/ECCC/STOC, FOCS (accès IEEE bloqué), programme CCC 2026 consulté ; aucune antériorité exacte identifiée, recherche non exhaustive. L'amplification par fermeture non normalisée est classique ; adaptation explicite aux diagonales de transposition, au défaut unique et au modulo 1 seulement. Aucun franchissement des barrières de relativisation, preuves naturelles ou algébrisation (cf. Aaronson–Wigderson 2009, https://www.scottaaronson.com/papers/alg.pdf et context.tex). Le lemme n'est pas une propriété naturelle de fonctions booléennes ni un argument de séparation ; pas d'extension aux oracles de grande arité démontrée. Transfert IPS et EF avec extensions arbitraires non établi ; une fermeture réelle positive n'est pas une identité IPS sur un corps, et la normalisation dyadique est notamment problématique en caractéristique deux. Ne pas tirer une séparation P/NP de ce résultat.
