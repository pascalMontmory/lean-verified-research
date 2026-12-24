# 24 décembre 2026 — Obstruction diagonale par quotient dynamique de la période inconnue

Statut : preuve écrite (non Lean), tests exacts exécutés, nouveauté bibliographique non établie. Prose originale CC BY 4.0, code original Apache-2.0 selon LICENSING.md. Ni nouvelle borne de circuits, ni transfert IPS/EF.

## Difficulté unique et énoncé

Peut-on modifier le codage universel de Claude pour que les entrées diagonales aient un grand stabilisateur, choisi librement en fonction de la liste à simuler ? La note fast-stabilizer-quotient (b97c74e8ed254c30361aaefda2c55e3af07d9927) exigeait un sous-groupe de périodes connu à la compilation. Ici nous enlevons cette hypothèse, à la précision PARITAIRE de cnt(x,1), puis retournons la compression contre l'universalité elle-même. La preuve ne demande aucune périodicité des témoins non nuls.

Notation : k=7n, K=k+r, 0<=r<=n, d=2^(28n), w=64n, G=F2^K. V est une somme invariante sur G au sens de invariant.tex, beta identité (ou bijection, absorbée dans les offsets), taille (s,rho) avec s<=n^c 2^(32n), rho<=d, c>=0 fixé. S(x)={h dans G : x(t,a+h)=x(t,a) pour tous t,a}. Poser q<=r. Pour tout n suffisamment grand, si
    r >= q+(c+5)log2(n+1)+C
pour une constante absolue C assez grande, il existe au plus q+1 sommes L_j sur F2^k de taille (2^r 2^(32n),2^(32n)) telles que pour T(x)=sum_j cnt_Lj(x,1),
    T(x) = cnt_V(x,1) modulo 2 si codim S(x)<=q,
    T(x) = 0 sinon.
En particulier aucune entrée x de codimension <=q ne satisfait
    cnt_V(x,1)=1+sum_j cnt_Lj(x,1).
Cette liste est autorisée par la proposition universelle de Claude (q+1<=2^n). Donc tout V réalisant CETTE propriété universelle coefficient par coefficient doit, pour cette liste, utiliser une entrée de codimension >q. Le résultat couvre un stabilisateur inconnu, choisi après la liste, et même toutes les orientations possibles. Il n'interdit pas la propriété universelle uniquement modulo 1 après combinaison des échelles, ni un autre codage diagonal. La borne n^c de V est celle de la proposition, pas une hypothèse sur le temps d'évaluation de cnt.

## Preuve écrite

1. Posons B=F2^k dans les k premières coordonnées de G et U son complément fixe de dimension r. La beta de toutes les pièces est l'inclusion B->G, indépendante de la période réelle. Pour chaque 0<=j<=q, une pièce somme sur les champs P_a (j par K bits), X_a (d tables de 2^j bits), Y_a (nu tables de 2^j bits), à chaque site a dans B. Le circuit local, commun à tous les sites, teste P_a en forme échelonnée réduite de rang j, et P_(a+e_i)=P_a pour chaque générateur de B. Ainsi les configurations qui passent ont un P commun, surjectif, de noyau H. Chaque noyau de codimension j a exactement un tel P (la base échelonnée réduite de son annihilateur). Aucun choix d'origine ni facteur |GL(j,2)|.

2. Cohérence dynamique des tables d'entrée. Pour tout i,t,v, imposer
    X_(a+e_i)(t,v)=X_a(t,v+P e_i).
Pour tout u dans U et toute ligne t, imposer
    x(t,a+u)=X_a(t,P u).
Ces tests utilisent uniquement des décalages FIXES e_i pour les champs et u pour les entrées. Le routage variable est effectué DANS le circuit local. Par propagation sur les générateurs, X_(a+b)(t,v)=X_a(t,v+P b). Puis tout g dans G s'écrit b+u, donc x(t,a+g)=X_a(t,P g). La surjectivité rend X_a unique pour chaque P compatible ; réciproquement cette définition de X_a satisfait tous les tests exactement si H est inclus dans S(x). Cela reste vrai si P(B) est non nul : la table relative au site est translatée, et non une table absolue exigeant de deviner une origine.

3. Imposer en plus que la famille X_a ait stabilisateur trivial sur F2^j : pour tout v non nul, il existe t,z tels que X_a(t,z)!=X_a(t,z+v). Ce test est déterministe, par comparaison exhaustive (pas de témoin additionnel pour l'inégalité). En vertu de l'étape 2, cela équivaut à H=S(x). Il y a donc exactement un couple global (P,(X_a)_a) si j=codim S(x), et aucun sinon. Le cas j=0 est autorisé et le test de stabilisateur est vide. En particulier, pas de multiplicité variable due à une sous-période devinée.

4. Le facteur local vaut 1 si tous les tests précédents passent et si, pour chaque z dans F2^j, le facteur original sigma évalué sur Y_a(t,z+P g) et X_a(t,z+P g') à l'échelle 1 est NON NUL ; vaut 0 sinon. On peut fixer tau=1 dans le circuit ou rejeter les autres échelles. Les Y_a ne sont pas reliés aux autres sites. Sur le couple global unique, soit A le nombre de Y_0 qui passent. Toutes les tables X_a sont des translations de X_0, donc le changement de variable Y_a(t,z)=Y_0(t,z+P a) donne le même nombre A de choix à chaque site. Exactement cnt_Lj(x,1)=A^(2^k) si j=codim S(x), zéro sinon.

5. Parité de V. S(x) agit par translations sur ses témoins Y originaux ; le poids signe/zero est constant sur les orbites. Toutes les orbites non singleton ont cardinal pair. Les singleton sont exactement les témoins constants modulo H=S(x), en bijection avec les tables sur F2^j. Sur chacun, le produit des facteurs modulo 2 est 1 si et seulement si chaque facteur quotient est non nul. Donc cnt_V(x,1)=A modulo 2. Comme A^(2^k)=A modulo 2 pour tout entier A, on obtient l'énoncé. Il s'agit d'une congruence de comptes, pas d'un calcul efficace de A.

6. Coûts (fan-in deux, lectures explicites). Variables par site et arguments de variables O((K+1)(jK+(d+nu)2^j)); les entrées ont exactement d2^r arguments (u,t). Le test RREF et égalité P coûte O((K+1)^3). Les tests X_a contre X_(a+e_i) utilisent un décalage XOR contrôlé de toute table, j couches de multiplexeurs par table (O((j+1)2^j) portes). Pour chaque u, calculer P u en O(Kj) XOR, puis d multiplexeurs de taille O(2^j) pour lire X_a(t,P u). Les tests de stabilisateur coûtent O(d4^j+2^j). Pour les arguments de sigma, calculer les offsets P g et P g' puis translater toute la tranche par réseau XOR contrôlé ; O((K+1)^2 2^j) portes par argument, y compris les XOR de projection. Les 2^j copies de sigma et le test de non-nullité des deux sorties coûtent O((s+1)2^j). On peut donc majorer simultanément portes, variables et arguments de variables par
    C0 [(s+rho+1)(K+1)^2 2^j + d(K+1)^2(2^(r+j)+4^j) + (K+1)^3+w].
Aucune porte de lookup ou opération sur mots arbitrairement longs n'est supposée gratuite. C0 absolue. Pour K<=8n, j<=q<=r<=n, le deuxième terme est au plus O(n² 2^(30n)), et les lectures d2^r<=2^(29n). Le premier est au plus O(n^(c+2)2^(32n+q)). L'écart annoncé sur r laisse une marge polynomiale et absorbe les constantes. Les deux tailles autorisées sont donc respectées pour n grand. La liste L_0,...,L_q est indépendante de x. La contradiction avec la propriété universelle se fait modulo 2 au seul coefficient tau=1 : A=1+A. QED écrit.

## Tentatives distinctes, contre-exemples, portée

- Sous-groupe fixé : compiler sur son quotient, choisir beta dans ce sous-groupe. Pour une famille de sous-groupes prédéfinie, des gardes de périodicité et de priorité permettent de sélectionner le premier applicable (tests exacts exécutés : 1607 instances, 9594 assertions). Mais cette solution ne couvre pas toutes les orientations au même coût. Les étapes 1–3 remplacent les gardes par une période dynamique canonique et des tables relatives.
- Deviner une table commune ABSOLUE en chaque site et un champ de coordonnées a->P a+c : c libre produit une multiplicité 2^j (paire si j>0). Réparer par la table RELATIVE unique, pas en choisissant une branche adaptative ni en ajoutant des étiquettes arbitraires. La preuve ne nécessite aucune entrée localisant l'origine.
- Accepter n'importe quel H inclus dans S(x) peut compter plusieurs noyaux et annuler une parité correcte. Ex : G=F2² et x constant, les trois hyperplans sont compatibles plus G lui-même, quatre choix si j<=1. Le test de stabilisateur trivial garde seulement G. Exemple V qui force tous les témoins à zéro : vrai compte=1.
- La congruence modulo 2 n'implique pas modulo 4 : un produit local sur un quotient à un point avec un bit de témoin libre a A=2, mais A^(2^k)=0 modulo 4 pour k>=1. Par ailleurs supprimer toutes les orbites non singleton peut perdre une orbite de taille 2 modulo 4. Aucun relèvement dyadique n'est revendiqué.
- Si r est trop petit par rapport au surcoût n^c de V ou si la codimension est grande, les pièces ne rentrent pas dans le budget. La proposition de Claude encode d'ailleurs explicitement la coordonnée intérieure a dans chaque colonne (invariant.tex étape 4) ; nos résultats ne contredisent PAS son énoncé. Ce théorème précise pourquoi simplement rendre ce codage équivariant par une période inconnue ne suffit pas à obtenir une diagonale coefficient par coefficient. Il ne concerne ni toutes les compressions géométriques, ni une diagonale utilisant seulement la valeur dyadique finale, ni le modèle de lanes d'un autre auteur sans traduction de ses hypothèses.
- Verrou suivant : conserver une période exploitable sur les champs AUXILIAIRES sans imposer cette période à l'entrée universelle, ou remplacer la diagonale coefficient par coefficient par un invariant qui résiste à cette compilation paritaire. Une division par la taille d'une orbite exige des bits de précision non contrôlés ici. Aucun gain net d'énergie de fils ni diminution de l'exposant de Halving démontré.

## Audit cumulatif et sources

Mission relue dans la conversation. Branche research/p-vs-np, tête b97c74e8ed254c30361aaefda2c55e3af07d9927 avant écriture. README.fr.md, README.md, docs/complexity.md, LICENSING.md récupérés ; quatre modules Lean lus (DirectionObstruction cd142f560d90b36500a2729513aeccdc863dcef1, AdaptiveBranchCounterexample 581edc2793977fddac45297f441c8e1f24930e99, TransferEncodingObstructions 187268314042a664080c447f4dc2a140f13afde6, SparseZeroCutoff c5e8b46b2417942218a5327c97db716f0b132544). Le commit historique cee50932184204f31f5347b1e4234f3611c56a98 et son patch sont accessibles, inspection ciblée (branche réelle, transfert exact, ne pas confondre les modèles). Journal = répertoire de notes datées listé ; dernières notes fast-stabilizer-quotient et periodic-orbit-quotient récupérées, inspection ciblée ; pas de relecture exhaustive du journal. Pas de modification du catalogue Lean.

Claude : https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits, double licence MIT ou CC0 1.0, tiers exclus (README racine). Invariant.tex 2cbc186cd6dad95a74692782b93436ea294cfcd1 : définition exacte et proposition universelle relues. Diagonal.tex fe58bacea7d610b36c2717eeeaedc864ff636745 ; crossing.tex c5ffc7df780c2f424207183c8bc5c569fd30a3c7 ; saving.tex bc297a6f7408439b61a6318b90ee5e6b71c3c149 ; halving.tex 41ea3683479d840f6d52de5ef8d165841d006a5b ; conversion.tex 89bd6ff5b882c7079ed35564f19dd0308d0e32d9 ; context.tex 72df9d0602eeb72371a07f65afc913d5e46955af : récupérés, audit ciblé des coûts. Crossing utilise un polynôme et terme de correction, Saving énergie quadratique, Halving restauration de degré et erreur, Conversion lookups groupés ; notre preuve ne modifie aucun de ces lemmes. Context confirme O(n log n) pour le langage : pour n^1.01, changer de problème. Lean Main 27beba2cb492c7ade3aecbf3b598063ac65009b5, DataMovement 77648d81edb1bdabe6f4c1bf9123960d0dddffc2 lus, Predictors b3baa77183f7866417de4e35420002ae51f16b71 et Language d11ad80cc80abcf0b684f9e1ded4d5f83c77082b récupérés/inspection ciblée des théorèmes. DataMovement choisit le cas Stage/existence, exposant non déterminé ; Predictors convertit la donnée bon marché, Language passe à toutes grandes longueurs avec perte d'exposant. README Lean annonce propext, Classical.choice, Quot.sound, version 4.34.1. Pas d'audit transitif indépendant ; lean/lake/elan absents (command -v), aucune compilation. PDF tenté via GitHub blob et raw : les deux inaccessibles au visualiseur, pas de capture de page disponible. Ne pas traiter les affirmations de README comme une compilation personnelle.

Gajesh : recherche web sur ID 71949bec-ddc8-4933-96ca-42263a7ed15f, zero remainder, lane projection, date ; pas de source primaire de CETTE soumission trouvée. API commit 6cec711c03c2c0ed2acd857c193e5049b9487b74 retourne 422 No commit found. Source distincte https://github.com/Gajesh2007/superlinear-circuit-bounds/tree/3380d1789ba4c56e32ae504e7971a57f5ae09e7e, README daté 15 décembre 2026, MIT copyright Gajesh Naik ; paper2 tex blob 8cd70856eaa3c862761f09e7e311d5947043501d, revendique C n (log log n)^R et une diagonale F2, restauration et lanes, facteurs variables suivant lanes. Arbre de cette version : deux PDF/TeX, vérifications Python, aucun Lean. Ce n'est pas la soumission demandée. Borne n sqrt(log2 n)/5 non validée. Notre congruence sur cnt(x,1) est pertinente pour un modèle exact F2 invariant mais ne traite pas la variation par lane sans hypothèse d'invariance. Claude vise P et aussi des modèles probabilistes/quantiques ; le premier manuscrit Gajesh vise SPACE[O(n)]/ATIME[O(n)], le second annonce P. Même une borne quasi linéaire pour P, si vraie, est compatible avec P=NP et P inclus dans P/poly. Pas d'implication de séparation NP/non-P/poly.

## Antériorités et barrières

Faben & Jerrum, The Complexity of Parity Graph Homomorphism (2015), DOI 10.4086/toc.2015.v011a002, https://zesty.cs.uchicago.edu/articles/v011a002/ ; annulation par action de groupe classique. Bulatov & Kazeminia (STOC 2022), https://arxiv.org/abs/2106.04086 ; Kazeminia & Bulatov (2025), https://arxiv.org/abs/2501.04224 : comptage modulaire et automorphismes, proches mais pas une vérification d'antériorité exhaustive de la compilation diagonale à période inconnue. Chen/Hu/Ren ECCC TR25-184 https://eccc.weizmann.ac.il/report/2025/184/ (18 novembre 2025) : nouvelles barrières d'algébrisation. Razborov/Rudich ECCC TR94-010 https://eccc.weizmann.ac.il/report/1994/010/ et STOC 1994 : preuves naturelles sous hypothèses cryptographiques. La preuve ici est structurelle (réseau répétitif explicite), pas une propriété de table de vérité, ne couvre pas oracle arbitraire ; aucune démonstration de non-relativisation/non-algébrisation d'une future borne. IPS Grochow/Pitassi FOCS 2014 https://www.boazbarak.org/focs14/accepted.html ; Elbaz et al. STOC 2026 https://arxiv.org/abs/2506.17210 (fragments, y compris référence Forbes CCC 2024). Les identités IPS doivent tenir dans l'anneau formel après substitution et avec extensions arbitraires ; ici on conserve seulement une parité sur entrées périodiques, insuffisante. Aucun transfert EF. La priorité scientifique de l'application diagonale reste non établie.

## Tests exacts réellement exécutés

Python 3, seed 24122026 : 587 cas, 10658 assertions réussies, dont 376 comparaisons par énumération indépendante de toutes les familles de tables relatives (petits cas). Les cas k+r<=3 parcourent toutes les entrées à une ligne, avec tables locales signées aléatoires et offsets ; k+r=4 teste des entrées aléatoires et des entrées factorisées par tous les P échelonnés admissibles. Comptes originaux exacts par énumération des témoins, pas seulement vérification des parités symboliques. Le premier lancement a détecté une erreur dans l'énumérateur RREF (tri numérique des lignes au lieu de tri des pivots) ; correction par tri des pivots, puis le lancement ci-dessous réussit. Les tests ne certifient pas la borne asymptotique ni le circuit Lean.

```python
from itertools import product,combinations
import random
rng=random.Random(24122026)
def maps(K,j):
    for rows in combinations(range(1,1<<K),j):
        rows=tuple(sorted(rows,key=lambda v:v&-v))
        piv=[(v&-v) for v in rows]
        if piv!=sorted(piv) or len(set(piv))!=j: continue
        if any(rows[i]&piv[t] for i in range(j) for t in range(j) if i!=t):continue
        yield rows
def P(rows,x):return sum(((v&x).bit_count()%2)<<i for i,v in enumerate(rows))
def trivial(X):return all(any(X[v]!=X[v^t] for v in range(len(X))) for t in range(1,len(X)))
def cnt(x,table,off):
    G=len(x); z=0
    for y in range(1<<G):
        p=1
        for a in range(G):
            p*=table[(x[a^off[0]]<<2)|(((y>>(a^off[1]))&1)<<1)|((y>>(a^off[2]))&1)]
            if not p:break
        z+=p
    return z
def local_valid(x,rows,XX,k):
    B=1<<k;G=len(x);Q=1<<len(rows)
    return all(trivial(XX[a]) and all(x[a^u]==XX[a][P(rows,u)] for u in range(0,G,B)) and all(XX[a^(1<<i)][v]==XX[a][v^P(rows,1<<i)] for i in range(k) for v in range(Q)) for a in range(B))
def candidates(x,rows,k):
    Q=1<<len(rows)
    for X in product((0,1),repeat=Q):
        XX=tuple(tuple(X[v^P(rows,a)] for v in range(Q)) for a in range(1<<k))
        if local_valid(x,rows,XX,k):yield XX
def piece(XX,rows,table,off):
    Q=1<<len(rows); z=1
    p=[P(rows,v) for v in off]
    for X in XX:
        a=0
        for Y in product((0,1),repeat=Q):
            a+=int(all(table[(X[v^p[0]]<<2)|(Y[v^p[1]]<<1)|Y[v^p[2]]]!=0 for v in range(Q)))
        z*=a
    return z
cases=checks=direct=0
for k,r in [(1,1),(2,1),(1,2),(2,2)]:
    K=k+r;G=1<<K; M=[rows for j in range(r+1) for rows in maps(K,j)]
    assert len({tuple(P(rows,x)==0 for x in range(G)) for rows in M})==len(M)
    xs=list(product((0,1),repeat=G)) if G<=8 else [tuple(rng.randrange(2) for _ in range(G)) for _ in range(8)]
    if G>8:
        for rows in M:
            X=tuple(rng.randrange(2) for _ in range(1<<len(rows)))
            xs.append(tuple(X[P(rows,a)] for a in range(G)))
    for x in xs:
        stab=[h for h in range(G) if all(x[a]==x[a^h] for a in range(G))]
        eligible=len(stab)>=1<<k
        good=[]
        for rows in M:
            c=list(candidates(x,rows,k)); assert len(c)<=1;checks+=1
            if c: good.append((rows,c[0]))
            if G==4 or (G==8 and len(rows)<=1 and cases%13==0):
                allX=list(product((0,1),repeat=1<<len(rows)))
                brute=[XX for XX in product(allX,repeat=1<<k) if local_valid(x,rows,XX,k)]
                assert brute==c;checks+=1;direct+=1
        assert len(good)==int(eligible);checks+=1
        if good:
            rows,XX=good[0];assert set(stab)=={h for h in range(G) if P(rows,h)==0};checks+=1
        table=[rng.choice((-1,0,1)) for _ in range(8)];off=[rng.randrange(G) for _ in range(3)]
        z=cnt(x,table,off)
        assert sum(piece(XX,rows,table,off) for rows,XX in good)%2==(z%2 if eligible else 0);checks+=1
        cases+=1
print(cases,checks,direct)
# 587 10658 376
```
