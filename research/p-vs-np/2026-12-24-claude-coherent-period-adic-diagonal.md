# 24 décembre 2026 — Quotient cohérent des témoins, relèvement dyadique et diagonale tronquée

Statut : preuve écrite, tests entiers exécutés, hors catalogue Lean vérifié. Originalité scientifique non établie. Prose originale CC BY 4.0, code original Apache-2.0 selon LICENSING.md. Aucune nouvelle borne générale de circuits.

## Difficulté unique

La note dynamic-period-diagonal-barrier (af969738ccfb23efbee5ad646a3e68a01de5f890) ne conservait que la parité : elle répliquait les témoins quotient indépendamment dans les sites restants, donnant A^(2^k) au lieu de A. Peut-on conserver des coefficients modulo 2^h, avec des stabilisateurs d'entrée ET de témoin inconnus, sans payer une division par le nombre de sites ? Oui, en reliant les tables relatives des témoins entre elles, comme celles de l'entrée, puis en stratifiant par le stabilisateur JOINT. Cela permet une obstruction portant directement sur une valeur dyadique tronquée, et non seulement sur son coefficient à tau=1.

## Énoncé

Notations exactes de invariant.tex (Claude) : k=7n, K=k+r, 0<=r<=n, G=F2^K, d=2^(28n), w=64n. V est une somme invariante sur G de taille (s,rho), s<=n^c 2^(32n), rho<=d, beta identité (une bijection peut être absorbée dans les offsets). Le facteur signé sigma appartient à {-1,0,1}. S(x), S(y) désignent les groupes des translations laissant respectivement toutes les lignes de x et de y invariantes. Pour j<=r, définir

    Z_j(x,tau) = sum_{y: codim(S(x) intersect S(y))=j} weight_V(x,y,tau).

Il existe une somme invariante L_j sur F2^k avec cnt_Lj(x,tau)=Z_j(x,tau) EXACTEMENT, pour tous x et tau, dont les trois coûts locaux (portes, variables, arguments de variables) sont chacun au plus

    C0 [(s+rho+1)(K+1)^2 2^j + d(K+1)^2 2^(r+j) + (K+1)^3 + w].

Elle lit au plus d2^r arguments d'entrée. Les L_j sont indépendantes de x et tau. Si q>=0, h>=1, J=q+h-1 et
    r >= J+(c+5)log2(n+1)+C
pour C absolue assez grande et n grand, les J+1 pièces sont admissibles au budget de la proposition universelle : taille (2^r 2^(32n),2^(32n)), nombre <=2^n. Pour tout x tel que codim S(x)<=q et chaque tau,

    cnt_V(x,tau) = sum_{j=0}^J cnt_Lj(x,tau) (mod 2^h).

Définir val_{<=h} par la somme pondérée 2^(-tau) pour 1<=tau<=h uniquement (h<=2^w-1 ici). En conséquence,
    val_{<=h,V}(x) - sum_{j<=J} val_{<=h,Lj}(x) appartient à Z.
En forçant les pièces à s'annuler pour tau>h, on obtient une liste autorisée pour laquelle aucune entrée de codimension <=q ne réalise la diagonale sur la valeur tronquée avec décalage 1/2, même approximativement à distance modulo 1 <=1/4. Si V est lui-même borné aux échelles <=h, cela interdit la diagonale sur sa valeur COMPLÈTE pour cette classe d'entrées. Plus généralement, pour cette liste et une diagonale complète à erreur <=1/4, il faudrait que la queue de V ait distance à Z >=1/4 sur l'entrée choisie. Il ne s'agit pas d'une contradiction au théorème réel de Claude.

## Preuve écrite

1. B=F2^k est le sous-espace des k premières coordonnées, U son complément fixe de dimension r. La beta de L_j est l'inclusion B->G. Chaque site a de B devine une matrice P_a de j lignes et K colonnes, et deux tables relatives X_a,Y_a à d,nu lignes respectivement, indexées par v dans F2^j. Tester P_a RREF de rang j et P_(a+e_i)=P_a pour chaque générateur de B. Ainsi une seule P commune subsiste, et son noyau H détermine P de manière unique (base RREF de l'annihilateur de H).

2. Pour A=X ET A=Y, imposer, à chaque site, pour chaque générateur e_i, ligne t et v,
    A_(a+e_i)(t,v)=A_a(t,v+P e_i).
Pour chaque u dans U imposer x(t,a+u)=X_a(t,P u).
La propagation donne A_a(t,v)=A_0(t,v+P a). La surjectivité de P et l'écriture g=a+u montrent que les X_a sont uniques pour P compatible avec x, et que x(t,g)=X_0(t,P g). Pour Y, chaque table Y_0 définit UN témoin global y(t,g)=Y_0(t,P g). Réciproquement, chaque y invariant sous H donne exactement UNE famille Y_a. Il n'y a pas de facteur A^(2^k) : la cohérence impose un témoin global, sans deviner une origine ni une base non canonique.

3. Imposer que le stabilisateur joint de (X_a,Y_a) soit trivial sur F2^j. Déterministement, pour chaque ligne f, calculer sa transformée de Walsh-Hadamard entière F(z)=sum_v (-1)^(z dot v) f(v). Une translation t est une période commune exactement si elle est orthogonale à chaque z de coefficient non nul dans une ligne. Donc tester que les fréquences actives engendrent F2^j, en insérant ces fréquences dans une base de pivots par élimination binaire déterministe. Aucun témoin de base n'est ajouté. Le test équivaut exactement à H=S(x) intersect S(y), par surjectivité de P. Le cas j=0 est autorisé.

4. Le facteur local vaut 1 si tous les tests passent et si, pour chaque z dans F2^j, la valeur de sigma sur les arguments Y_a(t,z+P g), X_a(t,z+P g') et tau est non nulle ; 0 sinon. Les facteurs originaux sont constants par coset de H. Comme j<=r<K, chaque coset a cardinal pair, donc le produit signé original vaut exactement 1 si tous ces facteurs sont non nuls, et 0 sinon. Le test est invariant par translation des tables relatives. Ainsi le poids original est conservé exactement (et non seulement modulo 2). Les étapes 1–3 donnent une bijection de témoins non nuls entre L_j et la strate j de V, sur chaque x et tau. La suppression des signes n'est valable que pour j<K.

5. Sous l'action de S(x), le stabilisateur de y est S(x) intersect S(y), donc l'orbite a taille 2^(j-q_x) où q_x=codim S(x). Le poids est constant sur cette orbite : translater les facteurs permute les sites, et x est invariant sous S(x). Pour q_x<=q et j>J, j-q_x>=h ; toutes les contributions omises sont divisibles par 2^h, y compris les contributions signées quand H est trivial. D'où la congruence et le résultat dyadique pour tau<=h. L'obstruction diagonale utilise cette liste, sans dépendance de la liste à x ; la distance modulo 1 entre un entier et 1/2 est 1/2.

6. Coûts fan-in deux. Les champs et leurs lectures voisines coûtent O((K+1)(jK+(d+nu)2^j)). RREF et égalité P O((K+1)^3). Calculer chaque P e_i, P u, P g, P g' par O((K+1)^2) XOR. Translater une tranche de 2^j bits par masque variable en j couches de multiplexeurs (O((j+1)2^j) portes). Chaque u est testé par d lectures dans X_a de coût O(2^j) chacune. Walsh-Hadamard : j couches d'additions sur j+2 bits par tranche, O((j+1)^2 2^j) portes par ligne. OU des supports, insertion des fréquences actives constantes dans une base binaire en O((j+1)^2 2^j) portes au total. Évaluation de 2^j copies de sigma et non-nullité O((s+1)2^j), conjonction et test tau<=h au plus O(w) supplémentaire. Tout est compté explicitement ; le rang du support sert de test déterministe interne et n'est pas une borne inférieure par rang. On obtient le majorant annoncé. Pour j<=r<=n, K<=8n, le terme d(K+1)^2 2^(r+j) est O(n² 2^(30n)), et les lectures d2^r<=2^(29n). Le premier terme est O(n^(c+2)2^(32n+J)) ; la marge en r absorbe les constantes. Les J+1 pièces rentrent dans la liste universelle. QED écrit.

## Tentatives non équivalentes et verrou

- Témoins locaux indépendants : le compte A^(2^k) ne conserve pas modulo 4 ; A=2, k>=1 donne 0 au lieu de 2. La cohérence de Y résout précisément ce problème, avec lectures des voisins.
- Décomposition selon le stabilisateur de x seul : elle élimine les orbites de taille 2, utiles modulo 4. La stratification par stabilisateur JOINT retient les orbites nécessaires, sans surcomptage par sous-périodes. Une division par taille d'orbite n'est jamais utilisée.
- Passer de cette congruence à une valeur dyadique sans borne de tau est invalide. Exemple exact : une ligne y, facteur local testant que le poids de Hamming de y sur tous les G sites est exactement 1, et tau=K+1. Le facteur est réalisable en O((K+1)2^K+w) portes et arguments par site (compteur saturé ou arbre d'additions), dans le budget de V. Indépendamment de x, il y a 2^K témoins, tous de stabilisateur trivial, et val=1/2. Toutes les strates j<=r sont nulles, même sur x constant. Cet exemple est un rappel précis de la limite, non une nouvelle borne inférieure. Ici h<=r+1<<K+1, donc la queue n'est pas contrôlable par la congruence. Dans invariant.tex tau peut aller jusqu'à 2^w-1, et conversion.tex décale les échelles de l'exposant de normalisation. Rien ne permet de les tronquer à O(log n). Dans la diagonale originale r=O(log n) : même notre nouvelle marge ne permet qu'une précision logarithmique en n, pas les échelles réellement utilisées.
- Prochaine difficulté exacte : produire une diagonale dont la queue dyadique est contrôlée par une structure des exposants, OU exploiter les périodes des champs auxiliaires sans périodicité de x. Pour obtenir une borne n^(1+epsilon), il faut aussi changer de tâche dure : context.tex donne O(N log N) portes pour le langage de Claude (N = longueur d'entrée du langage, distinct de n ci-dessus). Ni réduction des croisements générale ni transfert IPS/EF n'est démontré.

## Tests exacts réellement exécutés

Python 3, seed 24121530. Première tentative avec K=4 interrompue au délai (aucun résultat K=4 retenu). Relance exhaustive en x et y pour K=2,3 avec deux tables locales par entrée (toutes à 1 et signes aléatoires), offsets aléatoires ; 1056 cas, 2892 assertions comptées (dont 32 énumérations indépendantes de TOUTES les familles de tables locales au lieu de seulement celles propagées), 189 différences non nulles mais divisibles au module requis. Aucun échec sur la relance. Code ci-dessous : la borne de portes asymptotique n'est pas testée.

```python
from itertools import product,combinations
import random
R=random.Random(24121530)
def maps(K,j):
    for rr in combinations(range(1,1<<K),j):
        rows=tuple(sorted(rr,key=lambda v:v&-v)); piv=[v&-v for v in rows]
        if len(set(piv))==j and all(not rows[i]&piv[t] for i in range(j) for t in range(j) if i!=t):yield rows
def P(rows,a):return sum(((v&a).bit_count()%2)<<i for i,v in enumerate(rows))
def stab(*arrays):
    return {h for h in range(len(arrays[0])) if all(all(x[a]==x[a^h] for a in range(len(x))) for x in arrays)}
def spectral_trivial(*arrays):
    basis={}
    for x in arrays:
        f=list(x); step=1
        while step<len(f):
            for i in range(0,len(f),2*step):
                for t in range(i,i+step):f[t],f[t+step]=f[t]+f[t+step],f[t]-f[t+step]
            step*=2
        for v,c in enumerate(f):
            if c:
                while v:
                    p=v.bit_length()-1
                    if p in basis:v^=basis[p]
                    else:basis[p]=v;break
    return len(basis)==(len(arrays[0])-1).bit_length()
def weight(x,y,T,off):
    w=1
    for a in range(len(x)):
        w*=T[(x[a^off[0]]<<2)|(y[a^off[1]]<<1)|y[a^off[2]]]
        if not w:break
    return w
def valid(x,rows,XX,YY,k,T,off):
    Q=1<<len(rows); B=1<<k;G=len(x);p=[P(rows,v) for v in off]
    return all(spectral_trivial(XX[a],YY[a]) and all(x[a^u]==XX[a][P(rows,u)] for u in range(0,G,B)) and all(A[a^(1<<i)][v]==A[a][v^P(rows,1<<i)] for A in (XX,YY) for i in range(k) for v in range(Q)) and all(T[(XX[a][v^p[0]]<<2)|(YY[a][v^p[1]]<<1)|YY[a][v^p[2]]]!=0 for v in range(Q)) for a in range(B))
def piece(x,rows,k,T,off):
    Q=1<<len(rows);B=1<<k;G=len(x)
    reps=[next(a for a in range(G) if P(rows,a)==v) for v in range(Q)]
    X=tuple(x[a] for a in reps)
    XX=tuple(tuple(X[v^P(rows,a)] for v in range(Q)) for a in range(B))
    z=0
    for Y in product((0,1),repeat=Q):
        YY=tuple(tuple(Y[v^P(rows,a)] for v in range(Q)) for a in range(B))
        z+=valid(x,rows,XX,YY,k,T,off)
    return z
cases=checks=direct=nonzero=0
for k,r in [(1,1),(1,2),(2,1)]:
    K=k+r;G=1<<K; M=[list(maps(K,j)) for j in range(r+1)]
    xs=list(product((0,1),repeat=G)) if G<=8 else [(0,)*G,(1,)*G]+[tuple(R.randrange(2) for _ in range(G)) for _ in range(5)]
    if G>8:
        for rows in M[1]:
            xs.append(tuple(P(rows,a) for a in range(G)))
    for x in xs:
        for T in ([1]*8,[R.choice((-1,0,1)) for _ in range(8)]):
            off=[R.randrange(G) for _ in range(3)]; S=stab(x); q=K-(len(S)-1).bit_length()
            bins=[0]*(K+1)
            for y in product((0,1),repeat=G):
                w=weight(x,y,T,off)
                if w:
                    H=stab(x,y);j=K-(len(H)-1).bit_length(); bins[j]+=w
            got=[sum(piece(x,rows,k,T,off) for rows in mm) for mm in M]
            assert got==bins[:r+1];checks+=r+1
            for J in range(r+1):
                if J>=q:
                    h=J-q+1; diff=sum(bins)-sum(got[:J+1]);assert diff%(1<<h)==0;checks+=1;nonzero+=diff!=0
            if G==4 and cases%4==0:
                for rows in M[0]+M[1]:
                    Q=1<<len(rows);alltab=list(product((0,1),repeat=Q));B=1<<k
                    brute=sum(valid(x,rows,XX,YY,k,T,off) for XX in product(alltab,repeat=B) for YY in product(alltab,repeat=B))
                    assert brute==piece(x,rows,k,T,off);checks+=1;direct+=1
            cases+=1
print('cases checks direct nonzero',cases,checks,direct,nonzero)
# cases checks direct nonzero 1056 2892 32 189
```

## Audit cumulatif, provenance et limites de vérification

Mission relue dans la conversation. Branche research/p-vs-np, tête af969738ccfb23efbee5ad646a3e68a01de5f890 contrôlée avant écriture. README.md, docs/complexity.md, LICENSING.md, les notes dynamic-period-diagonal-barrier et fast-stabilizer-quotient récupérées et relues de manière ciblée ; pas de relecture exhaustive du journal, les chemins MISSION.md et JOURNAL.md essayés sous research/p-vs-np donnent 404. Quatre sources Lean propres au dépôt intégralement relues : DirectionObstruction cd142f560d90b36500a2729513aeccdc863dcef1, AdaptiveBranchCounterexample 581edc2793977fddac45297f441c8e1f24930e99, TransferEncodingObstructions 187268314042a664080c447f4dc2a140f13afde6, SparseZeroCutoff c5e8b46b2417942218a5327c97db716f0b132544. Commit historique cee50932184204f31f5347b1e4234f3611c56a98 et patch récupérés, inspection ciblée (branche réelle et distinction entre certificats locaux et extensions). Aucun changement des modules ni du catalogue Lean.

Claude : https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits ; tête constatée a9d52cd52f439085d5bcb306a8c318cd258878e9 ; MIT ou CC0 1.0, tiers exclus. Invariant.tex 2cbc186cd6dad95a74692782b93436ea294cfcd1 relu intégralement, c'est la base de l'énoncé. TeX diagonal fe58bacea7d610b36c2717eeeaedc864ff636745, crossing c5ffc7df780c2f424207183c8bc5c569fd30a3c7, saving bc297a6f7408439b61a6318b90ee5e6b71c3c149, halving 41ea3683479d840f6d52de5ef8d165841d006a5b, conversion 89bd6ff5b882c7079ed35564f19dd0308d0e32d9, context 72df9d0602eeb72371a07f65afc913d5e46955af récupérés (context relu intégralement, autres inspection ciblée). Saving préserve la valeur exactement avec plusieurs pièces, énergie quadratique ; Halving restauration de degré et erreurs, Conversion normalisation et grand décalage d'échelle. Notre construction ne remplace aucun de ces lemmes. Main 27beba2cb492c7ade3aecbf3b598063ac65009b5, DataMovement 77648d81edb1bdabe6f4c1bf9123960d0dddffc2, Predictors b3baa77183f7866417de4e35420002ae51f16b71, Language d11ad80cc80abcf0b684f9e1ded4d5f83c77082b récupérés, inspection ciblée des imports et énoncés. README Lean annonce 4.34.1 et trois axiomes propext, Classical.choice, Quot.sound ; différences de comptabilité entre Lean et texte, notamment coût total et entrée courte pour halving. Aucun audit transitif ni compilation indépendante : command -v lean lake elan ne renvoie rien. PDF GitHub blob (947 KB, affichage HTML seulement) et raw tentés, non accessibles au visualiseur ; aucune page PDF inspectée. Ne pas traiter README ou compte rendu externe comme preuve recompilée.

Gajesh : SHA 6cec711c03c2c0ed2acd857c193e5049b9487b74 retourne encore 422. Recherches sur ID 71949bec-ddc8-4933-96ca-42263a7ed15f, zero remainder, lane projection et CircuitBreaker sans source primaire exacte. Version distincte https://github.com/Gajesh2007/superlinear-circuit-bounds/tree/3380d1789ba4c56e32ae504e7971a57f5ae09e7e, README daté 15 décembre 2026, MIT, paper2 TeX 8cd70856eaa3c862761f09e7e311d5947043501d récupéré et passages lanes relus : largeurs et facteurs locaux peuvent varier arbitrairement selon les lanes, contrairement à l'invariance requise ici. Ce texte annonce un langage P et une borne n(log n)^sigma0, ainsi que C n(log log n)^R sans reste soustractif, pas une validation du SHA demandé ni de n sqrt(log2 n)/5. Le README donne deux manuscrits et des tests Python, aucun Lean identifié pour la soumission exacte. Ryan Williams, source primaire https://people.csail.mit.edu/rrw/ai-findings.html, manuscrit décembre 2026 : SPACE[O(n)] et ATIME[O(n)] avec identité F2 et diagonale distribuée, distinct de P. Claude vise P et aussi circuits probabilistes/quantiques ; Gajesh annonce P dans son second manuscrit (non audité complètement). Ces bornes quasi linéaires, si valides, sont compatibles avec P=NP et P inclus dans P/poly. Aucune séparation NP/non-P/poly.

## Antériorités et barrières

Castillo-Ramirez & Sánchez-Álvarez, The number of configurations in the full shift with a given least period, https://arxiv.org/abs/2102.09524 (2021), comptage par stabilisateurs exacts via inversion de Möbius ; Bulatov & Kazeminia, STOC 2022, https://doi.org/10.1137/23M1548633, comptage modulaire sous automorphismes, proches. La stratification des orbites est classique ; nouveauté de la compilation cohérente au budget diagonal de Claude non établie. Baker-Gill-Solovay (1975), https://doi.org/10.1137/0204037 ; Razborov-Rudich STOC 1994 / ECCC TR94-010 https://eccc.weizmann.ac.il/report/1994/010/ ; Aaronson-Wigderson ECCC TR08-005 https://eccc.weizmann.ac.il/report/2008/005/ : la construction utilise la description structurelle des facteurs, pas une propriété de table de vérité ; elle ne traite pas de portes oracle ni leurs extensions algébriques, aucun franchissement des trois barrières n'est démontré. ECCC TR25-080 https://eccc.weizmann.ac.il/report/2025/080/, Elbaz et al., et TR25-079 https://eccc.weizmann.ac.il/report/2025/079/ (2025) traitent de fragments d'IPS en caractéristique positive, et citent FOCS 2022 et CCC 2024. Une congruence de comptes sur entrées périodiques ne donne pas une identité polynomiale formelle IPS stable sous substitution d'extensions arbitraires. Aucun transfert EF. Recherche bibliographique non exhaustive.
