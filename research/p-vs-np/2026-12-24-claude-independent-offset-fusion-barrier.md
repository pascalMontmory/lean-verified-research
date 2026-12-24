# 24 décembre 2026 — Capacité exponentielle quadratique pour absorber les faisceaux inactifs à décalages indépendants

Statut : preuve combinatoire écrite ci-dessous, tests exacts exécutés, originalité bibliographique non établie, pas de compilation Lean. Ni nouvelle borne de circuits, ni transfert IPS/EF. Ce texte est une note de recherche, pas une déclaration certifiée du catalogue Lean.

## 0. Provenance et audit

Mission relue dans la consigne. Tête initiale de research/p-vs-np : 84495cad1acde7d908af8b7089903fb9d75ddb65. Journal : 35 notes datées avant cette session (arborescence consultée, dernière note direct-rehosting relue en détail, quatre notes Claude/restauration voisines récupérées et indexées, pas de relecture exhaustive des anciennes notes IPS). README.fr, LICENSING, docs/complexity et lean/Complexity/README récupérés. Quatre sources Lean intégrales récupérées et relues : DirectionObstruction cd142f560d90b36500a2729513aeccdc863dcef1 ; AdaptiveBranchCounterexample 581edc2793977fddac45297f441c8e1f24930e99 ; TransferEncodingObstructions 187268314042a664080c447f4dc2a140f13afde6 ; SparseZeroCutoff c5e8b46b2417942218a5327c97db716f0b132544. Commit cee50932184204f31f5347b1e4234f3611c56a98 accessible, diff rank-branching consulté. Le catalogue ne prouve aucune borne générale. Licence du dépôt : CC BY 4.0 pour la prose originale, Apache 2.0 pour le code original, selon LICENSING.md.

Claude : anthropics/crypto-notes, commit a9d52cd52f439085d5bcb306a8c318cd258878e9, note 000139, https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits. Licences MIT/CC0 selon le dépôt ; pas de reproduction de la preuve tierce. README et Lean README, tex/diagonal, crossing, saving, invariant, halving, conversion, context, networks, Lean/Superlinear/Main, DataMovement, Predictors, Language, Statements et lean-toolchain récupérés, lecture ciblée de saving étapes 1–6 et définition du réseau. PDF blob c9a23a3045a8b77f737150d491e11475c74202ab, accès raw web à nouveau impossible. Lean/lake absents du runtime (command -v exécuté), donc pas de compilation ni contrôle transitif des axiomes ; le README source annonce Lean 4.34.1 et propext, Classical.choice, Quot.sound. Notre dépôt annonce Lean 4.8.0, ne pas confondre. Corrections à la note précédente : Statements.lean bb96f48ed64fa3fe3aa8445b9c86ec57ea1212f2 et Language.lean d11ad80cc80abcf0b684f9e1ded4d5f83c77082b affirment la borne du langage dans P à **toutes les longueurs assez grandes**, et celle du tri à une infinité de longueurs. Le coût intermédiaire est l'énergie (somme des carrés des charges), distincte des portes ; la conversion par look-ups est indispensable. context.tex indique une borne supérieure O(n log n) pour le langage particulier.

Gajesh : recherche web et commit GitHub global du SHA et UUID sans résultat exact. Dépôt lié Gajesh2007/superlinear-circuit-bounds, commit de main 3380d1789ba4c56e32ae504e7971a57f5ae09e7e, https://github.com/Gajesh2007/superlinear-circuit-bounds/tree/3380d1789ba4c56e32ae504e7971a57f5ae09e7e ; licence MIT (blob 818ad99def63efcabb9afff9cb350baaffdddb6e). README daté 15 décembre, paper2_elementary_p_lower_bound.tex blob 8cd70856eaa3c862761f09e7e311d5947043501d, annonce une borne n(log_2 n)^sigma_0 pour un langage L_joint dans P, circuits B2, via sommes exactes sur F2, restauration et lanes ; pas les expressions littérales zero remainder / lane projection dans ce TeX. Aucun Lean dans l'arbre du dépôt, seuls scripts Python ; pas d'audit complet ni exécution de ces scripts. Commit demandé 6cec711c03c2c0ed2acd857c193e5049b9487b74 donne HTTP 422 ici, UUID 71949bec-ddc8-4933-96ca-42263a7ed15f introuvable. La borne n sqrt(log_2 n)/5 ne peut être attribuée comme théorème démontré à cette source différente. Les revendications de Paper 1 portent notamment sur SPACE[O(n)] et ATIME[O(n)], ne pas confondre avec P. P est inclus dans NP et dans P/poly ; si P=NP, alors NP est inclus dans P/poly, mais cette dernière inclusion ne suffit pas à démontrer P=NP. Une borne quasi linéaire en P est compatible avec P=NP.

## 1. Verrou : absorber les fils inactifs sans changer leurs tenseurs d'égalité

La note direct-rehosting démontrait une obstruction quadratique du degré dans l'architecture particulière inward/outward, sur des décalages nuls. Peut-on généraliser la fusion, y compris sans partition de couleurs et avec des hôtes arbitraires, pour éliminer directement une fraction constante des faisceaux laissés inactifs ?

On se place sur un graphe simple fini G=(V,E), D-régulier, et on choisit comme groupe de sites F2^E. Le fil e=uv a décalage 0 à u et vecteur de base e_e à v. Le graphe relevé H a donc sommets (u,g), g dans F2^E, et arêtes (u,g)--(v,g+e_e). Cela satisfait la définition du graphe invariant de networks.tex (charges constantes y>0, mêmes tenseurs par site). On ne suppose pas que cette famille survient nécessairement lors de la conversion d'un circuit particulier. Le grand nombre de sites peut être incorporé dans un réseau plus large par copies disjointes ; aucun transfert aux coûts finaux n'est revendiqué.

Une fusion est une partition arbitraire des sommets originaux en hôtes de capacité M, suivie de contraction des fils dont les deux extrémités sont dans le même hôte. Elle peut être choisie en fonction des données, par branche, et ne doit pas nécessairement respecter l'invariance (relaxation favorable). Une suite de fusions sans scissions est incluse en considérant la partition finale. On compte uniquement les fils originaux encore inchangés ; pas les fils recodés par des identités signées.

**Théorème.** Pour toute partie non vide A de H, de cardinal m et de degré moyen a dans H[A], si a >=32, alors log_2 m >= a^2/512. Par conséquent, si une fusion de capacité M absorbe une fraction eta des fils originaux (ou une fraction eta de leur énergie uniforme), et eta D >=32, elle impose M >= 2^(eta^2 D^2/512). Pour tout M, la fraction absorbée est au plus min(1,max(32,sqrt(512 log_2 M))/D). Même énoncé pour l'absorption d'un sous-ensemble des fils originaux, avec eta rapporté au nombre total initial.

## 2. Deux tentatives non équivalentes

Première tentative : chaque composante du relèvement se plonge dans l'hypercube des parités d'arêtes. En effet, la valeur de ∂g+e_u dans F2^V est constante le long des arêtes (∂ est l'incidence mod 2), donc g identifie u dans une composante. L'inégalité isopérimétrique classique du cube donne a<=log_2 m après sommation sur composantes. Il en résulte seulement M>=2^(eta D). On obtient aussi par chemins projetés simples de longueur d, dans un sous-graphe de degré minimal d, au moins d! extrémités distinctes : à chaque pas il reste d-i voisins dont le sommet de base n'a pas été visité. Le masque d'arêtes d'un chemin simple, avec le départ fixé, détermine son ordre. Ce renforcement donne log m=Omega(d log d), insuffisant face aux composantes complètes de taille 2^Theta(d^2).

Seconde tentative : compter des marches qui réutilisent des sommets mais jamais une arête de base, en plafonnant le nombre de visites par sommet. Cela permet une longueur quadratique en d, et le nombre d'ordres différents d'un même masque d'arêtes est contrôlé. Démonstration suivante.

## 3. Preuve du théorème

Soit J un sous-graphe non vide de H, de degré minimal entier d>=16, avec m' sommets. Fixons un sommet de départ. Posons k=floor(d/16)>=1 et L=floor(kd/4). Nous construisons des marches de L pas dans J dont la projection sur G satisfait :
- aucune arête de base n'est parcourue deux fois ;
- chaque sommet de base apparaît au plus k fois dans la liste des sommets visités, départ et arrivée inclus.

Au temps t<L, il y a t+1 visites. Au sommet de base actuel, au plus 2k arêtes déjà utilisées sont incidentes, puisque chaque visite contribue au plus deux incidences. Au plus floor((t+1)/k)<=L/k<=d/4 sommets de base sont saturés. Parce que le graphe de base est simple, chaque voisin du sommet relevé actuel a un sommet de base distinct, et chaque arête de base incidente a au plus un relevé qui part de ce sommet. Ainsi sur les au moins d choix dans J, au plus 2k sont interdits par réutilisation d'arête et au plus d/4 par saturation de la destination. Il reste au moins d-2k-d/4 >= d/2 choix. Le nombre de marches admissibles est au moins (d/2)^L.

Pour un ensemble fixé F de L arêtes de base utilisé par une telle marche, le graphe (V,F) a degré maximal au plus 2k. En partant du sommet de base fixé, il admet au plus (2k)^L marches de longueur L. Une marche projetée détermine son relèvement depuis le départ fixé. Il y a donc au moins (d/(4k))^L >=4^L ensembles F distincts. Aucune arête n'a été répétée, donc le site d'arrivée est le site initial plus la somme des vecteurs de base associés à F. Ces sommes sont toutes distinctes. Les extrémités appartiennent à J ; m'>=4^L. Puisque k>=d/32 et L>=kd/8 pour d>=16, log_2 m'>=2L>=d^2/128.

Pour A de degré moyen a>=32, supprimons itérativement les sommets de degré strictement inférieur à a/2. Si tout disparaissait, le nombre total d'arêtes supprimées serait strictement inférieur à m a/2, contradiction. Le sous-graphe restant a un degré minimal entier d>=a/2>=16. En appliquant le lemme, log_2 m>=log_2 m'>=d^2/128>=a^2/512.

Pour une partition en hôtes, le degré interne moyen global est eta D si eta est la fraction de toutes les arêtes internes, car chaque arête contribue deux fois. Il est la moyenne des degrés moyens des hôtes pondérée par leurs tailles. Au moins un hôte a donc degré moyen >=eta D. Il suffit de lui appliquer le théorème. Si on ne compte qu'un sous-ensemble d'arêtes internes, le degré moyen global des arêtes réellement internes est au moins eta D, et l'argument reste valable. Toutes les conclusions sont déterministes, valables branche par branche, sans hypothèse sur les tenseurs ni leurs coefficients.

## 4. Optimalité en ordre exponentiel et portée

Pour G=K_(D+1), une composante de H a (D+1)2^(D(D-1)/2) sommets. Preuve : fixer le départ (u0,g0). Pour un sommet final u, les vecteurs g possibles sont exactement ceux tels que ∂(g+g0)=e_u+e_u0. L'incidence a rang D (les arêtes d'un arbre couvrant donnent une base du sous-espace de parité paire). Tout masque d'arêtes ayant ce bord peut être parcouru depuis u0 vers u par une marche : ajouter deux copies d'arêtes d'un arbre couvrant connecte toutes les arêtes sans changer la parité, puis utiliser un chemin eulérien. Ainsi il y a 2^(|E|-D) sites par sommet de base. La partition en composantes absorbe toutes les arêtes avec capacité 2^O(D^2). Plus généralement, si d+1 divise D+1, partitionner les sommets de base en cliques de taille d+1 puis prendre les composantes des relevés des cliques absorbe exactement d/D des arêtes avec capacité (d+1)2^(d(d-1)/2). Cela montre que l'ordre quadratique en eta D de l'exposant est optimal dans ce modèle relaxé de partitions arbitraires. Pas de revendication que ces partitions sont réalisables avec les paramètres de restriction et d'invariance de Stage.

Le contraste avec des décalages nuls est essentiel : dans K_(D+1) à décalages nuls, les hôtes correspondant aux sites absorbent tous les fils avec capacité D+1. Une répartition plus astucieuse des hôtes peut donc vraiment aider dans ce cas, mais pas uniformément sur les réseaux invariants.

Pour un nombre d'invités polynomial en D, la fraction des fils originaux absorbable directement est O(sqrt(log D)/D), et pour eta constant il faut 2^Omega(D^2) invités. Si la fusion doit utiliser O(F) invités après une restriction d'indice F, alors F=2^Omega(D^2) pour cette absorption, et le nombre de dimensions sacrifiées est Omega(D^2), sous cette hypothèse de capacité. Cela exclut l'idée de traiter les inactifs par des fusions plus générales seulement. Cela ne contredit pas Claude, qui réécrit les fils actifs à l'aide d'identités signées, ni la note précédente qui borne une autre architecture. Les nouveaux fils issus d'une réécriture peuvent avoir des décalages dépendants ; le présent résultat ne leur est pas automatiquement applicable. Des tenseurs triviaux peuvent permettre d'éliminer des fils sans fusion ; aucune borne intrinsèque de la fonction n'est démontrée. Une compression signée qui modifie les égalités, ou une scission avec recodage de données, sort du modèle et reste ouverte. Le verrou exact est donc de concevoir une telle réécriture pour les inactifs en conservant le coût de conversion, pas de rechercher une meilleure partition d'hôtes.

## 5. Contrôles exacts exécutés

Python local, pas Lean. Première vérification de l'approche hypercube : 3563 ensembles (63 sous-ensembles non vides exhaustifs du cycle relevé de K3, plus échantillons de K3 à K7), vérification entière 2^(2e)<=m^m. Seconde vérification ci-dessous : 157 assertions exhaustives sur les marches de petits cliques (d jusqu'à 8, k=1,2, L<=5), 7640 contrôles de branchement sur préfixes échantillonnés dans des graphes circulants réguliers de degré 16 à 128, cinq tailles de composantes calculées exactement : 2,6,32,320,6144 pour d=1..5. Les préfixes testés ne sont pas un contrôle exhaustif des sous-graphes de grand degré. Les tests ne remplacent pas la preuve.

```python
from itertools import combinations
from collections import Counter, deque
from random import Random
r = Random(139)
checks = 0
for n in range(3,10):
    E = {e:i for i,e in enumerate(combinations(range(n),2))}
    for k in (1,2):
        for L in range(1,min(5,n*k-1)+1):
            ends = Counter()
            def rec(u,vis,mask,t):
                if t == L:
                    ends[(u,mask)] += 1
                    return
                for v in range(n):
                    if v == u or vis[v] >= k: continue
                    bit = 1 << E[tuple(sorted((u,v)))]
                    if mask & bit: continue
                    vis[v] += 1
                    rec(v,vis,mask|bit,t+1)
                    vis[v] -= 1
            vis = [0]*n
            vis[0] = 1
            rec(0,vis,0,0)
            paths = sum(ends.values())
            assert max(ends.values(),default=0) <= (2*k)**L
            checks += 1
            a = n-1-2*k-L//k
            if a > 0:
                assert paths >= a**L
                checks += 1
            assert len({mask for u,mask in ends}) == len(ends)
            checks += 1
print(checks) # 157
steps = 0
for d in (16,24,32,48,64,128):
    n = 2*d+1
    k = d//16
    L = k*d//4
    assert k >= 1 and 128*(2*L) >= d*d
    for _ in range(20):
        u = 0
        vis = Counter({u:1})
        used = set()
        for t in range(L):
            cand = [v for v in sorted({(u+i)%n for i in range(-d//2,d//2+1) if i})
                    if vis[v]<k and tuple(sorted((u,v))) not in used]
            assert 2*len(cand) >= d
            steps += 1
            v = r.choice(cand)
            used.add(tuple(sorted((u,v))))
            vis[v] += 1
            u = v
        assert len(used)==L and max(vis.values())<=k
        deg = Counter(v for e in used for v in e)
        assert max(deg.values())<=2*k
print(steps) # 7640
for d in range(1,6):
    n=d+1
    edges=list(combinations(range(n),2))
    adj=[[] for _ in range(n)]
    for i,(u,v) in enumerate(edges):
        adj[u].append((v,1<<i))
        adj[v].append((u,1<<i))
    seen={(0,0)}
    q=deque(seen)
    while q:
        u,g=q.popleft()
        for v,b in adj[u]:
            x=(v,g^b)
            if x not in seen:
                seen.add(x)
                q.append(x)
    assert len(seen)==n*2**(d*(d-1)//2)
    print(d,len(seen))
```

## 6. Antériorités et barrières

Relèvements homologiques mod 2 classiques (par exemple https://arxiv.org/abs/1910.04278, référence de recherche à confirmer pour le texte exact ; construction de revêtements également https://doi.org/10.1080/10586458.2021.1926013). Isopérimétrie du cube classique Harper/Bernstein/Lindsey/Hart ; discussion https://arxiv.org/abs/1909.10435 ; isopérimétrie des produits https://arxiv.org/abs/2407.02058. Recherches ciblées arXiv, ECCC, STOC, FOCS et CCC n'ont pas isolé l'énoncé précis en d² pour les fusions ; pas une preuve de nouveauté, possible antériorité dans la littérature des revêtements et marches. Ne pas revendiquer l'inégalité classique ou les revêtements comme inventions. Résultat distinct des bornes d'Element Distinctness de Weis (https://github.com/danielweis/list-distinctness-circuits) et Bhattacharjee (https://www.preprints.org/manuscript/202611.0576, v4 4 décembre), qui portent sur la fonction. Dong–Fan, https://arxiv.org/abs/2612.20597, est conditionnel à Weak #ETH et concerne QFT exacte.

Relativisation : argument sur un graphe explicite de portes/fils, ne s'applique pas à une porte oracle arbitraire. Preuves naturelles : aucun prédicat constructif/large/utile de fonctions booléennes fourni (Razborov–Rudich, ECCC TR94-010 https://eccc.weizmann.ac.il/report/1994/010/). Algébrisation : pas de simulation d'un oracle polynomial ni de séparation de classes (Aaronson–Wigderson ECCC TR08-005 https://eccc.weizmann.ac.il/report/2008/005/). Ce sont des limites, pas un franchissement démontré de ces barrières. IPS/Extended Frege autorisent des extensions qui changent l'architecture et peuvent cacher les décalages ; pas de transfert. La difficulté ouverte unique reste la réécriture signée des faisceaux inactifs avec coûts de conversion contrôlés.
