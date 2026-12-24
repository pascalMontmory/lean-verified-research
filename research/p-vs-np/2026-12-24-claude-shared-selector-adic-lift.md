# 24 décembre 2026 — Relèvement dyadique des sélecteurs partagés : caractérisation exacte

Statut : preuve écrite, tests exacts exécutés, antériorité algébrique établie, originalité de l'application non établie. Note de recherche hors catalogue Lean vérifié. Aucun résultat nouveau sur P vs NP ni IPS/EF général. Prose CC BY 4.0, code original Apache-2.0 selon LICENSING.md.

## Verrou unique

La note linear-shear-selector (4fc51b5dd9003a14f5baa21c2b4cfa5295798a21) donne une annulation universelle sur F2 avec un seul mot de sortie, tandis que adaptive-kernel-selector (df25ad594b4e0dfa71155dcd20cb47bb21e756fa) écarte le calcul distribué bon marché du témoin. Ici on NE calcule aucun témoin : on partage un indice de sommation entre plusieurs sites et on veut relever la parité modulo 2^k. Conjecture testée : une précision arbitraire pourrait être obtenue avec un sélecteur commun de longueur O(y+k), indépendamment du nombre r de sites, grâce aux coefficients signés. Fausse dans le modèle universel ouvert ci-dessous. Le résultat ne couvre pas toutes les réécritures de Claude.

## Théorème

Soient a,y,k >=1, V=F2^a, c:V -> Z, c(0)=1. Sur les étiquettes (X,Y) avec X de taille y x a et Y de longueur y, T_v(X,Y)=(X,Y+Xv). On veut D=sum_v c(v) T_v congru à zéro modulo 2^k, entrée par entrée. Cela équivaut à la divisibilité par 2^k de sum_{v:Xv=z} c(v) pour tous X,z. Les coefficients peuvent être signés, arbitrairement grands, mais sont indépendants des données X,Y. Pour S subset [a], définir M_S=sum_{v: tous v_i=1 pour i dans S} c(v).

(A) Caractérisation complète, même sans normalisation :
    D = 0 mod 2^k  <=>  pour tout S,
    2^max(0,k-max(0,|S|-y)) divise M_S.
Le passage de c aux M_S est unimodulaire (inversion de Möbius sur le cube). En particulier le nombre de vecteurs de coefficients modulo 2^k non normalisés qui conviennent est exactement 2^{sum_{j=0}^a binom(a,j) min(k,max(0,j-y))}. Cela décrit les solutions, pas seulement leur dimension sur F2.

(B) Il existe une relation normalisée si et seulement si a>=y+k. Dans ce cas, au moins 2^{y+k} coefficients sont impairs, borne atteinte par l'indicatrice d'un sous-espace de dimension y+k contenant 0. Le remplacement de T_0 par -sum_{v!=0} c(v)T_v requiert donc au moins 2^{y+k}-1 étiquettes distinctes à coefficient impair dans le modèle explicite. Ce n'est PAS une borne sur la taille d'un circuit factorisé.

(C) Pour r sites et un même v, autoriser tous les X_i de taille y x a indépendamment. Le tenseur joint est sum_v c(v) tensor_i T_v^(i). En empilant X_i et z_i on obtient exactement (A) et (B) avec y remplacé par ry. La dimension minimale est ry+k et le support impair minimal 2^{ry+k}. Si, à l'inverse, tous X_i sont obligatoirement identiques, les fibres non vides se réduisent à celles d'un site et le seuil reste y+k. Répéter la règle locale ne force pas l'égalité de ses données aux sites différents.

## Preuves

1. Nécessité de (A). Les fibres non vides sont les sous-espaces affines de codimension <=y (compléter X avec des lignes nulles). Tout tel sous-espace a une somme multiple de 2^k. Supposons que toutes les sommes sur les plats de codimension <=t soient multiples de 2^h, avec t>=1,h>=1. Pour un plat F de codimension t+1, choisir un parent P de codimension t-1 qui le contient, et deux contraintes affines indépendantes p=q=0 sur P dont l'intersection est F. Noter P_p,P_q,P_{p+q} les trois hyperplans relatifs à P, de codimension t. Sur les quatre classes de (p,q), on vérifie 2*1_F = 1_{P_p}+1_{P_q}+1_{P_{p+q}}-1_P. La somme pondérée sur F est donc multiple de 2^{h-1}. Induire jusqu'à épuisement de la précision. Les plats coordonnés définissant M_S donnent exactement la nécessité. Si y>=a, les singletons sont directement testés.

2. Suffisance de (A), mécanisme différent : écrire chaque équation affine binaire sous forme d'indicatrice, polynôme multilinéaire ENTIER sur les bits v_i. L'indicatrice d'une parité égale à 0 ou 1 est (1 +/- prod_{i dans I}(1-2v_i))/2 ; son terme constant est entier et tout coefficient d'un monôme non constant de taille j est multiple de 2^{j-1}. Un produit de y indicatrices, après v_i²=v_i, a tout coefficient du monôme S divisible par 2^max(0,|S|-y) : chaque choix de monômes non constants de tailles j_i apporte au moins sum_i(j_i-1) facteurs 2, et la taille de l'union des supports est <=sum_i j_i, le nombre de facteurs <=y. Les facteurs constants n'altèrent pas cette conclusion. Ainsi chaque contribution au produit scalaire avec c est multiple de 2^k par (A). Toutes les fibres conviennent, sans hypothèse sur le signe ou la hauteur des coefficients. La transformation M est triangulaire avec diagonale 1 en ordonnant par inclusion ; son inverse est entière. D'où la formule de comptage.

3. Preuve de (B). Si y+k>a, (A) impose tous les M_S pairs, donc tous les c(v) pairs par inversion entière, contradiction. Sinon, mettre t=y+k-1<a. La parité f=c mod 2 est non nulle et a toutes ses sommes sur monômes de taille <=t nulles modulo 2. La borne de poids de Reed-Muller donne au moins 2^{t+1} points non nuls. Preuve directe par induction : pour t=-1, poids >=1 ; t>=a force f=0 par inversion. Séparer la dernière coordonnée en f_0,f_1. La tranche f_1 annule les monômes de taille <=t-1 (multiplier par cette coordonnée), et f_0 aussi puisque leur somme annule les monômes de taille <=t. Si les deux sont non nulles, chacune pèse >=2^t. Si une seule est non nulle, elle annule encore tous les monômes de taille <=t et l'induction donne >=2^{t+1} (ou impossibilité si t>=a-1). L'égalité est réalisable : c(v)=1 pour v dans W, 0 sinon, dim W=y+k. L'intersection de W avec toute fibre non vide de X est un translaté d'un noyau de dimension >=k, donc sa taille est divisible par 2^k. Ce témoin se factorise comme prod_j(I+T_{e_j}) sur une base de W. Aucun calcul adaptatif du noyau nécessaire.

4. Preuve de (C). Pour toute sortie jointement accessible, le coefficient est la somme de c(v) sur l'intersection des fibres. Cette intersection est une fibre de la matrice empilée, laquelle parcourt toutes les matrices ry x a sous l'hypothèse d'indépendance des X_i. Les conclusions suivent. Pour X_i identiques, les contraintes incompatibles donnent une fibre vide, les compatibles une fibre unique ordinaire.

## Coût et diagonalisation : conséquences exactes, non extrapolées

Un défaut entier D divisible entrée par entrée par 2^k reste divisible après contraction par des tenseurs entiers arbitraires. Donc 2^{-s}D est nul modulo 1 si s<=k. Cette méthode donne un relèvement constructif, uniforme, pour un réseau dont la normalisation est bornée. Mais si s=k+1, il existe une entrée ouverte et une contraction par indicatrices pour laquelle 2^{-s}D=1/2 : choisir le témoin W ci-dessus et X de rang y sur W, z=0. Pour r sites indépendants, prendre rang ry sur W. C'est précisément l'écart de la diagonale de Claude. La précision ne peut pas être déduite d'un contrôle seulement modulo 2. Avec le témoin optimal a=ry+k, un sélecteur partagé doit disposer de ry+k bits pour indexer son support impair ; si a fixé, la précision universelle maximale est a-ry (si positive). La répétition du circuit local ne réduit pas ry dans ce modèle ; elle peut aider si l'on prouve de véritables dépendances entre les données, ce qui n'est pas garanti pour les entrées libres des sommes invariantes.

Ne pas confondre produit de sommes indépendantes et somme du produit avec v commun. Le premier a r indices et peut prendre un coût de r(y+k) bits avec le témoin uniforme, le second a un indice de ry+k bits mais exige a colonnes à chaque site. Le partage économise (r-1)k bits d'indexation par rapport à cette comparaison, pas le terme ry. Ce n'est pas un gain net de charge : les opérations X_i v et le transport du sélecteur restent à payer. Les facteurs de description peuvent être petits même avec support exponentiel. Le résultat ne démontre ni une borne d'énergie ni une impossibilité pour une réécriture non linéaire ou des coefficients dépendant des données.

Claude (invariant.tex) somme sur tau et utilise une échelle 2^{-tau}, tau codé en w bits ; conversion.tex comptabilise w+nu*2^k+n (ici k de Claude désigne la dimension du groupe, pas notre précision) pour l'erreur par terme. Notre relèvement local ne donne pas une garantie uniforme sans contrôler la normalisation totale, notamment les autres facteurs dyadiques. Le bon verrou est d'exploiter les dépendances des données et de contrôler le coût de leurs vérifications, OU une annulation entière exacte dans un modèle de mélange plus riche. Ne pas traiter la congruence F2 de Gajesh comme une égalité modulo 1 après mise à l'échelle.

## Tests exacts exécutés (Python 3)

Énumération de toutes les matrices X et de toutes leurs fibres distinctes ; énumération de tous les c modulo 2^k avec c(0)=1 pour onze triplets (a,y,k). 131914 comparaisons entre le système de congruences original et (A), 11 contrôles des poids minimaux / impossibilité. Trois tests conjoints, 505 contrôles supplémentaires de fibres avec le témoin constructif. Tout réussi. Reproduction :

```python
from itertools import product
def fibers(a,y):
    out=set()
    for rows in product(range(1<<a),repeat=y):
        groups={}
        for v in range(1<<a):
            z=tuple((v&w).bit_count()%2 for w in rows)
            groups.setdefault(z,[]).append(v)
        out.update(tuple(g) for g in groups.values())
    return sorted(out)
count=0
for a,y,k in [(1,1,1),(2,1,1),(2,1,2),(2,1,3),(3,1,1),
              (3,1,2),(3,2,1),(3,2,2),(4,1,1),(4,2,1),(4,3,1)]:
    q=2**k; fs=fibers(a,y); good=0; best=None; n=1<<a
    for tail in product(range(q),repeat=n-1):
        c=(1,)+tail
        ok=all(sum(c[v] for v in F)%q==0 for F in fs)
        pred=True
        for S in range(n):
            m=sum(c[v] for v in range(n) if v&S==S)
            e=max(k-max(S.bit_count()-y,0),0)
            if m%(1<<e): pred=False;break
        assert ok==pred;count+=1
        if ok:
            good+=1; w=sum(x%2 for x in c)
            best=w if best is None else min(best,w)
    assert best==(2**(y+k) if y+k<=a else None)
    print(a,y,k,good,best,len(fs))
assert count==131914
for a,y,r,k in [(4,1,2,2),(3,1,2,1),(4,1,3,1)]:
    d=r*y+k; assert d<=a
    for F in fibers(a,r*y):
        assert sum(v<1<<d for v in F)%(1<<k)==0
```

Pas de Lean/lake disponibles (command -v exécuté). Pas d'audit transitif ni de compilation Lean de Claude ni de ce résultat. Les tests finis ne démontrent pas le théorème général.

## Audit cumulatif, provenance et antériorités

Mission relue. Tête initiale de research/p-vs-np vérifiée df25ad594b4e0dfa71155dcd20cb47bb21e756fa. Inventaire de 39 notes et lecture ciblée de adaptive-kernel-selector, linear-shear-selector, crossing-height-energy, unequal-crossing-stage-audit, integral-degree-restoration et du commit historique cee50932184204f31f5347b1e4234f3611c56a98 (rank-branching). Journal non relu exhaustivement. Les quatre sources Lean requises relues intégralement sur research/p-vs-np : DirectionObstruction cd142f560d90b36500a2729513aeccdc863dcef1 ; AdaptiveBranchCounterexample 581edc2793977fddac45297f441c8e1f24930e99 ; TransferEncodingObstructions 187268314042a664080c447f4dc2a140f13afde6 ; SparseZeroCutoff c5e8b46b2417942218a5327c97db716f0b132544. Les résultats d'annulation et d'encodage ne fournissent pas de contrôle dyadique ; les contre-exemples de branche effective et de noyau ne sont pas répétés ici. README et LICENSING.md f7e12de5cbff0fe2367b155f0c740088349c221e relus.

Claude, version a9d52cd52f439085d5bcb306a8c318cd258878e9, https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits, licence MIT ou CC0 1.0 confirmée par README racine bc6adae88c2f1d06e2b2cd42128f9006f5e69cde. TeX récupérés et lecture ciblée : diagonal fe58bacea7d610b36c2717eeeaedc864ff636745 ; crossing c5ffc7df780c2f424207183c8bc5c569fd30a3c7 ; saving bc297a6f7408439b61a6318b90ee5e6b71c3c149 ; invariant 2cbc186cd6dad95a74692782b93436ea294cfcd1 ; halving 41ea3683479d840f6d52de5ef8d165841d006a5b ; conversion 89bd6ff5b882c7079ed35564f19dd0308d0e32d9 ; context 72df9d0602eeb72371a07f65afc913d5e46955af. PDF blob c9a23a3045a8b77f737150d491e11475c74202ab, nouvel essai raw via web, échec d'ouverture et donc aucune inspection PDF. Lean Main 27beba2cb492c7ade3aecbf3b598063ac65009b5, DataMovement 77648d81edb1bdabe6f4c1bf9123960d0dddffc2, Predictors b3baa77183f7866417de4e35420002ae51f16b71, Language d11ad80cc80abcf0b684f9e1ded4d5f83c77082b récupérés, lecture des déclarations et chaîne ; README Lean 871e9136583da02502c35cfccf1e78b5f660aeeb déclare Lean 4.34.1 et propext, Classical.choice, Quot.sound ; lean-toolchain confirme 4.34.1. La dichotomie Stage/absence de Stage est l'étape qui empêche de donner un exposant numérique dans DataMovement, pas un axiome externe. Les coûts translations/look-ups sont hypothétiques et l'absurdité est no_halving ; conversion paie les tenseurs locaux et la précision ; Main enchaîne no_cheap_data_movement, signed_predictor_bound, quantum_predictor_bound, guessing_is_hard, lookupParity_is_hard, superlinear_bound ; Language établit toutes grandes longueurs et appartenance à P via lookupParity_mem_P. Le langage particulier admet O(n log n) (context, note antérieure). Aucun audit global ou import de preuve externe.

Gajesh : nouvel essai du SHA 6cec711c03c2c0ed2acd857c193e5049b9487b74, GitHub 422 ; UUID 71949bec-ddc8-4933-96ca-42263a7ed15f et expressions zero remainder/lane projection sans source exacte retrouvée. Version distincte https://github.com/Gajesh2007/superlinear-circuit-bounds/tree/3380d1789ba4c56e32ae504e7971a57f5ae09e7e, README 9b2ca91d4ec74efc66a4fe7a991e123077b49a7a, LICENSE MIT copyright Gajesh Naik 2026 818ad99def63efcabb9afff9cb350baaffdddb6e, paper2 8cd70856eaa3c862761f09e7e311d5947043501d, relus de façon ciblée. Arbre 2 TeX/PDF et scripts Python, aucun Lean. Paper2 annonce L_joint dans P, n(log n)^sigma0 pour sigma0>0, CAR sur F2, lane packing, restauration par Element Distinctness hypothétiquement bon marché ; paper1 SPACE[O(n)]/ATIME[O(n)] avec bornes distinctes. Ni la borne n sqrt(log2 n)/5 ni les déclarations de la capture Valid ne sont validées. P subset NP subset PSPACE, une borne superlinéaire pour P ne sépare pas P/NP, NP non inclus dans P/poly suffirait (pas nécessairement réciproque).

Antériorité importante : Chandler, Sin, Xiang, The invariant factors of the incidence matrices of points and subspaces in PG(n,q) and AG(n,q), arXiv:math/0312506 (2003), Trans. AMS 2006, https://arxiv.org/abs/math/0312506 ; étude des formes normales de Smith des incidences affines générales. La partie (A) est une présentation élémentaire de ce problème d'incidence binaire, pas une revendication de nouveauté algébrique. Reed-Muller, poids minimal classique, voir aussi Optimal Testing of Reed-Muller Codes with an Online Adversary, CCC 2026 https://drops.dagstuhl.de/storage/00lipics/lipics-vol383-ccc2026/html/LIPIcs.CCC.2026.31/LIPIcs.CCC.2026.31.html. Recherche ECCC/arXiv/STOC/FOCS/CCC ciblée, non exhaustive ; STOC 2026 Lower Bounds against the Ideal Proof System in Finite Fields https://acm-stoc.org/stoc2026/toc.html concerne des fragments. Le présent invariant d'incidence n'est pas démontré invariant sous extensions arbitraires et ne s'applique pas à IPS/EF général. Razborov-Rudich ECCC TR94-010 https://eccc.weizmann.ac.il/report/1994/010/ ; Chen-Hu-Ren ITCS 2026 https://drops.dagstuhl.de/storage/00lipics/lipics-vol362-itcs2026/html/LIPIcs.ITCS.2026.37/LIPIcs.ITCS.2026.37.html ; relativisation Baker-Gill-Solovay, algébrisation Aaronson-Wigderson. Le lemme ne constitue pas un franchissement de ces barrières ; il ne donne pas de propriété large et constructive des tables de vérité ni de borne de circuits. Application au coût du sélecteur partagé d'originalité non établie. Aucun texte de preuve tiers copié.
