# 24 décembre 2026 — Réécriture signée par permutations seules : seuil exact et explosion des sélecteurs

Statut : preuve mathématique écrite, contrôles entiers exécutés, originalité bibliographique non établie (mécanisme d'antisymétrisation classique), aucune compilation Lean. Pas de nouvelle borne de circuits, ni transfert IPS/EF. Note de recherche distincte du catalogue certifié.

## 0. Audit cumulatif

Mission relue dans la consigne. Tête initiale de research/p-vs-np : fd1ff2d569d9fa7b401a24946026b7d5e67a178f. Arborescence du journal (36 notes) recensée ; notes de fusion indépendante et de réhébergement direct relues dans leurs sections de preuve, restauration intégrale et rank-branching consultées, pas de relecture exhaustive des anciennes notes IPS. Les quatre sources Lean requises récupérées et relues : DirectionObstruction cd142f560d90b36500a2729513aeccdc863dcef1 ; AdaptiveBranchCounterexample 581edc2793977fddac45297f441c8e1f24930e99 ; TransferEncodingObstructions 187268314042a664080c447f4dc2a140f13afde6 ; SparseZeroCutoff c5e8b46b2417942218a5327c97db716f0b132544. README Complexity et LICENSING.md relus. Commit cee50932184204f31f5347b1e4234f3611c56a98 accessible, note rank-branching récupérée à cette version. Licences des nouveaux textes/code selon LICENSING.md : CC BY 4.0 / Apache-2.0.

Claude : https://github.com/anthropics/crypto-notes/tree/main/notes/000139-p-needs-superlinear-circuits ; arborescence racine observée a9d52cd52f439085d5bcb306a8c318cd258878e9 (arbre récursif incomplet), fichiers récupérés sur main, versions identifiées par blobs. README 05b347daf48fc3a6394ec1932773d22e338052c2 ; diagonal fe58bacea7d610b36c2717eeeaedc864ff636745 ; crossing c5ffc7df780c2f424207183c8bc5c569fd30a3c7 ; saving bc297a6f7408439b61a6318b90ee5e6b71c3c149 ; invariant 2cbc186cd6dad95a74692782b93436ea294cfcd1 ; halving 41ea3683479d840f6d52de5ef8d165841d006a5b ; conversion 89bd6ff5b882c7079ed35564f19dd0308d0e32d9 ; context 72df9d0602eeb72371a07f65afc913d5e46955af. Tous récupérés, lecture ciblée de diagonal, networks et saving (lemme de croisement, proposition d'économie). Main 27beba2cb492c7ade3aecbf3b598063ac65009b5, DataMovement 77648d81edb1bdabe6f4c1bf9123960d0dddffc2, Predictors b3baa77183f7866417de4e35420002ae51f16b71, Language d11ad80cc80abcf0b684f9e1ded4d5f83c77082b récupérés et chaîne des théorèmes examinée. Licences MIT ou CC0 1.0 selon README racine ; aucun texte de preuve tiers reproduit. PDF c9a23a3045a8b77f737150d491e11475c74202ab : page GitHub accessible (947 KB), visualisation et raw inaccessibles, curl échoue à la résolution DNS. Pas d'inspection des pages. Lean 4.34.1 annoncé, README déclare seulement propext, Classical.choice, Quot.sound ; command -v lean et lake ne renvoient rien, aucune recompilation ni audit transitif. Le théorème principal porte sur un langage de P, toutes grandes longueurs, circuits B2 ; le tri sur une infinité de longueurs. DataMovement sépare le cas d'existence d'une Stage et sa négation, et ne donne pas d'exposant explicite. Le coût intermédiaire est l'énergie, somme des carrés des charges, pas la taille finale ; la conversion par look-ups reste indispensable. context donne O(n log n) pour le langage particulier.

Gajesh : recherche web renouvelée de l'UUID et des termes zero remainder/lane projection ; pas de source exacte retrouvée. SHA 6cec711c03c2c0ed2acd857c193e5049b9487b74 dans Gajesh2007/superlinear-circuit-bounds : API 422. Source apparentée https://github.com/Gajesh2007/superlinear-circuit-bounds/tree/3380d1789ba4c56e32ae504e7971a57f5ae09e7e, paper2_elementary_p_lower_bound.tex blob 8cd70856eaa3c862761f09e7e311d5947043501d, daté du 15 décembre, MIT blob 818ad99def63efcabb9afff9cb350baaffdddb6e. L'abstract revendique n(log_2 n)^sigma_0, sigma_0>0, toutes grandes longueurs, pour L_joint dans P et B2 ; le texte décrit CAR sur F2, arbres adaptatifs, restauration et lanes K=4d². Pas les expressions littérales demandées ni la borne n sqrt(log_2 n)/5 dans ce TeX (recherche textuelle, pas certification). Aucun Lean dans cet arbre, seulement des scripts Python ; non exécutés ici. Ne pas assimiler cette version à la soumission 71949bec-ddc8-4933-96ca-42263a7ed15f ni sa revendication à une preuve auditée. P inclus dans NP et P/poly ; NP non inclus dans P/poly impliquerait P≠NP, mais une borne quasi linéaire en P est compatible avec P=NP.

## 1. Verrou : recâbler algébriquement les faisceaux inactifs sans créer de nouveaux tenseurs

Les deux notes précédentes excluent certains merges topologiques, pas les identités signées. Tentative distincte : remplacer un lot de m fils de même largeur y, alphabet q=2^y, par une somme signée de permutations des extrémités, laissant peu de fils originaux dans chaque terme. On autorise n'importe quel coefficient constant dans un anneau commutatif unitaire non nul R. On demande une identité de tenseurs ouverts valable pour tous les labels aux 2m ports ; elle peut donc être insérée sous n'importe quelle contraction extérieure. Aucune hypothèse de rang ou sur les tenseurs environnants. Modèle strictement limité aux permutations du lot, sans fractionnement des bits, sans nouveaux tenseurs et sans coefficient dépendant des labels.

Soit P_pi(a,b) = produit_i [b_i = a_{pi(i)}], pour pi permutation de [m]. Cherchons une identité P_id = somme_pi c_pi P_pi, avec au plus r points fixes pour chaque coefficient non nul. Les points fixes sont exactement les fils originaux conservés. Une constante globale non nulle lambda devant P_id au lieu de 1 ne change pas les minorations ; l'existence constructive ci-dessous est pour lambda=1.

## 2. Deux tentatives et théorème de seuil

Tentative A : utiliser les annulations déterminantales pour supprimer les permutations qui fixent trop de fils. Cela fonctionne exactement si l'alphabet est plus petit que le lot. Tentative B : répartir les choix sur plusieurs branches ou corréler les sélecteurs de plusieurs lots pour diminuer leur nombre. À la frontière m=q+1, la seconde tentative échoue même avec des coefficients arbitraires.

Théorème (q>=2).
(A) Si m<=q, P_id ne peut être exprimé sans P_id.
(B) Si m>=q+1, P_id est une combinaison entière de permutations ayant au plus q-1 points fixes, sans dénominateurs. Ce seuil est optimal.
(C) Pour q-1<=r<=m, toute identité avec au plus r points fixes par permutation requiert B>=binom(m,q-1)/binom(r,q-1) permutations de coefficient non nul.
(D) Au seuil m=q+1, une identité sans P_id est unique : c_pi=-sgn(pi) pour toute pi≠id. Elle requiert exactement m!-1 termes distincts, même sur F2 ou Z/(2^h). Le résultat vaut pour un scalaire lambda≠0 en remplaçant c_pi par -lambda sgn(pi).
(E) Pour k lots disjoints de taille m=q+1, si chaque branche recâble chacun des lots par une permutation autre que l'identité, même un sélecteur commun et des coefficients corrélés exigent (m!-1)^k termes distincts pour représenter le tenseur d'identité produit.

Preuve A : choisir a injectif et b=a. Seul P_id vaut 1.

Preuve C et nécessité de B : pour chaque sous-ensemble A de q-1 positions, choisir a avec une couleur différente, apparaissant une seule fois, à chacune de ces positions, et une dernière couleur partout ailleurs. À b=a, les permutations de contribution non nulle doivent fixer chaque position de A. La somme doit valoir 1 (ou lambda non nul), donc au moins une permutation du support fixe A point par point. Une permutation qui fixe au plus r positions couvre au plus binom(r,q-1) ensembles A. Comptage. En particulier r<q-1 est impossible. Ce test n'emploie aucune hypothèse sur le signe des coefficients.

Preuve constructive B : pour toute permutation p et un sous-ensemble S de q+1 positions, somme_{t in Sym(S)} sgn(t) P_{p∘t}=0. En effet, pour toute entrée a, les q+1 valeurs a_{p(i)}, i dans S, contiennent une répétition ; appariement des permutations par une transposition des deux valeurs identiques, qui change le signe sans modifier le tenseur. Cela reste valide en caractéristique 2. On en isole P_p avec des coefficients entiers. Si p fixe plus de q positions, choisir S parmi q+1 positions fixes. Toute permutation t≠id fait perdre au moins un point fixe, sans en créer. Si p fixe exactement q positions, choisir S comme ces q positions et une position j non fixe (elle existe car m>=q+1). Alors p(j) n'est pas dans S, car p bijective et les autres positions de S sont fixes. Pour t≠id, tout point fixe de p déplacé par t devient non fixe ; j ne devient pas fixe, puisque p(S) ne contient pas j. Tout t non trivial déplace au moins un des q points fixes. Dans les deux cas, le nombre de points fixes décroît strictement. Récursion finie, fusion des coefficients identiques et suppression des coefficients nuls. Cela établit l'existence sans division ; aucune borne favorable sur la taille des coefficients n'est supposée.

Preuve D : considérons une relation somme_pi a_pi P_pi=0. Pour chaque transposition s des positions d'entrée, choisir un mot a de longueur m=q+1 avec exactement une paire de positions égales, précisément celles de s, et toutes les autres valeurs distinctes. Les fibres de pi -> (a_{pi(i)})_i sont les paires {pi,s∘pi}. Pour tout pi, la relation évaluée à b=(a_{pi(i)}) impose a_pi+a_{s∘pi}=0. Les transpositions engendrent le groupe : a_pi=sgn(pi) a_id. Réciproquement l'antisymétrisation précédente donne cette relation. Pour une représentation de lambda P_id sans identité, a_id=-lambda et donc tous les autres coefficients valent -lambda sgn(pi), non nuls. Ceci donne l'unicité sur n'importe quel anneau, sans division ni hypothèse de corps.

Preuve E : les P_pi pour pi≠id sont indépendants sur R d'après D (une relation avec coefficient d'identité nul a tous ses coefficients nuls). Les produits de ces tenseurs sur k lots sont aussi indépendants : fixer les entrées/sorties des autres lots, appliquer l'indépendance du premier, puis recommencer sur les lots restants. L'expansion produit des identités uniques de D fournit exactement (m!-1)^k coefficients ±1. Par indépendance, toute expansion dans cette même famille est celle-ci.

## 3. Coût et portée dans les réseaux répétitifs

Pour des fils épais, q=2^y. Si le nombre de fils candidats m est polynomial en D tandis que y est grand, et m<=2^y, aucune réécriture universelle par permutations du lot ne supprime le terme original. Si m=2^y+1, le sélecteur explicite à longueur fixe nécessite au moins ceil(log_2(m!-1))=Theta(m log m)=Theta(y 2^y) bits, du même ordre que la charge totale my du lot. En particulier la représentation en un nombre constant de branches indépendamment de y est impossible à ce seuil. Pour k lots, un sélecteur global explicite exige au moins k log_2(m!-1) bits. Ce n'est pas une borne sur les portes pour calculer succinctement les coefficients, ni sur les bits de chaque fil : les sélecteurs locaux peuvent être factorisés et ne doivent pas nécessairement être transmis partout. Pas de conclusion sur le coût en énergie d'une architecture qui n'énumère pas ces branches.

L'obstruction concerne la conservation exacte comme tenseur ouvert, et donc est robuste aux contractions arbitraires. Elle ne s'applique pas aux vrais gadgets de Claude : ils modifient les tenseurs, autorisent des regroupements de ports et un fractionnement de la charge, et utilisent des facteurs dyadiques. Elle ne couvre pas non plus une réécriture adaptée aux tenseurs réels et aux données, une identité seulement modulo 1 après normalisation, ni les extensions arbitraires IPS/EF. En particulier découper les mots en bits et appliquer B à des triples binaires échappe à A, mais laisse des choix par coordonnées et n'a pas de garantie de maîtrise du degré. La conjecture forte d'une économie uniforme des faisceaux inactifs avec un nombre borné de branches de permutations seules est réfutée ; le verrou restant est une réécriture qui mélange effectivement les labels (pas seulement les extrémités), tout en contrôlant le coût des sélecteurs et des nouveaux tenseurs. Aucun gain net de la halving n'est démontré.

## 4. Contrôles exacts exécutés

Python 3, entiers exacts, pas de flottants. 2267 assertions comptabilisées sur huit couples (m,q), en plus des assertions de décroissance dans la récursion. Les tailles observées sont (3,2):5 ; (4,3):23 ; (5,4):119 ; (4,2):12 ; (5,2):25 ; (5,3):93 ; (6,2):52 ; (6,3):300. Coefficients maximum en valeur absolue respectivement 1,1,1,2,1,3,2,2. Pour deux et trois lots binaires de trois fils, 64 et 512 entrées exhaustives additionnelles, 25 et 125 branches, toutes correctes. Total comptabilisé 2843 assertions. Ces contrôles valident les exemples et l'expansion, non l'optimalité asymptotique par eux-mêmes.

Script reproductible (Apache-2.0) :

    from itertools import permutations, product, combinations
    from collections import Counter
    from functools import lru_cache
    from math import factorial, comb
    def sign(p):
        return (-1)**sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))
    checks=0
    for m,q in [(3,2),(4,3),(5,4),(4,2),(5,2),(5,3),(6,2),(6,3)]:
        I=tuple(range(m))
        @lru_cache(None)
        def expand(p):
            fixed=[i for i in I if p[i]==i]
            if len(fixed)<=q-1:return {p:1}
            S=fixed[:q+1] if len(fixed)>q else fixed+[next(i for i in I if p[i]!=i)]
            out=Counter()
            for s in permutations(range(q+1)):
                if s==tuple(range(q+1)):continue
                pp=list(p)
                for i,j in enumerate(s): pp[S[i]]=p[S[j]]
                assert sum(i==j for i,j in enumerate(pp))<len(fixed)
                for t,c in expand(tuple(pp)).items():out[t]-=sign(s)*c
            return {p:c for p,c in out.items() if c}
        E=expand(I)
        for x in product(range(q),repeat=m):
            out=Counter()
            for p,c in E.items():out[tuple(x[i] for i in p)]+=c
            assert {z:c for z,c in out.items() if c}=={x:1};checks+=1
        for A in combinations(I,q-1):
            assert any(all(p[i]==i for i in A) for p in E);checks+=1
        assert len(E)>=comb(m,q-1);checks+=1
        if m==q+1:
            assert len(E)==factorial(m)-1 and all(c==-sign(p) for p,c in E.items());checks+=1
        print(m,q,len(E),max(abs(c) for c in E.values()))
    print('checks',checks)
    P=[p for p in permutations(range(3)) if p!=(0,1,2)]
    for k in (2,3):
        c=0
        for x in product(range(2),repeat=3*k):
            out=Counter()
            for ps in product(P,repeat=k):
                z=tuple(x[3*j+i] for j,p in enumerate(ps) for i in p)
                a=1
                for p in ps:a*=-sign(p)
                out[z]+=a
            assert {z:v for z,v in out.items() if v}=={x:1};c+=1
        print('k',k,'branches',len(P)**k,'inputs',c)

## 5. Antériorités et barrières

L'antisymétrisation est classique (dualité Schur–Weyl, relation déterminantale). Voir Benson–Doty, Schur-Weyl duality over finite fields, https://arxiv.org/abs/0805.1235 (2008). La preuve de D est la relation de noyau à la première dimension déficiente ; ne pas revendiquer l'originalité de ce fait classique. L'application quantitative au nombre de sélecteurs de recâblage et la récursion B sont ici des déductions écrites ; priorité scientifique non établie. La recherche ECCC/arXiv et requêtes STOC/FOCS/CCC n'a pas établi d'antériorité exacte de cette formulation, ni exclu qu'elle existe. Les relations plus générales utilisées par Claude sont discutées dans saving.tex (Hrubes, autres identités de partition). Recherche également https://eccc.weizmann.ac.il/report/2026/277/ (Meta-Mathematics of Algebraic Complexity) et https://acm-stoc.org/stoc2026/toc.html (Lower Bounds against the Ideal Proof System in Finite Fields, fragments seulement). Les barrières de Baker–Gill–Solovay, Razborov–Rudich https://eccc.weizmann.ac.il/report/1994/010/ et Aaronson–Wigderson https://eccc.weizmann.ac.il/eccc-reports/2008/TR08-005/ restent pertinentes ; aucune séparation de classes ni démonstration de non-relativisation/non-algébrisation n'est obtenue dans ce modèle. La preuve ne construit pas de propriété large et constructive séparant les circuits généraux ; cela n'établit pas le franchissement de la barrière naturelle. Aucune validation indépendante de la soumission Gajesh, ni preuve Lean nouvelle, ni modification du catalogue.
