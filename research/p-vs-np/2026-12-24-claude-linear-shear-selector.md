# 24 décembre 2026 — Mélange linéaire des faisceaux : seuils entiers et binaires distincts

Statut : preuve écrite dans un modèle restreint, tests exacts exécutés, nouveauté bibliographique non établie, aucune compilation Lean. Pas de nouvelle borne de circuits ni de transfert IPS/EF. Note de recherche, distincte du catalogue certifié. Prose CC BY 4.0, code original Apache-2.0 selon LICENSING.md.

## 0. Audit cumulatif

Branche research/p-vs-np, tête initiale 1862d73f482afb931007ff468d7407cb840c35f5. Mission relue dans la consigne. Arborescence des 37 notes consultée ; README.fr et docs/complexity récupérés, notes permutation-only, independent-offset, crossing-height-energy, unequal-crossing-stage-audit, integral-degree-restoration et rank-branching relues de façon ciblée, pas de relecture exhaustive du journal. Les quatre sources Lean requises ont été récupérées intégralement : DirectionObstruction cd142f560d90b36500a2729513aeccdc863dcef1 ; AdaptiveBranchCounterexample 581edc2793977fddac45297f441c8e1f24930e99 ; TransferEncodingObstructions 187268314042a664080c447f4dc2a140f13afde6 ; SparseZeroCutoff c5e8b46b2417942218a5327c97db716f0b132544. Ce sont respectivement un contre-exemple à des tests comprimés, un contre-exemple de branche adaptative, deux annulations non préservées par encodage, et des identités de projections, pas des bornes générales. Commit cee50932184204f31f5347b1e4234f3611c56a98 accessible, note historique blob a14e31fd9d04e10d1fb39a9825cb126aa25f47f3 relue. LICENSING.md blob f7e12de5cbff0fe2367b155f0c740088349c221e.

Claude, source primaire : https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits ; version vérifiée à cette session, licences MIT ou CC0 1.0 selon README racine. README 05b347daf48fc3a6394ec1932773d22e338052c2 ; diagonal fe58bacea7d610b36c2717eeeaedc864ff636745 ; crossing c5ffc7df780c2f424207183c8bc5c569fd30a3c7 ; saving bc297a6f7408439b61a6318b90ee5e6b71c3c149 ; invariant 2cbc186cd6dad95a74692782b93436ea294cfcd1 ; halving 41ea3683479d840f6d52de5ef8d165841d006a5b ; conversion 89bd6ff5b882c7079ed35564f19dd0308d0e32d9 ; context 72df9d0602eeb72371a07f65afc913d5e46955af ; Main 27beba2cb492c7ade3aecbf3b598063ac65009b5 ; DataMovement 77648d81edb1bdabe6f4c1bf9123960d0dddffc2 ; Predictors b3baa77183f7866417de4e35420002ae51f16b71 ; Language d11ad80cc80abcf0b684f9e1ded4d5f83c77082b. Fichiers récupérés, lecture ciblée de définitions, coûts, lemme crossing et déclarations. PDF blob c9a23a3045a8b77f737150d491e11475c74202ab, page GitHub accessible mais fichier raw inaccessible au visualiseur ; pas d'inspection PDF. Lean README 871e9136583da02502c35cfccf1e78b5f660aeeb déclare Lean 4.34.1 et trois axiomes standards (propext, Classical.choice, Quot.sound). Aucune vérification transitive indépendante : command -v lean et lake n'ont rien renvoyé. Un article du 24 décembre https://news.sulat.com/2026/12/24/anthropic-crypto-notes/ rapporte une reconstruction de note 139, non répétée ici. La chaîne des déclarations va de no_cheap_data_movement à signed_predictor_bound, quantum_predictor_bound, guessing_is_hard, lookupParity_is_hard puis superlinear_bound. Invariant sum : taille de la description répétée, non temps d'évaluation de la somme. Saving : somme des carrés de charges, topologie et hauteurs entières ; conversion via look-ups ; halving dépend de coûts hypothétiques des déplacements. La borne annoncée pour un langage P est n(log n)^c pour tout n assez grand, base B2, c>0 non spécifié. context donne O(n log n) pour le langage particulier.

Gajesh : nouvel essai du SHA 6cec711c03c2c0ed2acd857c193e5049b9487b74, GitHub 422, UUID 71949bec-ddc8-4933-96ca-42263a7ed15f et expressions zero remainder/lane projection non retrouvés pour cette soumission. Source distincte accessible https://github.com/Gajesh2007/superlinear-circuit-bounds/tree/3380d1789ba4c56e32ae504e7971a57f5ae09e7e, licence MIT copyright Gajesh Naik 2026. README 9b2ca91d4ec74efc66a4fe7a991e123077b49a7a ; paper2 tex 8cd70856eaa3c862761f09e7e311d5947043501d, revendication L_joint dans P, n(log n)^sigma0 toutes grandes longueurs, réseau F2, CAR, restauration via Element Distinctness hypothétiquement bon marché, lanes. Aucun Lean identifié dans l'arbre consulté, scripts Python ne prouvent pas les théorèmes asymptotiques. La borne n sqrt(log2 n)/5 reste non validée. Ryan Williams https://people.csail.mit.edu/rrw/ai-findings.html distingue son résultat SPACE[O(n)]/ATIME[O(n)] de la borne Element Distinctness dans P. P ⊆ NP ⊆ PSPACE ; l'espace linéaire n'est pas assimilable à P. Une borne quasi linéaire pour un langage de P ne sépare pas P et NP ; NP non inclus dans P/poly serait suffisant mais pas nécessaire à P≠NP.

## 1. Difficulté unique : remplacer les permutations par des mélanges de valeurs

La note précédente établit une barrière pour les permutations de m mots de y bits : sans l'identité, impossible pour m <= 2^y. On change explicitement de modèle, autorisant un XOR de valeurs entre fils. Conjecture testée : il existe une annulation universelle entière de l'identité avec seulement O(y) fils (sans contrainte de géométrie), et cette annulation pourrait offrir une économie de sélecteurs en caractéristique 2. La première partie est vraie ; la seconde ne donne pas encore une économie d'énergie dans le réseau.

Posons y>=1, a,b>=1. Les mots sont les colonnes de X dans F2^{y x a} et Y dans F2^{y x b}. Pour A dans F2^{a x b}, T_A est la permutation des étiquettes (X,Y) -> (X,Y+XA). On étudie l'identité entière des opérateurs d'incidence (tenseurs ouverts) sum_A c(A) T_A=0, c(0)=1. Tous les A non nuls changent au moins une étiquette possible ; les opérateurs sont inversibles. La condition équivaut, pour chaque X et chaque Z, à sum_{A:XA=Z} c(A)=0, puisque les sorties en Y sont translatées par Y. Ce n'est pas une borne de rang statique du circuit : ce sont les annulations de classes de mélanges.

## 2. Théorème A : seuil exact sur Z

Il existe une relation si et seulement si a>y et b>y.

Nécessité, deux mécanismes. Si a<=y, choisir X injectif sur F2^a, alors tous XA sont distincts et tout coefficient doit être nul. Si b<=y, pour tout B de taille a x b, choisir X dont l'espace des lignes contient toutes les colonnes de B (possible puisque leur dimension <=b<=y). Ecrire B=X^t L avec L de taille y x b. Le caractère (-1)^{sum B_ij A_ij}=(-1)^{sum L_ij (XA)_ij} est constant sur les fibres. En sommant la relation par fibres, chaque coefficient de Fourier de c est nul. L'inversion de Walsh sur le groupe fini des matrices, en caractéristique zéro, implique c=0. L'inversion ne sera PAS utilisée en caractéristique 2.

Suffisance constructive : r=y+1, se restreindre à un bloc r x r de A (les autres coefficients nuls). Sur les matrices triangulaires supérieures U, prendre c(A)=(-1)^trace(A), zéro ailleurs. Pour tout X restreint à ses r colonnes, prendre v non nul dans ker X et j dernier indice non nul de v. Le déplacement A -> A+v e_j^t préserve U et XA, est une involution sans point fixe, et change la trace de 1. Les coefficients s'annulent deux à deux dans chaque fibre. Le coefficient de A=0 est 1. L'identité s'écrit donc -sum_{A dans U, A≠0} (-1)^trace(A) T_A. Support de 2^{r(r+1)/2}-1 termes. Seuil minimal 2(y+1) mots, contre 2^y+1 dans le modèle permutations seules. Attention : pour y=1 et y=2, ce nouveau seuil n'est pas inférieur à l'ancien ; comparaison asymptotique seulement.

## 3. Théorème B : coût entier et factorisation au seuil

Dans le cas a=b=r=y+1, toute relation entière c(0)=1 satisfait

    sum_A |c(A)| >= prod_{i=0}^{r-1}(1+2^i).

Preuve : pour une droite <v> non nulle, choisir X avec ker X=<v> ; chaque classe modulo L_v={v u^t: u dans F2^r} somme à zéro. Pour tout sous-espace non nul U de F2^r, l'espace L_U={A: im A⊆U} est union disjointe de classes modulo L_v, avec v non nul dans U. Ainsi sum_{A:im A⊆U} c(A)=0, et pour U=0 cette somme vaut 1. Ecrire w(U)=sum_{A:im A=U} c(A). Inversion de Möbius sur le treillis des sous-espaces donne w(U)=(-1)^d 2^{d(d-1)/2}, d=dim U. En effet, pour d>0 le q-binôme à q=2 donne sum_{i=0}^d [d i]_2 (-1)^i 2^{i(i-1)/2}=prod_{j=0}^{d-1}(1-2^j)=0. L'inégalité triangulaire puis le même q-binôme à signe positif donnent la borne. Pour le remplacement de l'identité, soustraire 1 de cette borne. Le logarithme du produit est r(r-1)/2+O(1) ; la construction triangulaire a logarithme r(r+1)/2. Le coût en nombre de termes unitaires signés est donc asymptotiquement 2^{r²/2+O(r)} au seuil. Ce n'est PAS une borne sur le support si des coefficients entiers de grande hauteur sont autorisés, ni sur un circuit de sélection factorisé.

Le témoin est factorisable : T_A T_B=T_{A+B}. Donc sum_{A dans U} (-1)^trace(A) T_A = prod_{i<=j}(I+(-1)^{[i=j]}T_{E_ij}) =0. Description de O(r²) facteurs, pas énumération exponentielle nécessaire. Cette factorisation élimine l'objection d'énumération mais ne prouve aucune réduction de la charge des fils : un choix par entrée triangulaire demande r(r+1)/2 bits, et évaluer XA sur y lignes coûte O(yr²) portes binaires par multiplication directe. La charge initiale des 2r mots est 2ry. Le sélecteur explicite n'est donc pas négligeable en ordre de grandeur.

## 4. Théorème C : caractéristique 2

Pour les opérateurs à coefficients F2, a=y+1,b=1 suffit. Prendre c(A)=1 pour les 2^{y+1} colonnes A. Chaque fibre non vide de X a cardinal pair ; donc la somme est nulle. Pour a<=y, l'injectivité précédente exclut toute relation (quel que soit b). Le seuil minimal dans ce modèle est y+2 mots. Au seuil a=y+1,b=1, toutes les relations sont multiples de celle-ci : pour chaque v≠0 choisir X de noyau <v>, d'où c(A)=c(A+v) pour chaque A. Une relation normalisée a donc exactement 2^{y+1}-1 termes de remplacement. Sélecteur de y+1 bits, à comparer à y(y+2) bits de données, mais évaluer le mélange nécessite O(y²) portes binaires par calcul direct.

L'obstruction de transfert est concrète : pour X de rang y, chaque fibre contient exactement deux A. La somme non signée vaut 2 sur chaque sortie accessible, non 0 comme entier. Le témoin F2 ne se relève donc pas tel quel au modèle dyadique entier de Claude. Il n'existe même aucune relation entière dans ces dimensions b=1<=y. Cela distingue les deux modèles plutôt que de les identifier.

## 5. Contrôles exacts exécutés

Python 3, seed 24122026. Pour r=2,3, énumération exhaustive des X (4 et 64) ; r=4, 256 matrices tirées. Toutes les matrices triangulaires A énumérées pour chaque X (8,64,1024). 324 vérifications d'annulation entière, 324 vérifications de parité du témoin F2, 324 contrôles de non-annulation entière de ce témoin, une vérification exhaustive des 16 vecteurs de coefficients F2 en dimension a=2. 973 assertions réussies. Les sorties Y sont traitées par translation, pas énumérées séparément.

```python
from collections import Counter
from itertools import product
from math import prod
import random
rng=random.Random(24122026)
def apply(X,A):
    return tuple(sum(((x&a).bit_count()%2)<<j
                     for j,a in enumerate(A)) for x in X)
checks=0
for r in (2,3,4):
    As=[(a,(-1)**sum((v>>j)&1 for j,v in enumerate(a)))
        for a in product(*(range(1<<(j+1)) for j in range(r)))]
    Xs=(list(product(range(1<<r),repeat=r-1)) if r<=3 else
        [tuple(rng.randrange(1<<r) for _ in range(r-1)) for _ in range(256)])
    for X in Xs:
        c=Counter()
        for A,s in As: c[apply(X,A)]+=s
        assert all(v==0 for v in c.values()); checks+=1
        d=Counter(tuple((x&a).bit_count()%2 for x in X) for a in range(1<<r))
        assert all(v%2==0 for v in d.values()); checks+=1
        assert all(v>0 for v in d.values()); checks+=1
    print(r,len(Xs),len(As),prod(1+(1<<i) for i in range(r)))
valid=[]
for mask in range(16):
    if all(((mask>>a)&1)==((mask>>(a^v))&1)
           for v in (1,2,3) for a in range(4)):
        valid.append(mask)
assert valid==[0,15]; checks+=1
print(checks)
```

## 6. Antériorités, portée, verrou exact

Les relations de Möbius des sous-espaces et la transformée de Walsh sont classiques. Il existe une antériorité proche et importante : E.V. Sotnikova, Minimum supports of eigenfunctions in bilinear forms graphs, Siberian Electronic Mathematical Reports 16 (2019), 501–515, DOI 10.33048/semi.2019.16.032, https://www.mathnet.ru/links/3465c4fa8b6037eaedbff8da04bcf9c7/semr1074.pdf . Sa littérature étudie les supports minimaux des fonctions propres sur les matrices ; nos coefficients entiers au seuil ont transformée de Fourier supportée sur les matrices inversibles, et le regroupement par rang est apparenté à la weight distribution bound. Ne pas revendiquer l'originalité de cette borne ou des identités classiques ; la traduction en tenseurs de mélange et la différence de seuil entre anneaux sont ici établies mais leur priorité n'est pas établie. Recherches ECCC/arXiv et sources de conférences sur circuit lower bounds, IPS, notamment Grochow–Pitassi https://arxiv.org/abs/1404.3820 et Forbes–Shpilka–Tzameret–Wigderson https://arxiv.org/abs/1606.05050 ; recherches STOC/FOCS/CCC non exhaustives. Barrières Baker–Gill–Solovay, Razborov–Rudich https://eccc.weizmann.ac.il/report/1994/010/ et Aaronson–Wigderson : pas de propriété naturelle de fonctions, pas de traitement de portes oracle, pas de séparation algébrisée ; aucune barrière franchie. IPS simule EF et une borne superpolynomiale IPS implique VP≠VNP ; ne pas assimiler VP≠VNP à P≠NP.

Le mélange conserve X et ne supprime pas automatiquement les fils Y : l'égalité de sortie Y'=Y+XA peut exiger autant de circulation que l'égalité originelle. Un réseau répétitif doit également partager les bits du sélecteur, respecter les décalages de sites, les normalisations, la charge quadratique et les contraintes de tameness. La construction est une identité ouverte, exacte sous toute contraction, mais ne donne pas un nouvel opérateur saving. Verrou restant : réaliser ces mélanges par gadgets locaux dont la somme des carrés des charges baisse d'un facteur constant en comptant les sélecteurs, sans augmenter le degré ni le coût de conversion. L'économie de sélecteur en F2 ne garantit pas la conservation dyadique. Pas de nouvelle borne quasi linéaire ou polynomiale, ni de transfert aux extensions arbitraires. Aucun code tiers copié.