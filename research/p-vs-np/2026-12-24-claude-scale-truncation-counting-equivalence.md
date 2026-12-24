# 24 décembre 2026 — Troncature uniforme des échelles : équivalence avec une inclusion de classes de comptage

Statut : preuve mathématique écrite, non vérifiée par Lean ; tests exacts exécutés ; nouveauté bibliographique non établie. Prose originale CC BY 4.0, code original Apache-2.0 selon LICENSING.md. Note de recherche hors catalogue formel, aucune borne inférieure générale nouvelle.

## Difficulté unique

La note coherent-period-adic-diagonal (aefc8d70ba98facb8e728113f00677454c539ee4) contrôle les échelles jusqu'à h, mais conversion.tex peut créer de grands exposants. Peut-on remplacer la queue, même par une liste de sommes de taille polynomiale et non par de véritables demi-tailles, tout en préservant la valeur modulo 1 à erreur constante ? Le résultat ci-dessous caractérise exactement une version UNIFORME et volontairement généreuse du problème. Ce n'est pas une obstruction inconditionnelle au lemme non uniforme de Claude.

## Modèle et théorème

Utiliser la définition invariant sum de Claude, invariant.tex, blob 2cbc186cd6dad95a74692782b93436ea294cfcd1 : G=F2^K, injection beta vers F2^{k*}, d lignes d'entrée, nu bits de témoin par site, facteur booléen signé sigma dans {-1,0,1}, et w bits d'échelle. cnt_L(x,tau) est la somme sur y du produit des facteurs translatés ; val_L(x)=sum_{1<=tau<2^w} 2^(-tau) cnt_L(x,tau).

Mesurer une taille explicite N qui inclut la description binaire, 2^K, 2^{k*}, d 2^{k*}, w, le nombre total de bits témoins M=nu 2^K, les portes et les arguments déployés sur tous les sites. On peut prendre leur somme ; l'encodage déployé avec des adresses en binaire est polynomial en N. Un compilateur uniforme travaille en temps polynomial en N, reçoit la somme et ses dimensions (PAS la valeur de x), renvoie une liste de sommes invariantes sur le même espace d'entrées, dont le nombre et la taille explicite TOTALE sont polynomiaux en N. Il peut changer le groupe des sites et le nombre de variables ; aucun budget de réduction d'énergie, de rho ou de demi-taille n'est imposé. On suppose w>=2 pour la classe source. La distance d_Z(a,b)=min_{m entier}|a-b-m|.

Propriété T_log : il existe un tel compilateur, une constante C, un epsilon fixe <1/4, et toutes les pièces ont support en échelles 1<=tau<=C log2(N+2), avec pour TOUT x
    d_Z(val_L(x), sum_i val_Li(x)) <= epsilon.
Propriété T_2 : même définition avec support {1,2} et epsilon=3/16.

Théorème (preuve écrite) :
    T_2 <=> T_log <=> PP subset ⊕P <=> P^{#P}=⊕P.
Ici ⊕P est la classe des langages reconnaissables par la parité du nombre de témoins d'un prédicat polynomial, PP la classe de majorité. La direction nécessaire vaut déjà sur des entrées constantes, des facteurs sans signes négatifs et une seule échelle active, même si les témoins non nuls ont stabilisateur trivial. La direction suffisante autorise des facteurs lisant TOUTE l'entrée, sans aucune prétention de compacité locale. L'équivalence ne tranche pas l'inclusion PP subset ⊕P. Ne pas la remplacer par PP=⊕P : l'inclusion inverse directe n'est pas établie ici.

## Preuve A : une approximation de faible précision donne tous les bits de #SAT

Soit F un circuit booléen sur m bits, A=#SAT(F) dans [0,2^m]. Choisir K=max(1,ceil(log2(m+1))) et G=F2^K, d=1, beta identité. Construire, pour chaque j=1,...,m+1, une somme V_j ignorant x, dont les témoins sont un bit marqueur et m bits de données par site. Le facteur commun vérifie : exactement un marqueur sur G (lecture de tous les marqueurs), les données du site sont nulles si non marqué, satisfont F si marqué, et tau=K+j. Le facteur vaut 0 ou 1. Il a taille polynomiale en la longueur de F et 2^K ; w peut être choisi >=2 et assez grand pour représenter K+m+1. Il y a exactement 2^K A témoins, tous à stabilisateur trivial car ils ont exactement un marqueur. D'où
    val_Vj(x)=A/2^j.
La taille explicite de chaque V_j est polynomiale en la taille de F, y compris les lectures globales répliquées. x peut être fixé au tableau nul.

Appliquer T_log séparément aux m+1 sommes. Il reste à évaluer, modulo 1, leurs sorties à petite précision. Pour chaque pièce et échelle tau, les deux comptages B_+, B_- de témoins de produit signé +1 et -1 sont des fonctions #P sur la description déployée et x : un vérificateur lit tous les bits du témoin et évalue tous les facteurs. Pour obtenir B mod 2^h, h=O(log N), calculer chacun de ses bits i<h par une requête à ⊕P :
    bit_i(B) = binom(B,2^i) mod 2.
C'est Lucas modulo 2, ou le coefficient de X^(2^i) dans (1+X)^B sur F2 par Frobenius. Le vérificateur de cette requête devine 2^i témoins acceptants distincts en ordre lexicographique strict. Chaque sous-ensemble a exactement une représentation, sans facteur (2^i)!. Le temps est polynomial car 2^i est polynomial en N. Aucune hypothèse de signe ni de périodicité sur les pièces n'est nécessaire. Calculer B_+-B_- modulo 2^h, puis la somme de toutes les fractions modulo 1 sur le dénominateur commun 2^h. On obtient exactement un résidu R_j à distance circulaire <=epsilon de A/2^j. Toutes les requêtes à ⊕P peuvent être préparées sans consulter les réponses.

Décoder A par les bits de poids croissant, et non par un arrondi du quotient isolé. Si b=A mod 2^(j-1) a déjà été récupéré, les deux seules possibilités pour A/2^j modulo 1 sont b/2^j et b/2^j+1/2. Elles sont antipodales. Le résidu R_j est strictement plus proche de la bonne (epsilon<1/4), même au passage par zéro. Déterminer le bit j-1 puis mettre b à jour. Pour j=m+1 on obtient A exactement, y compris A=2^m. Ceci donne #SAT dans FP à requêtes non adaptatives polynomiales à ⊕P ; en particulier PP subset P^{⊕P}=⊕P. La dernière égalité est la faible complexité propre (self-lowness) classique de ⊕P : pour une computation déterministe avec oracle parité, deviner sa suite de réponses et un témoin de parité pour chaque réponse. Pour une réponse 0, utiliser le compte de témoins +1 (ajouter une branche unique). La parité du produit des comptes vaut 1 exactement pour le vrai transcript. Sommer sur les transcripts acceptants donne la bonne parité, avec une longueur polynomiale. Par seuils de comptage et recherche dichotomique, P^{PP}=P^{#P}. Ainsi PP subset ⊕P implique P^{#P} subset P^{⊕P}=⊕P, et l'inclusion inverse ⊕P subset P^{#P} est immédiate. Réciproquement PP subset P^{#P}. Par Toda, PH subset ⊕P dans ce cas hypothétique. Ce n'est ni P=NP ni une séparation connue.

## Preuve B : la réciproque, avec seulement deux échelles

Supposer PP subset ⊕P, donc P^{#P}=⊕P. Pour une somme source quelconque, d'abord réduire analytiquement les échelles en conservant une précision constante. Poser T=M+w+5. Comme |cnt_L(x,tau)|<=2^M et il y a moins de 2^w échelles, la queue tau>T a valeur absolue <=2^(M+w-T)<=1/32. Calculer les comptes signés pour 1<=tau<=min(T,2^w-1) par des requêtes #P, comme dans A. Ce nombre et la taille des numérateurs et dénominateurs sont polynomiaux en N ; ne jamais déployer toutes les 2^w échelles. Soit U la somme tronquée exacte. Choisir z dans {0,1,2,3} minimisant d_Z(U,z/4), avec règle de départage déterministe. Alors d_Z(val_L(x),z/4)<=1/32+1/8=5/32<3/16. Les deux bits de z sont des langages de P^{#P} sur l'encodage explicite (L,x), donc de ⊕P par hypothèse. Il existe deux vérificateurs uniformes fixes H et B dont les comptes a,b ont pour parités respectivement le bit fort et faible de z. On spécialise leurs circuits à la description déployée de L, avec les bits de x et de témoins comme variables ; la simulation standard d'une machine polynomiale donne des circuits de taille polynomiale en N, constructibles uniformément. Ceci est une implication existentielle sous l'hypothèse de classes, pas un compilateur concret inconditionnel.

Problème : imposer que les sites utilisent le même témoin alors que leurs entrées sont translatées. Solution : canonicaliser x sous les translations de l'image de beta. La valeur de L (et chaque coefficient) est invariante sous cette action, par changement de variable y. Le minimum lexicographique des tableaux x translatés par beta G est donc une entrée équivalente, calculable en temps et portes polynomiaux en N (énumérer 2^K tableaux de longueur d2^{k*}). Chaque site lit le tableau complet à ses offsets et calcule ce même minimum. Pas de choix d'une origine canonique : uniquement le tableau canonique, qui est unique même en présence de stabilisateurs. Cette étape utilise beaucoup de lectures, raison pour laquelle elle ne satisfait pas le budget de Claude.

Construire une somme sur le groupe et beta d'origine. Les bits de témoin sont forcés égaux entre voisins selon tous les générateurs de G (G trivial : pas de contrainte). Ceci garantit exactement une famille globale pour chaque chaîne de témoin, par connexité. A tau=1, faire passer le vérificateur H une fois ; à tau=2, faire passer deux copies indépendantes du vérificateur B. Fixer à zéro tous les bits non utilisés de chaque branche, et rejeter les autres tau. Les facteurs sont 0 ou 1. Les comptes globaux sont exactement a et b², pas a^(2^K) ni b^(2^K), grâce à la cohérence. La valeur est
    a/2+b²/4 = (2(a mod 2)+(b mod 2))/4 modulo 1,
car b² mod 4=b mod 2. C'est z/4 modulo 1. Le nombre de portes, d'arguments d'entrée, de variables et d'arguments de témoins total reste polynomial en N ; égalités avec K voisins, copies déployées des deux vérificateurs et canonicalisation sont explicitement payées. Donc T_2. La direction T_2=>T_log est immédiate. QED écrit.

## Tentatives non équivalentes et limites

- Supprimer les échelles élevées sans modifier les compteurs : les témoins libres de A donnent une valeur non nulle à tau=K+j. Ce n'est pas une simple erreur d'arrondi.
- Remplacer la queue par des comptes à petite précision en utilisant la liberté de changer complètement les facteurs et d'en créer plusieurs : la preuve A montre que même cette version généreuse exige une inclusion ouverte de classes. La difficulté est la conversion des bits élevés du comptage en parité, pas une borne statique de rang ou de degré.
- Evaluer la queue par oracle et reconstruire des sommes à témoins cohérents : la preuve B donne la réciproque au prix d'un coût polynomial explicite et d'un grand rho. Une construction locale ayant un coût O(s) et réduisant effectivement l'énergie serait bien plus forte et n'est pas obtenue.
- Un compilateur NON uniforme (existence de pièces) peut choisir des constantes pour les instances ignorant x. Le résultat ne réfute donc pas le Halving de Claude, qui exige une existence, ni une réécriture spécialisée de ses sorties de conversion. Il ne prouve aucune borne de portes pour P. Dans la diagonalisation, r=O(log n) mais log N=Theta(n) pour les tailles principales ; T_log est même plus généreux. Le verrou est de contrôler les exposants pour les réseaux NORMALISÉS réellement atteints par saving/halving/conversion, sans fournir un évaluateur universel de comptage. Le coût de canonicalisation ne doit surtout pas être omis.
- Aucune conclusion pour IPS général ou Extended Frege : une approximation modulo Z sur les tableaux booléens ne fournit pas une identité polynomiale sous extensions arbitraires. Les résultats IPS superpolynomiaux généraux ont d'autres conséquences (VNP != VP), et on ne peut remplacer les certificats par un oracle de parité.

## Tests exacts réellement exécutés (Python 3)

Les tests suivants vérifient les petits comptes marqueurs, le décodage circulaire contre TOUS les résidus permis, Lucas, l'amplification modulo 4, la borne de queue et la canonicalisation sur petits tableaux. Ils ne testent ni l'inclusion ouverte ni l'existence des vérificateurs sous hypothèse. Aucun échec. Aucun Lean exécuté.

```python
from fractions import Fraction as Q
from itertools import product
from math import comb
import random

checks=cases=0
for m in range(9):
 for A in range((1<<m)+1):
  for h in range(2,7):
   b=0
   for j in range(1,m+2):
    L=1<<max(j,h); t=(A*(L>>j))%L
    centers=[(b*(L>>j)+k*(L//2))%L for k in (0,1)]
    def dist(x,y):
     d=(x-y)%L;return min(d,L-d)
    possible=[z*(L>>h) for z in range(1<<h)
              if 16*dist(z*(L>>h),t)<=3*L]
    assert possible
    for z in possible:
     dd=[dist(z,c) for c in centers]
     assert dd[0]!=dd[1] and (dd[1]<dd[0])==((A>>(j-1))&1)
     checks+=1
    b|=((A>>(j-1))&1)<<(j-1)
   assert b==A;cases+=1
print(cases,checks) # 2600 201720

marker_cases=arrays=0
for K in (1,2):
 G=1<<K
 for truth in range(16):
  count=0
  for a in product(range(8),repeat=G):
   marks=sum(v>>2 for v in a)
   valid=all(marks==1 and ((truth>>(v&3))&1 if v>>2 else (v&3)==0) for v in a)
   count+=valid;arrays+=1
  assert count==G*truth.bit_count();marker_cases+=1
print(marker_cases,arrays) # 32 66560
lucas=0
for a in range(513):
 for i in range(10):
  assert (comb(a,1<<i)&1)==((a>>i)&1);lucas+=1
for a,b in product(range(65),repeat=2):
 assert (2*a+b*b)%4==2*(a%2)+(b%2)
print(lucas,65**2) # 5130 4225

r=random.Random(24121629)
def dist(a,b):
 d=(a-b)%1;return min(d,1-d)
checks=0
for M,w in product(range(1,7),range(2,8)):
 for _ in range(50):
  c=[0]+[r.randint(-(1<<M),1<<M) for j in range(1,1<<w)]
  T=M+w+5
  v=sum((Q(a,1<<j) for j,a in enumerate(c) if j),Q(0))
  u=sum((Q(c[j],1<<j) for j in range(1,min(T+1,len(c)))),Q(0))
  z=min(range(4),key=lambda z:dist(u,Q(z,4)))
  assert abs(v-u)<=Q(1,32) and dist(v,Q(z,4))<=Q(5,32)
  checks+=1
print(checks) # 1800
canon=0
for K in (1,2,3):
 G=1<<K
 for x in product((0,1),repeat=G):
  for k in range(K+1):
   H=range(1<<k)
   def C(x):return min(tuple(x[a^b] for a in range(G)) for b in H)
   for b in H:
    assert C(x)==C(tuple(x[a^b] for a in range(G)));canon+=1
print(canon) # 3964
```

## Audit cumulatif, provenance, antériorités

Branche research/p-vs-np : tête aefc8d70ba98facb8e728113f00677454c539ee4 contrôlée avant écriture. Mission relue dans la conversation ; README français, README anglais, docs/complexity.md, LICENSING.md et index du journal consultés ; dernière note coherent-period-adic-diagonal relue intégralement, dynamic-period-diagonal-barrier relue partiellement ; journal non relu exhaustivement (pas de MISSION/JOURNAL autonome visible dans ce répertoire). Les quatre Lean personnels relus intégralement, blobs DirectionObstruction cd142f560d90b36500a2729513aeccdc863dcef1, AdaptiveBranchCounterexample 581edc2793977fddac45297f441c8e1f24930e99, TransferEncodingObstructions 187268314042a664080c447f4dc2a140f13afde6, SparseZeroCutoff c5e8b46b2417942218a5327c97db716f0b132544. Le commit historique cee50932184204f31f5347b1e4234f3611c56a98 et son patch ont été récupérés ; relu le mécanisme de branchement adaptatif réel, sans en déduire une borne IPS générale. Aucun changement de preuve Lean.

Claude : https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits, licence MIT ou CC0 1.0, tiers exclus, vérifiée dans README du dépôt. Sept TeX récupérés à cette révision : diagonal fe58bacea7d610b36c2717eeeaedc864ff636745 (relu), crossing c5ffc7df780c2f424207183c8bc5c569fd30a3c7 (ciblé), saving bc297a6f7408439b61a6318b90ee5e6b71c3c149 (ciblé), invariant 2cbc186cd6dad95a74692782b93436ea294cfcd1 (définition et lemme de cohérence), halving 41ea3683479d840f6d52de5ef8d165841d006a5b (ciblé), conversion 89bd6ff5b882c7079ed35564f19dd0308d0e32d9 (relu, en particulier étapes 1 et 6), context 72df9d0602eeb72371a07f65afc913d5e46955af (relu). Conversion utilise tau'=ex+e2^k, et son hypothèse Long scale n'impose pas de petite échelle. Le terme rejeté lorsque tau' >= 2^w est traité par une borne absolue globale, non par parité. Halving est une propriété existentielle avec budget local et rho, non une transformation polynomiale uniforme en description explicite. Context donne une borne supérieure O(N log N) pour le langage dur de Claude, donc même une amélioration des croisements ne suffit pas à en faire une borne N^(1+epsilon).

Modules Claude récupérés : Main 27beba2cb492c7ade3aecbf3b598063ac65009b5, DataMovement 77648d81edb1bdabe6f4c1bf9123960d0dddffc2, Predictors b3baa77183f7866417de4e35420002ae51f16b71, Language d11ad80cc80abcf0b684f9e1ded4d5f83c77082b. Main, DataMovement et Language relus intégralement, Predictors ciblé. DataMovement fait une disjonction sur l'existence de Stage ; Main compose les implications et Language appelle lookupParity_mem_P puis amortit sur des listes. Aucun nouvel axiome explicite constaté dans ces quatre fichiers (ce n'est pas un audit transitif). Lean, Lake, Elan absents au contrôle command -v ; aucune compilation propre. PDF blob c9a23a3045a8b77f737150d491e11475c74202ab, 969230 octets, lien raw refusé par visualiseur ; pas de page analysée. Un compte rendu externe daté du 24 décembre affirme avoir recompilé la note 139 : https://news.sulat.com/2026/12/24/anthropic-crypto-notes/ ; ce n'est pas une vérification indépendante par nous ni un audit de fidélité des énoncés.

Gajesh : le SHA demandé 6cec711c03c2c0ed2acd857c193e5049b9487b74 retourne 422 (No commit found for SHA) dans Gajesh2007/superlinear-circuit-bounds. Recherche web sur l'ID 71949bec-ddc8-4933-96ca-42263a7ed15f et lane projection sans source exacte. Version distincte https://github.com/Gajesh2007/superlinear-circuit-bounds/tree/3380d1789ba4c56e32ae504e7971a57f5ae09e7e : README daté 15 décembre, licence MIT (blob 818ad99def63efcabb9afff9cb350baaffdddb6e), aucun Lean dans l'arbre. Paper2 TeX blob 8cd70856eaa3c862761f09e7e311d5947043501d, passage lanes relu : facteurs et largeurs varient arbitrairement selon les lanes, donc pas le modèle invariant utilisé ici. Le texte annonce n(log n)^sigma0 pour un langage P et C n(log log n)^R sans reste soustractif, non la preuve exacte n sqrt(log2 n)/5. Ryan Williams https://people.csail.mit.edu/rrw/ai-findings.html, manuscrit décembre 2026 : SPACE[O(n)] et ATIME[O(n)] par diagonale distribuée, non une affirmation identique sur P. Les bornes quasi linéaires annoncées sont compatibles avec P=NP, P subset P/poly.

Les ingrédients de notre équivalence sont classiques : Lucas 1878, Papadimitriou–Zachos (Two remarks on the power of counting, 1982/83), Beigel–Gill–Hertrampf (Counting classes: thresholds, parity, mods, and fewness, 1990), self-lowness formalisée dans https://www.cslib.io/cslib-frontier/CslibFrontier/Computability/Complexity/Classes/ParityP/Lowness.html ; Toda (FOCS 1989, SIAM J Comput 1991), https://www.cslib.io/cslib-frontier/CslibFrontier/Computability/Complexity/Classes/Toda/Counting.html. Koiran–Perifel, The complexity of two problems on arithmetic circuits, emploient Lucas pour des coefficients modulo p, https://fileserver-az.core.ac.uk/download/52328879.pdf . Recherche ECCC/arXiv et actes STOC/FOCS/CCC ciblée sur comptage, troncature et IPS, non exhaustive ; originalité de la caractérisation dans ce modèle non établie. Grochow–Pitassi (FOCS 2014, ECCC TR14-052, arXiv:1404.3820) ; Forbes et al. (CCC 2016, https://doi.org/10.4230/LIPIcs.CCC.2016.32) ; Santhanam–Tzameret (STOC 2021, https://www.doc.ic.ac.uk/~itzamere/Pub.html) ; Elbaz et al. (STOC 2026, https://arxiv.org/abs/2506.17210) : distinctions entre fragments et IPS général. Baker–Gill–Solovay 1975, Razborov–Rudich ECCC TR94-010, Aaronson–Wigderson ECCC TR08-005 : le raisonnement de classes et les réductions de comptage se relativisent dans un modèle de vérificateurs à oracle ; aucun franchissement de la relativisation, des preuves naturelles ou de l'algébrisation. Notre construction de circuits explicites n'est pas une preuve naturelle de borne, ni une séparation d'oracles algébriques.

## Note de portée

La prochaine difficulté n'est pas une troncature uniforme générique, mais une propriété structurelle des échelles issues de la compression de croisements, préservée par les opérations de conversion, qui soit plus forte que la seule borne du nombre de témoins et évite le problème de comptage universel. Aucun gain d'énergie nouveau, aucune borne au-delà du quasi-linéaire, aucune preuve P != NP.
