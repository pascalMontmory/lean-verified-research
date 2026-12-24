# 24 décembre 2026 — La normalisation et la disjonction des sites ne suffisent pas à tronquer les échelles, même non uniformément

Statut : preuve mathématique écrite, non vérifiée par Lean ; nouveauté non établie ; tests exacts exécutés. Prose originale CC BY 4.0, code original Apache-2.0 selon LICENSING.md. Note de recherche hors catalogue formel, aucun nouveau résultat de borne inférieure générale.

## Difficulté unique

Suite à 8178cc079b19be9079d8e27e8a6d6122e22746fb : la troncature uniforme générique entraîne PP inclus dans ⊕P, mais Halving est EXISTENTIEL, et Conversion reçoit des réseaux statiques normalisés et domptés. Peut-on tronquer au moins les réseaux de ce type, sans uniformité, sans grand exposant de normalisation et sans communication entre sites ? La réponse conditionnelle ci-dessous concerne cette classe structurelle, et non l'image exacte de toutes les étapes de Stage.

## Théorème

Soit T* la propriété suivante : pour chaque famille de réseaux normalisés de taille explicite polynomiale en un paramètre t (description binaire, entrée déployée, fils, bits d'assignation, échelles et données auxiliaires inclus ; évaluation des tenseurs en temps polynomial), il existe, à chaque longueur, une liste de sommes invariantes de taille explicite totale polynomiale, avec seulement des échelles positives <= C log_2(N+2), approximant leur valeur modulo 1 à erreur fixe epsilon < 1/4 sur TOUTE entrée. N désigne la taille explicite du réseau. La liste peut dépendre de la description et de la longueur, mais PAS des valeurs des bits de x. On permet de changer le groupe des sites ; aucune exigence de demi-taille, de rho ou de réduction d'énergie. On note T0 la même propriété restreinte aux familles ci-dessous et même aux entrées périodiques x dont toutes les colonnes sont identiques.

Alors :
    T* <=> T0 <=> PP subset ⊕P/poly <=> P^{#P} subset ⊕P/poly.

La réciproque donne seulement deux échelles et erreur <=5/32. La nécessité vaut pour des familles uniformément constructibles, tous tenseurs 0/1, degré <=3, load l fixé, aucun bit auxiliaire, aucune arête entre sites (tous voltages nuls), exposant exactement tau, une seule échelle active, paramètres satisfaisant le domaine statique de Conversion, et même après un repliement EXACT sans dénominateur auxiliaire e. Elle reste valable si l'on n'exige l'approximation que sur les entrées totalement périodiques. T0 désigne cette sous-classe. Aucune hypothèse de circuit de petite taille pour lookup ou translation n'est utilisée.

## Preuve A : indépendance des sites et amplification 2-adique

Pour tout langage L dans PP, fixer un vérificateur polynomial F(u,y) sur une entrée u de longueur t et M(t) bits de témoin y, avec acceptation par majorité. Soit A(u)=#y F(u,y). Introduire un bit de mode b et deux bits r. Un prédicat G accepte si b=0,y=0,r=0, ou si b=1,F(u,y)=1, r libre. Son nombre de témoins est B(u)=1+4A(u), de manière uniforme. Les cas sont disjoints ; aucun témoin auxiliaire multiple caché. Construire un circuit de G une fois par longueur t, indépendamment de u.

Pour K sites (dimension K, donc 2^K sites), utiliser 2^K copies indépendantes de ce circuit. Sur chaque site le circuit lit seulement sa propre colonne u_a. Pour une entrée répliquée x(u) où chaque u_a=u, le nombre de configurations globales acceptantes vaut B(u)^(2^K). Ce n'est pas B(u), et nous n'imposons ni synchronisation, ni marqueur, ni sélection d'une orbite.

Pour A != B, poser X=1+4A, Y=1+4B. En factorisant la différence des puissances successivement,
    X^(2^K)-Y^(2^K)=(X-Y) product_{i=0}^{K-1}(X^(2^i)+Y^(2^i)).
Chaque facteur de la somme est 2 modulo 4, car X,Y sont 1 modulo 4. D'où
    v2(X^(2^K)-Y^(2^K))=K+2+v2(A-B).
Pour K=0, produit vide. En particulier, pour j>=0, le résidu de X^(2^K) modulo 2^(K+3+j) dépend exactement de A modulo 2^(j+1) : changer uniquement le bit j change le résidu de 2^(K+2+j) modulo 2^(K+3+j). Cette congruence est valide sans exposants d'une longueur exponentielle ; l'élévation modulaire est calculable en K carrés.

Pour j=0,...,M(t), créer un réseau N_j, de même graphe et description sauf test d'échelle, qui accepte à la seule échelle p_j=K+3+j. Sa valeur à x(u) est
    V_j(u)=(1+4A(u))^(2^K) / 2^p_j.
La taille de cette famille et le nombre de réseaux par longueur sont polynomiaux en t ; voir B pour les paramètres exacts. Si T0 vaut, les descriptions des listes de petites sommes pour les M+1 réseaux constituent un advice polynomial pour chaque longueur. Il est essentiel que les réseaux N_j dépendent de t et j, mais PAS de u.

Pour évaluer modulo 1 les listes, pour une somme et une échelle h=O(log N), ses comptes signés sont B_+-B_- avec B_± de type #P : deviner l'assignation déployée et calculer le produit des signes. Pour obtenir le bit i de chacun des comptes, i<h, demander la parité du nombre de sous-ensembles de 2^i témoins acceptants, en devinant la liste triée strictement. La taille est polynomiale et Lucas donne le bit i. Ce sont des requêtes à un langage fixe ⊕P, même en présence des descriptions d'advice. Additionner les résidus exacts sur un dénominateur commun 2^h.

Si a=A mod 2^j a été décodé, calculer les deux candidats
    C_e = ((1+4(a+e 2^j))^(2^K) mod 2^p_j) / 2^p_j, e=0,1.
Ils sont antipodaux modulo 1 ; le bon est exactement V_j(u) modulo 1. L'approximation de distance <1/4 distingue les candidats. Répéter jusqu'à j=M, y compris si A=2^M. Toutes les requêtes de parité peuvent être posées avant le décodage. La détermination du seuil de majorité se fait donc dans P^{⊕P}/poly. La fermeture P^{⊕P}=⊕P se prouve en devinant le transcript d'oracle et multipliant les comptes de parité (pour une réponse non, ajouter un témoin unique), puis sommant sur les transcripts acceptants. Les prédicats sont fixes et polynomiaux, et le conseil devient un argument ordinaire du calcul. Ainsi L appartient à ⊕P/poly. L étant arbitraire, PP subset ⊕P/poly.

## Preuve B : audit des paramètres réels de Conversion

Utiliser la définition dans networks.tex : circuit de G converti en réseau local en remplaçant chaque porte par un test de cohérence, chaque fan-out par une chaîne de copieurs de degré <=3. Chaque entrée u_i a un nœud qui lit exactement un bit externe ; chaque témoin est une source libre binaire (si inutilisé, garder un fil et un puits sans contrainte). Fixer le bit de sortie à 1. Induction dans l'ordre des portes : pour chaque témoin, il y a exactement une assignation valide aux fils si le prédicat est vrai et zéro sinon. Le nombre de nœuds est O(taille du circuit + M + t). Pour une load l constante, remplacer chaque fil binaire par un fil l bits en interdisant les valeurs hors {0,1} à ses extrémités, sans multiplicité. Tous les labels sont zéro. Ajouter w nœuds isolés, chacun lit un seul bit de tau et vérifie le bit correspondant de p_j. Une contrainte tau>0 et ex=tau ; Y vide. Les seuls nœuds dépendants de l'entrée/échelle sont les t+w nœuds indiqués. Tenseurs 0/1, degré <=3, height=0. Sur des colonnes NON identiques la contraction est le produit des B(u_a) ; le repliement ci-dessous est exact également sur ces entrées.

Soit T un polynôme en t majorant t, M et la taille de ce circuit, avec T>=2. Fixer b>=1 (paramètre m de Conversion) et l>=1 arbitrairement grands mais constants, k=floor(log2 T/4), K=k+b, n=ceil(T^3) (pour T assez grand ; augmenter d'une constante si nécessaire). Ajouter des nœuds isolés à tenseur 1 jusqu'à n. Poser g=1, lambda=l0=1, n0=n2^K, rho0=(t+w)2^K, rho=(t+w)2^b. Choisir w=ceil(log2(c n2^k))+2, c>=1 n'importe quelle constante fixée de Conversion. Pour T assez grand, p_j<=K+3+M<2^w.
- g^2 lambda^2<=l ; Few auxiliary bits : g^2 lambda^2 n0=n2^K<=n2^K l.
- Few input-dependent nodes : rho0=rho2^k.
- Many nodes : c(rho+w4^k+1)=O_c,b(T + T^(1/2) log T)=o(n).
- Long scale : c n2^k<=2^w.
- Tameness : chaque nœud lit <=1 bit, 0 auxiliaire, nombre de nœuds n0, rho0 dépendants, 1 contrainte, coefficients constants nuls. Le réseau est (n,128,l)-static par majoration du degré, et normalisé (tau>0). Taille explicite polynomiale en T (tables de l constant, w logarithmique).
- Repliement exact en F2^k : le facteur du nouveau site est le produit logique des tests des 2^b copies anciennes, avec leurs arguments aux offsets correspondants dans F2^K, et des tests de tau=p_j. Les variables locales sont précisément les anciennes assignations de fils, séparées par sous-site. Fan-in deux, coût O_l(n2^b), rho'<=t2^b ; aucune division, aucun lookup approximatif, e=0. Exact pour toute entrée. C'est une conversion de la forme demandée (avec constante de coût appropriée), non une affirmation que l'algorithme particulier à compaction approximative de conversion.tex produit exactement ce circuit, ni qu'un tel réseau est en sortie de Stage.

Les paramètres montrent que restreindre le compilateur à des réseaux vérifiant les bornes structurelles de Conversion, même des sites indépendants, ne permet pas de retrouver une troncature polynomiale existentielle gratuite. La famille est assez riche pour véhiculer l'intégralité de #SAT via les entrées. Même à e=0, ex=tau, la difficulté existe déjà. La méthode ne fait pas de la borne e2^k de conversion.tex une borne inférieure : e est un artefact de représentation et pourrait être éliminé par une meilleure construction spécialisée.

## Preuve C : réciproque non uniforme (sans budget local)

Si PP subset ⊕P/poly, le seuil de #P est dans ⊕P/poly. Pour un calcul P^{#P}, simuler les requêtes de comptage par recherche binaire dans PP. Rassembler dans un conseil unique les conseils de toutes les longueurs de requête <= une borne polynomiale (somme polynomiale). En donnant ce conseil comme entrée ordinaire, P^{⊕P}=⊕P donne P^{#P} subset ⊕P/poly. L'autre implication est immédiate.

Pour un réseau normalisé explicite, soit D le nombre de bits de choix (échelle, auxiliaires, fils, y compris padding si besoin et test des bits inutilisés). Les produits des tenseurs sont 0,+1,-1. La somme des termes à ex>D+5 a valeur absolue <=2^D 2^(-D-5)=1/32. Pour chaque 1<=p<=D+5, les comptes signés des assignations faisables à ex=p sont calculables dans #P (deux comptes), puisque les données, contraintes et tenseurs sont évaluables en temps polynomial en la taille explicite. Calculer exactement la somme tronquée avec un oracle #P et choisir le quart z/4 le plus proche modulo 1, z dans {0,1,2,3}, départage déterministe. Erreur <=1/32+1/8=5/32. Les deux bits de z sont des langages P^{#P}, donc ⊕P/poly par hypothèse. Pour une description de réseau fixée, spécialiser les circuits des deux vérificateurs de parité à cette description et au conseil de la longueur, en laissant x libre. Sur un groupe trivial (beta injection de F2^0), deux sommes positives aux échelles 1 et 2, chacune lisant x en entier, avec comptes a et b² (deux témoins indépendants du bit faible), donnent a/2+b²/4, congru à z/4 modulo 1. b² mod4=b mod2. Taille polynomiale, mais aucun contrôle local du nombre d'arguments ni demi-taille. Si on impose de garder le groupe des sites, on peut employer la canonicalisation et les témoins synchronisés de la note précédente, au même coût polynomial explicite lorsque la valeur est invariante sous ce groupe. QED écrit.

## Tentatives distinctes et verrou

1. Compresser par simple indépendance des sites : échoue car le produit de 2^K comptes cache toujours tous les bits. Pour h<=K+2, (1+4A)^(2^K)=1 mod 2^h pour tout A : observer seulement ces résidus perd toute information.
2. Prendre une racine d'un compte impair quelconque : sans sélectionner la classe 1 modulo 4, les deux signes entrent en collision. Exemple 1 et 3 ont des carrés congrus modulo 8, bien qu'ils soient distincts modulo 4. Le choix 1+4A élimine cette ambiguïté et donne le décodage exact.
3. Dépendre de la longueur mais pas de l'entrée : même l'existence non uniforme implique l'inclusion ouverte ci-dessus. En revanche une liste dépendant de x peut simplement écrire le quart le plus proche comme constante, ce qui ne dit rien sur Halving.

Il n'en résulte AUCUNE impossibilité inconditionnelle de troncature non uniforme. Aucune séparation de classes revendiquée. Le lemme Halving de Claude ne demande pas que les exposants deviennent petits, donc notre résultat ne le réfute pas. Il reste à exploiter l'image précise de Stage appliquée aux réseaux universels, ou à préserver une grande précision tout en réduisant l'énergie. Toute preuve reposant seulement sur la normalisation, le faible degré, des lectures locales, l'indépendance des sites ou le coût e=0 serait insuffisante pour obtenir une troncature générique sans résoudre le problème de classes. La preuve utilise une réduction de comptage classique et une valuation élémentaire comme outil de décodage, pas une nouvelle borne de rang, de degré ou de moments. Aucune économie de portes au-delà de celles de Claude, aucune preuve d'IPS ou d'Extended Frege. Les identités sur les entrées booléennes ne suffisent pas aux identités polynomiales sous extensions arbitraires.

## Tests exacts réellement exécutés (Python 3)

```python
from itertools import product
from math import prod
def v2(x):
 assert x
 return (abs(x)&-abs(x)).bit_length()-1
v=0
for k in range(9):
 p=[(4*a+1)**(1<<k) for a in range(129)]
 for a in range(len(p)):
  for b in range(a):
   assert v2(p[a]-p[b])==k+2+v2(a-b);v+=1
print('valuation',v) # 74304
local=[];lc=0
for table in range(16):
 B=sum(int((mode==0 and u==0 and r==0) or (mode==1 and ((table>>u)&1))) for mode,u,r in product(range(2),range(4),range(4)))
 assert B==4*table.bit_count()+1;lc+=1;local.append(B)
print('local',lc) # 16
f=0
for K in (1,2):
 G=1<<K
 for arr in product(range(16),repeat=G):
  old=prod(local[t] for t in arr)
  for m in range(1,K+1):
   new=prod(prod(local[arr[a*(1<<m)+z]] for z in range(1<<m)) for a in range(1<<(K-m)))
   assert old==new;f+=1
print('fold',f) # 131328
d=0
for k in range(5):
 for a in range(65):
  for h in range(2,7):
   b=0
   for j in range(7):
    p=k+3+j; L=1<<max(h,p); scale=L>>p
    t=pow(4*a+1,1<<k,1<<p)*scale
    ctr=[pow(4*(b+e*(1<<j))+1,1<<k,1<<p)*scale for e in (0,1)]
    def dist(x,y):
     z=(x-y)%L;return min(z,L-z)
    assert dist(*ctr)==L//2 and ctr[(a>>j)&1]==t
    possible=[z*(L>>h) for z in range(1<<h) if 4*dist(z*(L>>h),t)<L]
    assert possible
    for z in possible:
     assert (dist(z,ctr[1])<dist(z,ctr[0]))==bool((a>>j)&1);d+=1
    b|=((a>>j)&1)<<j
   assert b==a
print('decode',d) # 139750
```

Tous les contrôles ci-dessus ont réussi. Ils testent le comptage local, la valuation, les repliements de petits produits non homogènes et le décodage circulaire contre tous les résidus admissibles, pas un compilateur hypothétique, pas les grands budgets, ni une compilation du réseau de portes. Le repliement produit testé n'est pas un test de Lean.

## Provenance et audit

Branche research/p-vs-np exclusivement, tête 8178cc079b19be9079d8e27e8a6d6122e22746fb contrôlée. Mission dans la conversation, README.fr.md et LICENSING.md, docs/complexity.md, index du journal et note précédente (partiellement) consultés. Quatre sources Lean du dépôt relues en entier : DirectionObstruction, AdaptiveBranchCounterexample, TransferEncodingObstructions, SparseZeroCutoff. Commit cee50932184204f31f5347b1e4234f3611c56a98 accessible ; note historique relue en partie. Le journal entier et l'audit transitif ne sont pas terminés.

Claude : https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits ; licence MIT ou CC0 selon README. PDF blob c9a23a3045a8b77f737150d491e11475c74202ab, inaccessible au visualiseur web. Lecture ciblée des sept TeX prioritaires et networks.tex, intégrale de conversion, diagonal, crossing et halving. Les définitions et conditions de Conversion ont été vérifiées directement, en particulier le décalage tau'=ex+e2^k. Sources Lean récupérées : Main 27beba2cb492c7ade3aecbf3b598063ac65009b5, DataMovement 77648d81edb1bdabe6f4c1bf9123960d0dddffc2, Predictors b3baa77183f7866417de4e35420002ae51f16b71, Language d11ad80cc80abcf0b684f9e1ded4d5f83c77082b. Lecture intégrale DataMovement et Language, extraits de Main et Predictors ; absence de déclaration axiom ou sorry visible dans les extraits n'est PAS un audit des dépendances. DataMovement distingue existence de Stage et son absence ; Language combine lookupParity_mem_P avec l'exposant de GuessingIsHard et le divise par 2. Le théorème annoncé porte sur des circuits booléens fan-in 2 non uniformes pour un langage P et une borne n(log n)^c pour tout n assez grand, pas P!=NP. Les outils Lean/Lake/Elan sont absents (command -v exécuté), version source Lean 4.34.1, aucune compilation ni print axioms transitif exécutés. Le dépôt personnel annonce Lean 4.8.0, pas d'interopérabilité supposée.

Gajesh : recherche web du SHA 6cec711c03c2c0ed2acd857c193e5049b9487b74, UUID 71949bec-ddc8-4933-96ca-42263a7ed15f, zero remainder, lane projection ; aucune source primaire exacte retrouvée. GitHub API 422 au SHA demandé. Version distincte accessible https://github.com/Gajesh2007/superlinear-circuit-bounds/tree/3380d1789ba4c56e32ae504e7971a57f5ae09e7e (MIT, README du 15/12/2026, paper2 TeX blob 8cd70856eaa3c862761f09e7e311d5947043501d, scripts Python, aucun Lean dans les répertoires listés). Le README revendique un langage P avec n(log n)^sigma et zero subtractive remainder dans une conséquence en puissances de log log n, ainsi que des résultats SPACE et ATIME ; ni ces revendications, ni la borne n sqrt(log2 n)/5 de la soumission différente ne sont vérifiées. SPACE linéaire et ATIME linéaire ne sont pas automatiquement des langages P. La capture Valid n'est pas une preuve. La présente obstruction concerne des comptes entiers avec échelles dyadiques, pas le modèle de lane projection sur F2 ; aucune identification de ces modèles.

Antériorités : Beigel, Relativized Counting Classes: Relations among Thresholds, Parity, and Mods, JCSS 42 (1991), DOI 10.1016/0022-0000(91)90040-C ; Toda–Ogiwara, Counting Classes are at Least as Hard as the Polynomial-Time Hierarchy, SIAM J Comput 21 (1992), DOI 10.1137/0221023. Attention : PH subset ⊕P/poly est déjà une conséquence classique des réductions randomisées et de la fixation des pièces aléatoires ; ne pas la présenter comme un progrès nouveau de l'inclusion PP subset ⊕P/poly. Recherche ECCC/arXiv/STOC/FOCS/CCC ciblée ; aucune priorité établie pour l'application au sous-modèle de Conversion. Yirka ECCC TR24-052 rev1, CCC 2006 : quantum advice, autre modèle. Razborov–Rudich ECCC TR94-010, Aaronson–Wigderson ECCC TR08-005, et https://drops.dagstuhl.de/storage/00lipics/lipics-vol362-itcs2026/html/LIPIcs.ITCS.2026.37/LIPIcs.ITCS.2026.37.html : barrières de preuves naturelles et d'algébrisation. Notre réduction compte des témoins, ne démontre ni séparation relativisante/non relativisante, ni franchissement de ces barrières. Grochow–Pitassi FOCS 2014/ECCC TR14-052, arXiv:1404.3820 ; Elbaz et al., arXiv:2506.17210, STOC 2026 : IPS général vs fragments, aucun transfert. Aucun e-mail.
