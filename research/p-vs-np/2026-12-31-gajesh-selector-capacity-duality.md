# 31 décembre 2026 — Dualité des capacités simultanées et sélecteur partagé

**Statut :** preuve mathématique écrite, conditionnelle au lemme de dualité finie de geometry.md §1 (preuve source inspectée, pas de certification indépendante). Aucun théorème Lean nouveau. Nouveauté bibliographique non établie. Ne constitue ni un minorant superlinéaire nouveau ni une séparation P/NP. Texte original CC BY 4.0, script Apache-2.0, selon le régime du dépôt.

## Une seule difficulté

Dans compression.md §1 de Gajesh, une somme ordinaire exacte a des branches de largeurs différentes. Une optimisation adaptative contrôle une norme, puis des tuples externes décrivent les largeurs. Peut-on au contraire imposer **simultanément** une capacité sur chaque fil et une capacité distincte sur le sélecteur, en conservant toutes les annulations et sans tuples externes de largeur ? La distinction compte pour les croisements : le coût du sélecteur n'est pas celui de l'information utile.

## Modèle

Fixer un graphe connexe fini E, au moins deux sites, et un arbre couvrant T. Les prix des fils demandés sont indexés par toutes les paires non ordonnées. A est un vecteur entier non négatif de largeurs demandées. W(A) est le produit des égalités binaires, les indices étant regroupés par site. Les cartes locales sont des tableaux arbitraires sur F2, comme dans geometry.md §1. Une réalisation ordinaire exacte de W(A) est une somme finie de contractions sur les fils fournis, de vecteurs S_j. Pour une branche, S_j compte le payload uniquement, pas le sélecteur.

Un prix d>=0 est admissible lorsque toute identité exacte W(D)=sum_j T_j, chaque T_j réalisé avec S_j, entraîne

    d.D <= log2(sum_j 2^(d.S_j)).

Pour le graphe E, d_E désigne les composantes correspondantes, y compris les mêmes prix si plusieurs arêtes ont les mêmes extrémités. Le lemme de dualité de geometry.md §1 affirme que si G_l(D) est l'infimum de log2(sum_j 2^(l.S_j)) pour les réalisations utilisant E, et g_l(A)=lim_m G_l(mA)/m, alors

    g_l(A) = max {d.A : d admissible, d_E <= l}.

Le résultat ci-dessous utilise ce lemme, non le statut Valid, et non le théorème global annoncé. Il ne suppose pas de réduction des croisements à coût nul.

## Théorème (écrit, relatif à la dualité ci-dessus)

Fixer v>=0, une capacité par arête de payload, et s>=0, une capacité de sélecteur commun. Les assertions sont équivalentes :

1. Pour tout epsilon>0 et tout entier n assez grand, il existe une somme exacte pour W(nA) dont chaque branche j a un payload S_j(e) <= n(v_e+epsilon) et un code préfixe de longueur ell_j <= n(s+epsilon). Les codes et les payloads peuvent être complétés par des zéros contraints, afin que toutes les branches aient les mêmes largeurs physiques. Le sélecteur commun peut être acheminé uniquement sur T, sans tuple externe de largeurs. Il faut payer les fils de largeur s sur T, et payer chaque bit utile séparément.
2. Pour **tout** prix admissible d,

    d.A <= d_E.v + s.                                     (C)

Le cas s=0 signifie une capacité de sélecteur sous-linéaire asymptotiquement, non l'absence de sélecteur à toute longueur. Les cartes et les tables peuvent dépendre du graphe, de A, v, s, epsilon. Aucune uniformité dans l'ordre du graphe n'est affirmée.

### Nécessité

Kraft donne sum_j 2^(-ell_j)<=1. Par admissibilité et les bornes par branche,

    2^(n d.A) <= sum_j 2^(d_E.S_j)
      <= 2^[n(d_E.v+s+epsilon(1+sum_e d_E(e)))] sum_j 2^(-ell_j).

Diviser le logarithme par n, puis faire tendre epsilon vers zéro. Cela reste valide en présence d'annulations : aucune supposition sur le support disjoint des cartes.

### Suffisance : une stratégie pour chaque direction

Écrire b=(v,s). Pour p=(l,t)>=0 de norme euclidienne 1 et t>0, la dualité et (C) donnent

    t g_(l/t)(A) <= l.v+t s.

En effet chaque d admissible avec d_E<=l/t satisfait d.A<=d_E.v+s. Pour tout delta>0 choisir m assez grand et une réalisation finie de W(mA) dont le coût F=log2 sum_j 2^((l/t).S_j) approche cet infimum normalisé avec une marge stricte. Attribuer à la branche j la longueur

    ell_j = ceil(F-(l/t).S_j).

Les longueurs sont non négatives et Kraft est satisfaite. Ainsi chaque branche vérifie

    l.S_j + t ell_j <= t(F+1) <= m(p.b+delta/2)

en choisissant m suffisamment grand. Si t=0, développer W(mA) en une somme de produits locaux en énumérant les labels de tous les fils demandés ; payload nul, code fini. Cette stratégie satisfait également la marge stricte p.c<p.b+delta.

Pour chaque direction, les inégalités strictes persistent dans un voisinage relatif de la sphère positive. Par compacité, un nombre fini de stratégies suffit. Répéter chaque stratégie jusqu'à une longueur commune M (multiple des longueurs m), en concaténant les codes préfixes. Les vecteurs normalisés c=(S_j,ell_j)/M de toutes les branches de toutes ces stratégies constituent un ensemble fini. Pour chaque p il existe une stratégie telle que **toutes** ses branches satisfont p.(c-b)<=delta.

### Suffisance : choix adaptatif et contrôle simultané

Après j blocs, poser z=sum_{i<=j}(c_i-b), et r=||z_+||_2, où la partie positive est prise coordonnée par coordonnée. Si r>0 choisir la direction p=z_+/r et sa stratégie ; sinon choisir n'importe laquelle. Avec B=max ||c-b||_2 sur le menu fini, chaque branche vérifie

    ||(z+c-b)_+||_2^2 <= r^2+2 delta r+B^2.

Justification coordonnée par coordonnée : (max(0,z_i+h_i))^2 <= (max(0,z_i)+h_i)^2, sauf lorsque z_i<0 et max(0,z_i+h_i)=0, cas où le membre droit est de toute façon positif. Lorsque z_i<0 et z_i+h_i>0, le membre gauche est <=h_i^2. Puis développer la somme et appliquer le prix choisi.

Par induction r_j<=j delta+B sqrt(j) : le carré de cette borne au pas j+1 est au moins le majorant obtenu par récurrence. Choisir J avec B/sqrt(J)<=delta. Chaque branche de la stratégie adaptative sur J blocs vérifie donc

    total(S,ell) <= JM(b+2 delta * 1)

coordonnée par coordonnée. Le choix du prochain bloc ne dépend que de l'historique déjà sélectionné ; il n'accède pas aux entrées ni à une branche future.

L'identité reste exacte : à chaque nœud, toutes les branches représentent le même bloc W(MA), et la suite représente les mêmes blocs restants, quelle que soit la branche. Une induction arrière et la distributivité établissent W(JMA). La concaténation des codes dans cet arbre adaptatif est préfixe (le prochain code est déterminé par les codes déjà décodés). Ce point n'est pas une égalité de transcript sur une branche non prise.

Prendre delta suffisamment petit par rapport à epsilon. Le bloc fini peut être répété, et un reste de moins de JM copies de A peut être routé directement sur le graphe. Ce reste coûte une constante indépendante de n. Les arrondis sont absorbés par epsilon. Donc l'assertion vaut pour toutes les longueurs assez grandes, et pas seulement une sous-suite.

### Conversion en un réseau à largeurs fixes

Réserver ceil(n(v_e+epsilon)) bits de payload par arête, et ceil(n(s+epsilon)) bits de sélecteur sur chaque arête de T. Les sites contraignent toutes les copies incidentes du sélecteur à être identiques ; sur un arbre connexe, il n'existe qu'une chaîne globale par code. Un code préfixe complété à longueur fixe par des zéros est injectif. Rejeter les codes invalides et contraindre tous les bits de payload inutilisés à zéro aux extrémités. Ces contraintes sont indispensables en F2 : des bits libres ajouteraient une multiplicité paire et annuleraient le terme. Chaque site décode la branche, donc ses propres longueurs et cartes, sans tuple externe. Le résultat est une contraction unique ayant le même tableau exact. Pour des répétitions du bloc fini, les tables sont fixes et le traitement local est linéaire en nombre de blocs, à constantes non contrôlées. La réalisation physique a largeur totale par arête environ n(v_e+s 1_{e dans T}). Cette construction ne rend pas gratuite la diffusion du sélecteur.

## Deux tentatives non équivalentes, contre-exemples

**Choix indépendant de l'historique.** Dans un menu abstrait à deux coordonnées, cible (1,1), stratégies A de déviations {(1,-1),(-1,0)} et B de déviations {(-1,1),(0,-1)}. Pour chaque direction positive, choisir A si p1<=p2, B sinon, garantit un produit scalaire <=0 dans toutes les branches. Mais toute séquence fixée comportant a choix A et J-a choix B possède une branche avec excès au moins max(a,J-a)>=J/2 dans une coordonnée : maximiser cette coordonnée bloc par bloc. Le choix adaptatif donne au contraire ||z_+||^2<=2J. Ce menu illustre le verrou de quantificateurs ; **il n'est pas revendiqué comme un ensemble de cartes de croisement réalisables**.

**Facturer le sélecteur sur toutes les arêtes.** Sur le triangle AB,BC,AC, demandons n bits entre A et C, et fixons T={AB,BC}. Pour les capacités entières v et s, le critère exact dans le modèle à sélecteur préfixe est

    n <= s+v_AC+min(v_AB,v_BC).

Nécessité : les deux prix de coupe isolant A puis C sont admissibles (la dimension de l'égalité coupée est 2^n, et le rang d'une somme est au plus la somme des rangs). Suffisance : utiliser k=max(0,n-v_AC-min(v_AB,v_BC)) bits de sélecteur, puis envoyer les autres bits en direct ou via B. Pour chaque valeur du sélecteur, fixer les k bits correspondants aux deux extrémités ; leur somme donne exactement l'égalité. Toute capacité inutilisée est pincée. Exemple n=2, v_AC=1, v_AB=v_BC=0,s=1 : les largeurs physiques (1,1,1) sur l'arbre et le direct, plutôt que (1,1,2) si le sélecteur est diffusé sur tout le triangle ; énergie quadratique 3 plutôt que 6 avec prix unitaires. C'est une comparaison de ces réalisations, PAS une optimalité énergétique globale. Les prix de coupe ne sont pas utilisés pour établir la suffisance du théorème général.

## Tests exacts réellement exécutés le 31/12/2026

Python 3, entiers uniquement. 324 configurations triangle, dont 261 réalisations, 63 exclues par le critère (pas une recherche exhaustive de toutes les cartes). 28077 affectations internes énumérées sur les réalisations ; chaque entrée diagonale a multiplicité exactement 1 sur Z, donc aussi sur F2, et chaque entrée hors diagonale 0. Menu abstrait : 328796 transitions exactes sur les états atteignables jusqu'à 100 blocs ; 5002 états finaux ; maximum observé de ||z_+||^2=1. Toutes les assertions ont réussi. Ces tests n'établissent ni l'existence des menus issus de la dualité sur les vrais croisements, ni le coût des tables. Script exécuté (SHA256 b837828bb9c855a1645b2f8f8722d9096900600c90bb48dd6202991daa84890f) :

~~~python
from itertools import product

def triangle(n, ab, bc, ac, s):
    k=max(0,n-ac-min(ab,bc))
    if k>s:return False,0
    d=min(ac,n-k); p=n-k-d
    assert p<=min(ab,bc)
    counts={}
    for x,y,z,u,v in product(range(1<<ab),range(1<<bc),range(1<<ac),range(1<<s),range(1<<s)):
        # local maps: unused bits pinned, middle ties path and selector
        if x>>p or y>>p or z>>d or u>>k or v>>k or x!=y or u!=v:continue
        a=(u<<(p+d))|(x<<d)|z
        c=(v<<(p+d))|(y<<d)|z
        counts[a,c]=counts.get((a,c),0)+1
    assert counts=={(i,i):1 for i in range(1<<n)}
    return True,1<<(ab+bc+ac+2*s)

feasible=impossible=assignments=0
for n,ab,bc,ac,s in product(range(4),range(3),range(3),range(3),range(3)):
    ok,work=triangle(n,ab,bc,ac,s)
    assert ok==(n<=s+ac+min(ab,bc))
    feasible+=ok;impossible+=not ok;assignments+=work
# Abstract menu, independent of tensor realizability: coordinate deviations.
A=((1,-1),(-1,0)); B=((-1,1),(0,-1))
states={(0,0)}; max_sq=0; transitions=0
for j in range(1,101):
    nxt=set()
    for x,y in states:
        p,q=max(x,0),max(y,0)
        menu=A if p<=q else B
        for a,b in menu:
            assert p*a+q*b<=0
            z=(x+a,y+b); r2=sum(max(i,0)**2 for i in z)
            assert r2<=2*j
            max_sq=max(max_sq,r2);nxt.add(z);transitions+=1
    states=nxt
    for a_count in range(j+1):
        # worst coordinate for a fixed sequence is exactly its count of A or B
        assert max(a_count,j-a_count)*2>=j
print(dict(feasible=feasible,infeasible_by_formula=impossible,assignments=assignments,adaptive_transitions=transitions,final_states=len(states),max_positive_norm_squared=max_sq))
~~~

## Verrou exact et conjecture de travail (NON démontrée)

Pour les familles de graphes de croisement/rééquilibrage effectivement engendrées par Saving ou compression.md, trouver v,s,T avec (C), une contraction uniforme de l'énergie physique ||v+s 1_T||_q <= (1-eta)||A|| pour eta>0 indépendant de l'ordre, et des tables compilables uniformément sans absorber cette économie en variables, arguments, portes, longueur du programme ou précision dyadique. Les normes comparent les arêtes de fourniture et les demandes avec leurs masses respectives. (15) seul est une comparaison scalaire ; la faisabilité simultanée avec sélecteur sur un arbre doit encore être établie au budget voulu. Notre caractérisation ne fournit pas ces prix, ne borne pas le menu fini en fonction du graphe et ne garantit pas de fraction économisée. Même une contraction au niveau des fils ne suffirait pas : le coût de conversion en portes et les invariants de répétition doivent survivre à l'itération. Le modèle F2 de Gajesh n'est pas le modèle signé entier de Claude : l'identité modulo 2 ne se relève pas gratuitement modulo 2^tau. Les échelles, signes, annulations et multiplicités des extensions IPS/Extended Frege arbitraires restent à traiter. Aucune revendication de dépassement des minorants quasi linéaires.

## Provenance et audit de la session

- Mission utilisateur relue ; README, docs/complexity.md, inventaire du journal sur research/p-vs-np, notes récentes (31/12 dyadic-defect compiler, parity-defect span tree, factorized background, fixed universal clock transfer ; 28/12 spectral price equivalence ; 26–27/12 weighted rescue et closed chain) consultées. Pas de relecture exhaustive du journal. MISSION.md et JOURNAL.md autonomes non trouvés. Commit historique cee50932184204f31f5347b1e4234f3611c56a98 retrouvé. Les quatre sources Lean DirectionObstruction, AdaptiveBranchCounterexample, TransferEncodingObstructions et SparseZeroCutoff relues sur la branche : respectivement témoin cubique, distinction transcript/branche, annulations détruites par étiquetage, noyau de projections. Aucune de ces obstructions n'est un minorant général.
- Claude, https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits ; README racine confirme MIT ou CC0 1.0, tiers exceptés. Sept TeX demandés et quatre Lean principaux récupérés ; lecture ciblée, pas d'audit transitif. invariant.tex définit l'échelle tau sur 1..2^w-1, la taille maximale des variables/arguments/portes, la composante publique rho séparée, la contradiction universelle par +1/2 modulo 1. saving.tex réduit l'énergie par deux types de croisements, avant rééquilibrage, restauration du degré puis conversion payante. Main.superlinear_bound dépend notamment de DataMovement.no_cheap_data_movement, Stage.halving_of_lookups et no_halving, puis des prédicteurs et du langage. Le README Lean annonce 4.34.1 et propext, Classical.choice, Quot.sound ; les preuves et constantes ne sont pas toutes les mêmes que dans le TeX. PDF identifié mais non accessible dans le lecteur web, pas de vérification visuelle. Lean et Lake absents : aucune compilation ni audit des axiomes par noyau.
- Gajesh, https://github.com/Layr-Labs/circuitbreaker-llm-verifier/pull/1152 ; 15/12/2026, commit 6cec711c03c2c0ed2acd857c193e5049b9487b74, soumission rejouée 71949bec-ddc8-4933-96ca-42263a7ed15f. bound.json et PR confirment la revendication n sqrt(log2 n)/5, remainder.terms=[], lane_endpoint exposant 1 ; langage NP total et B2 exact non uniforme, horloge (N+2)^10000 et témoin (N+2)^500. Arbre récursif non tronqué de 109 entrées sans fichier Lean ni licence identifiée ; aucune preuve source recopiée. geometry.md et compression.md inspectés, notamment leur dualité finie, l'encodage préfixe et les choix adaptatifs. Le présent théorème reste relatif à cette dualité ; aucun audit intégral de la géométrie CAT(0), de walks.md ou de la diagonalisation. Valid ne vaut pas preuve. Claude revendique un langage P et une borne n log^c n ; la tâche de permutation a un majorant O(n log n), ce qui exclut de l'utiliser telle quelle pour un minorant polynomial d'exposant >1. Gajesh revendique un langage NP, mais son minorant quasi linéaire ne sépare pas P de NP.
- Antériorités recherchées : OpenAI, Euclidean geometry in the asymptotic spectrum of tensors, 24/11/2026, et Strassen 1988, déjà rapprochés dans la note interne 2026-12-28-gajesh-spectral-price-equivalence.md ; ici le résultat distinct est le critère de capacité simultanée et la réalisation par bloc adaptatif avec sélecteur distinct, pas une nouvelle caractérisation du spectre lui-même. Recherches ECCC/arXiv et STOC/FOCS/CCC ciblées ; pas d'antériorité exacte identifiée, recherche non exhaustive. Grochow–Pitassi FOCS 2014 https://arxiv.org/abs/1404.3820 (IPS et EF), Forbes–Shpilka–Tzameret–Wigderson CCC 2016 https://arxiv.org/abs/1606.05050 (fragments), Razborov–Rudich STOC 1994, Baker–Gill–Solovay 1975, Aaronson–Wigderson STOC 2008 (algébrisation). L'argument est une convexification constructive avec contrôle de toutes les branches, apparentée à l'approchabilité ; il ne montre ni non-relativisation, ni non-naturalité, ni non-algébrisation d'une séparation. Pas de transfert à IPS général : une contraction F2 à entrées booléennes ne garantit pas une identité polynomiale formelle sous substitutions arbitraires.
