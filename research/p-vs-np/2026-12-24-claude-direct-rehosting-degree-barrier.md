# 24 décembre 2026 — Obstruction au contrôle linéaire du degré par réhébergement direct

Statut : preuve combinatoire écrite, contrôles entiers exécutés, nouveauté bibliographique non établie, aucune compilation Lean. Obstruction à une architecture précise du saving de Claude, pas une borne pour les circuits, IPS ou EF.

## 0. Audit cumulatif et provenance

Mission relue dans la consigne. Tête de research/p-vs-np observée : 65a8f9a5abe2b8ee080dc26f9146c557d4661d51. Le journal est formé de 34 notes datées (pas de MISSION.md ni JOURNAL.md dans ce dossier). Arborescence recensée ; note translation-trace-defect relue intégralement, notes crossing-height-energy, unequal-crossing-stage-audit, integral-degree-restoration, algebraic-witness-descent consultées ; 14 notes IPS anciennes récupérées et indexées par titres/sections avant limite du nombre d'appels. Pas de réaudit exhaustif de l'ensemble des notes. README et les quatre modules complets relus : DirectionObstruction cd142f560d90b36500a2729513aeccdc863dcef1 ; AdaptiveBranchCounterexample 581edc2793977fddac45297f441c8e1f24930e99 ; TransferEncodingObstructions 187268314042a664080c447f4dc2a140f13afde6 ; SparseZeroCutoff c5e8b46b2417942218a5327c97db716f0b132544. Commit cee50932184204f31f5347b1e4234f3611c56a98 et preuve rank-branching accessibles et relus. Ils ne concernent pas ce verrou.

Claude : anthropics/crypto-notes, version a9d52cd52f439085d5bcb306a8c318cd258878e9, https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits ; licence MIT/CC0 selon README. Sources tex/diagonal, crossing, saving, invariant, halving, conversion, context, degree, loads et Lean/Superlinear/Main, DataMovement, Predictors, Language récupérées ; lecture ciblée, saving.tex étapes 1–6 relues en détail. PDF (blob c9a23a3045a8b77f737150d491e11475c74202ab) recensé mais ouverture web du raw impossible. README Lean annonce 4.34.1 et axiomes propext, Classical.choice, Quot.sound ; non audités transitivement, lean/lake absents du runtime. Main compose no_cheap_data_movement, signed_predictor_bound, quantum_predictor_bound, guessing_is_hard, lookupParity_is_hard, superlinear_bound. Langage dans P, circuits B2, borne à une infinité de longueurs. Coût dans saving = somme des carrés des charges, pas nombre de portes. conversion doit payer les look-ups. context.tex indique une borne supérieure O(n log n) pour le langage de Claude. Aucune optimisation de ce langage ne peut donc donner n^(1+delta), delta>0.

## 1. Verrou : peut-on simplement réduire le facteur de restriction et garder un degré linéaire ?

Dans saving.tex (blob bc297a6f7408439b61a6318b90ee5e6b71c3c149), le facteur F=2^a2 est au moins 4(q+1)D, le degré garanti D'=2DF. Cela donne la récurrence quadratique de loads.tex, avec q=18^s, et entraîne le coût énorme du routage de halving.tex. Ce n'est pas encore une preuve que la croissance quadratique est nécessaire. Nous testons deux contournements NON équivalents : (A) modifier la répartition des indices pour que F soit indépendant de D tout en gardant un gain constant par croisements ; (B) garder F de l'ordre de D mais changer le réhébergement direct pour éviter les ports inactifs, avec capacité de chaque hôte O(F).

Modèle précis : le graphe de base est K_n, n=D+1 ; chaque sommet u a F copies. Pour chaque paire u,v, les F arêtes reliant leurs fibres constituent un couplage parfait arbitraire. Toutes les arêtes portent y bits, y>=1. On choisit S, T=V\S. Dans le merge inward, toute copie reste à son hôte u. Dans le merge outward, les copies de T restent à leur hôte, celles de S peuvent rester ou être envoyées à un hôte de T. Une paire de croisement est composée de deux arêtes sortantes du même u dans S, dont les deux hôtes cibles sont échangés entre leurs extrémités proches ; une diagonale envoie l'extrémité proche à l'hôte cible de son arête. Pas de réécriture des arêtes inactives entre hôtes distincts. Ce modèle englobe exactement les deux merges de saving.tex pour K_n à décalages nuls, après la première restriction/couleur, dans chacune des copies du graphe de base ; la coloration peut être quelconque. Les couplages arbitraires élargissent ce cas. Le graphe à décalages nuls est un réseau invariant autorisé (énergie uniforme), éventuellement trivial à contracter par un autre algorithme : ce n'est pas un exemple de difficulté intrinsèque de la fonction. Les paramètres de taille/hauteur et données peuvent être choisis assez grands pour les hypothèses locales ; le résultat est une obstruction topologique indépendante des tenseurs.

## 2. Théorème A : le petit F ne permet pas de sauver une fraction constante par ces paires

Pour une fibre u dans S, notons H_u l'ensemble des hôtes de T choisis par au moins une des F copies. Alors |H_u|<=min(F,|T|). Toute arête active (diagonale ou membre d'une paire compatible avec le merge outward) issue de u doit avoir sa destination dans H_u : la diagonale utilise le choix de son extrémité proche, et la paire utilise le choix de l'autre extrémité proche. Chaque copie a exactement une arête vers chacun des D hôtes voisins. Donc au plus F min(F,|T|) arêtes actives par fibre. Les arêtes sortantes sont comptées une seule fois. Le nombre total d'arêtes actives est au plus |S| F min(F,|T|) <= n F². Le réseau possède nDF/2 arêtes de même énergie y². Ainsi la fraction d'énergie active est <= min(1,2F/D). Une réduction garantie d'une fraction eta>0 de l'énergie obtenue uniquement sur les arêtes actives, les inactives étant conservées, exige F>=eta D/2. Le résultat ne présuppose pas la partition régulière des indices de Claude, ni une seule permutation des copies. Autoriser des indices qui se chevauchent ne le contourne pas si chaque copie possède un unique hôte dans le merge. Cela ne borne pas un algorithme qui économise également sur les arêtes inactives ou réécrit plusieurs merges simultanément.

## 3. Théorème B : coût du maintien de la capacité des hôtes

Fixons un entier K>=2 et n>=8K. Supposons chaque hôte du merge outward reçoit au plus KF copies, y compris les siennes. Les deux merges conservent au moins n²F/(64 K²) arêtes inactives de largeur y entre hôtes DISTINCTS, indépendamment des couplages et des tenseurs. En fait, si t=|T|, s=n-t et m est le nombre de copies déplacées, le nombre E_ret de ces arêtes satisfait

    E_ret >= F binom(t,2) + max(0, F binom(s,2) - (s-1)m).

Preuve : toutes les F arêtes par paire d'hôtes dans T sont inactives, et restent entre deux hôtes distincts. Pour S, chaque copie déplacée détruit au plus s-1 des F binom(s,2) arêtes dont les deux extrémités auraient été stationnaires. La soustraction peut compter deux fois une arête détruite, ce qui ne compromet pas la minoration. Les arêtes restantes entre deux copies stationnaires sont inactives et non boucles. La capacité impose m<=(K-1)tF. Pour inward, m=0 et la même minoration s'applique.

Si t>=n/(4K), alors t>=2 et binom(t,2)>=t²/4, donnant E_ret>=n²F/(64K²).
Sinon s>3n/4 et m<nF/4. Le second terme vaut au moins (s-1)(Fs/2-m)>=(n/2)(nF/8)=n²F/16. Cela prouve l'affirmation. La même estimation avec K-1 plutôt que K donne E_ret>=n²F/64 pour K=2 et n>=8 : si t>=n/4 on utilise les arêtes de T ; sinon s>3n/4 et m<nF/4.

Raffinement analytique (non nécessaire) : en utilisant x=t/n et binom(t,2)=(t²-t)/2, la borne divisée par F est au moins n² f_K(x)-n/2, où f_K(x)=[x²+max(0,(1-x)(1-(2K-1)x))]/2. Pour x<=1/(2K-1), f_K=(1-2Kx+2Kx²)/2 décroît ; au-delà f_K=x²/2 croît. Donc E_ret>=F(n²/(2(2K-1)²)-n/2). Pas d'affirmation d'optimalité de ce minorant.

Dans la construction publiée sur K_n, chaque hôte T reçoit au plus D floor(F/D)<=F copies de S en plus de ses F copies : K=2 suffit. Ainsi, pour CHAQUE choix de couleur S et CHAQUE merge, degré moyen (sur n hôtes) >=nF/32 pour n>=8, même en ignorant les gadgets actifs. À F>=4(q+1)D cela donne un degré max Omega((q+1)D²) dans cette architecture. La récurrence quadratique n'est donc pas seulement une surestimation grossière de Step 3 : sur cette famille les arêtes que le mécanisme ne touche pas suffisent.

## 4. Tentative distincte : scinder les hôtes après la fusion

Permettons la fusion de faisceaux inactifs parallèles, mais exigeons que leurs bits soient transportés exactement, sans compression signée de ces faisceaux, et que chaque nouveau fil transporte <=3y bits (borne de saving). Il faut au moins E_ret/3 nouveaux fils portant ces bits. Si les hôtes sont scindés en H fragments de degré <=Delta, alors H Delta >=2 E_ret/3. Pour K=2, Delta<=cD, ceci implique H>=nF/(96c) (en utilisant n/D>=1). Ainsi on récupère une fraction constante du nombre de copies initial, au lieu de n hôtes. Le raisonnement ne couvre pas une scission qui élimine ou compresse exactement les fils inactifs par une nouvelle identité algébrique ; c'est précisément le mécanisme manquant. Ne pas traiter la borne comme une impossibilité de cette compression générale.

## 5. Contrôles entiers réellement exécutés

3168 configurations aléatoires reproductibles de couplages et réhébergements, avec K=2,3,4, n=8K,8K+1,12K, F=1,2,4,8 et tous les t ; puis balayage exact n=8..500, tous les t, du minorant K=2. 138387 assertions réussies. Les contrôles portent sur le comptage des arêtes et les inégalités, pas sur l'exécution de la diagonalisation. Script :

```python
from random import Random
from itertools import combinations
from math import comb
r=Random(20261224); checks=0; cases=0
for K in (2,3,4):
 for n in (8*K,8*K+1,12*K):
  for F in (1,2,4,8):
   for t in range(n+1):
    for _ in range(3):
     T=set(r.sample(range(n),t)); S=set(range(n))-T
     avail=[v for v in T for j in range((K-1)*F)]; r.shuffle(avail)
     source=[(u,j) for u in S for j in range(F)]; r.shuffle(source)
     m=r.randrange(min(len(avail),len(source))+1)
     host={(u,j):u for u in range(n) for j in range(F)}
     for a,v in zip(source[:m],avail):host[a]=v
     inactive=0; active_possible=0
     chosen={u:{host[u,j] for j in range(F)}-{u} for u in S}
     for u,v in combinations(range(n),2):
      p=list(range(F));r.shuffle(p)
      for j,k in enumerate(p):
       if (u in T and v in T) or (u in S and v in S and host[u,j]==u and host[v,k]==v): inactive+=1
       if (u in S and v in chosen[u]) or (v in S and u in chosen[v]): active_possible+=1
     s=n-t
     L=F*comb(t,2)+max(0,F*comb(s,2)-max(0,s-1)*m)
     assert inactive>=L;checks+=1
     assert 64*K*K*inactive>=n*n*F;checks+=1
     assert 2*(2*K-1)**2*inactive>=F*(n*n-n*(2*K-1)**2);checks+=1
     assert active_possible<=s*F*min(F,t);checks+=1
     cases+=1
for n in range(8,501):
 for t in range(n+1):
  s=n-t; L=comb(t,2)+max(0,comb(s,2)-max(0,s-1)*min(t,s))
  assert 64*L>=n*n;checks+=1
print(cases,checks)
# 3168 138387
```

## 6. Sources, portée et prochain verrou

Gajesh : https://github.com/Gajesh2007/superlinear-circuit-bounds/tree/3380d1789ba4c56e32ae504e7971a57f5ae09e7e, LICENSE MIT vérifiée, paper1_space_atime_ceiling.tex et paper2_elementary_p_lower_bound.tex récupérés, datés 15 décembre 2026 ; premier revendique des résultats SPACE[O(n)] et ATIME[O(n)], deuxième un langage P et une borne n(log n)^sigma_0 à toute longueur suffisante, réseaux exacts F2. La soumission spécifique 6cec711c03c2c0ed2acd857c193e5049b9487b74 donne encore 422, UUID 71949bec-ddc8-4933-96ca-42263a7ed15f et expressions zero remainder/lane projection recherchés sans source primaire correspondante. Aucun fichier Lean dans l'arbre disponible. Pas de validation du n sqrt(log2 n)/5, ni assimilation des manuscrits à la soumission inaccessible.

Recherche bibliographique ciblée ECCC/arXiv/STOC/FOCS/CCC : Bhattacharjee, Superlinear Circuit Lower Bounds for Element Distinctness v4, 4 décembre 2026, https://www.preprints.org/manuscript/202611.0576 (réseaux exacts, bornes de volume et compromis topologiques) ; CCC 2026, Beyond Bilinear Complexity, https://drops.dagstuhl.de/storage/00lipics/lipics-vol383-ccc2026/html/LIPIcs.CCC.2026.11/LIPIcs.CCC.2026.11.html ; CCC 2026 Efficient Adversaries (barrières) ; Razborov–Rudich ECCC TR94-010 https://eccc.weizmann.ac.il/report/1994/010/ ; Aaronson–Wigderson ECCC TR08-005 https://eccc.weizmann.ac.il/report/2008/005/. Recherches STOC/FOCS peu ciblées dans les résultats, pas de recherche exhaustive. Le comptage de couplages et de ports est élémentaire ; nouveauté de l'application exacte aux deux merges non établie. Aucun franchissement des trois barrières. On ne déduit ni une propriété naturelle des fonctions ni un argument de séparation ; aucune relativisation ou algébrisation générale démontrée. Aucun transfert IPS/EF, les extensions arbitraires peuvent modifier intégralement la topologie. La borne supérieure O(n log n) pour le langage de Claude demeure le plafond indépendant.

Conclusion : ne plus tenter une simple amélioration des indices ou une scission de ports sans nouvelles annulations. Pour avancer, rechercher une réécriture qui s'applique aussi aux faisceaux inactifs, ou des merges à plusieurs destinations et à capacité contrôlée, avec comptabilité exacte du coût des variables auxiliaires et de la conversion aux portes. L'obstruction ici n'est ni un échec de Claude, ni un théorème sur la meilleure compression générale. Elle identifie un verrou structurel dans la tentative de rendre le degré linéaire, et non une amélioration de constante.
