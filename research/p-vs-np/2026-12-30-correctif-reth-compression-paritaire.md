# 30 décembre 2026 — Correctif rETH et seuil exact de compression paritaire

**Statut :** preuve écrite de réductions, non formalisée ; résultat algorithmique dérivé de théorèmes externes annoncés, non recompilés ici ; originalité non établie. Cette note rectifie explicitement l'interprétation de la note matched-provenance du même jour (commit ee332e5630be1559781349ddc0556b82b625af2a). Aucune nouvelle borne générale.

## 1. Correction substantielle
La réduction Unique-3-SAT de la note précédente est conditionnellement correcte mais rETH n'est plus une hypothèse de travail raisonnable sans discuter les résultats d'octobre 2026. OpenAI, *The Exponential Time Hypothesis is False*, révision 25 octobre 2026, https://github.com/openai/math/tree/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026 , annonce un comptage déterministe de k-CNF en temps sous-exponentiel. Claude, *A 2^{o(n)} Time Algorithm for 3-SAT*, https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/eth , Apache-2.0, annonce 2^{O(n log log n / sqrt(log n))}, Lean 4.33.1, MainResults.mainTheorem et ETHIsFalse sur machines de Turing de Mathlib, trois axiomes usuels rapportés. Surtout Mazor–Pass, ECCC TR26-347, 25 novembre 2026, publié 27 novembre, https://eccc.weizmann.ac.il/report/2026/347/ , fournit une autre démonstration annoncée du comptage sous-exponentiel en nombre de clauses. Leur théorème 1 traite le cas à occurrences bornées. Texte du PDF consulté, capture p.1 échouée (site indisponible). Ces résultats, s'ils sont corrects, réfutent aussi rETH. Ne pas traiter une preuve externe non auditée comme certifiée ici. Le théorème conditionnel précédent reste une implication logique, pas une obstruction établie dans le régime actuel.

## 2. Difficulté unique : distinguer coût global et coût local

Modèle auxiliaire : réseau explicite de L facteurs, chacun de largeur au plus d fixée, sur bits reliés par égalités arbitraires. Chaque facteur a une table entière de poids signés de module au plus W fixé. Variables inutilisées comptées si déclarées ; nombre de variables et d'incidences O(L). Une forêt à appariements avec catalogue local borné de la note précédente s'y réduit, via un facteur par règle et égalité. Pas de coefficient conjoint variable dans le présent énoncé. Noter Z la somme signée des produits des facteurs.

**Proposition (réduction linéaire et compression).** Il existe deux 3-CNF F+ et F- à O(L) variables et clauses, constructibles uniformément en temps polynomial, telles que Z=#F+ - #F-. Les constantes dépendent de d,W. Sous le théorème de comptage de Claude ci-dessus, Z est donc calculable en temps 2^{O(L log log L / sqrt(log L))} (hors petits L). En particulier Z/2 admet modulo 1 une représentation à un seul terme, calculé dans ce même budget. La représentation exacte rationnelle, sans passage modulo 1, utilise O(log L) bits d'indices avec le même coût asymptotique par terme. Ce n'est pas le budget quasi linéaire de Stage.

Preuve : pour une affectation x des fils, le poids local w_i(x) est lu dans une table fixe en taille. Ajouter à chaque facteur un entier t_i codé sur ceil(log2(W+1)) bits et vérifier t_i<|w_i(x)|. Il y a précisément |w_i(x)| choix admis, zéro si w_i=0. Calculer le bit de signe local, puis le XOR de tous les signes avec L-1 portes. Les deux circuits vérifient les mêmes égalités et tests, et fixent la parité des signes à 0 ou 1. Ils ont O(L) portes, même si les incidences sont arbitraires : chaque incidence ne contribue qu'un nombre constant de portes. Transformer chaque porte binaire en relation de vérité CNF (au plus quatre clauses de largeur <=3), chaque sortie en clause unitaire. Pour toute affectation des entrées, les variables internes ont une unique extension satisfaisant les relations de portes ; la CNF avec sortie vraie compte donc exactement les entrées admises. Pour x donné, la multiplicité est prod_i |w_i(x)| et la parité fixe son signe. Soustraire les comptes. Le coût d'écrire l'instance explicite est O(L log L) bits, déjà compris dans le temps. Les comptes ont O(L) bits. Pour Z/2 modulo 1, prendre le terme (Z mod 2)*2^{-1}, signe + ou zéro ; la soustraction et l'addition coïncident modulo 2. Pour l'égalité rationnelle exacte, coder un indice j parmi O(L) chiffres du module de Z et renvoyer sign(Z)*bit_j(|Z|)*2^{j-1}. Les indices hors plage contribuent zéro ; l'exposant dyadique est 1-j. Toutes les valeurs et signes sont calculés, jamais supposés gratuits. Fin.

Variante : pour une forêt explicite à catalogue plus grand, soit Q le coût d'un vérificateur de multiplicités, règles et signes, en portes et entrées témoins. Même réduction avec O(Q) clauses/variables. Un coût de construction et de lecture polynomial en Q est requis. Pour Q<=L(log L)^{1/2-epsilon}, epsilon>0 fixé, le théorème annoncé par Claude donne encore 2^{o(L)}. Si Q est polynomial quelconque en L, ce passage à 2^{o(L)} est injustifié. Le modèle général de la note précédente ne bénéficie donc pas automatiquement de la même borne.

## 3. Seuil exact au budget polynomial — conjecture reformulée

Pour la classe explicite à tables bornées ci-dessus contenant les gadgets 0/1 d'égalité et de clauses, les deux affirmations sont équivalentes :
(A) compilateur uniforme pour Z/2 modulo 1 à erreur <=1/8, à b=O(log L) bits d'indices, construction et calcul d'un terme (signe dans {-1,0,1}, exposant entier écrit en binaire) en temps polynomial en la taille de l'instance ;
(B) P=⊕P, où ⊕P désigne les langages décidés par parité du nombre de chemins acceptants.

A=>B : encoder une 3-CNF en facteurs de clauses et égalités de fan-out (chaînes ternaires, O(n+m) facteurs). Bijection avec ses affectations satisfaisantes, Z=#SAT. Énumérer au plus 2^b termes (polynomial), tronquer les exposants à T=b+4 et retirer les termes entiers ; la queue totale vaut au plus 1/32. Calculer modulo 2^T, puis distinguer 0 et 1/2 à distance totale <=5/32. Cela décide ⊕3SAT, complet pour ⊕P par réduction de Cook-Levin parcimonieuse. B=>A : la construction F+,F- donne la parité de Z en temps polynomial, puis un seul terme exact. Fin. Par Valiant–Vazirani, B entraînerait NP=RP (isolation avec probabilité inverse-polynomiale, vérification de la parité, aucune fausse acceptation d'une instance insatisfiable). Ne pas confondre NP=RP avec P=NP.

Version quantitative : remplacer polynomial par un temps unique uniforme 2^{L^{o(1)}} et b=O(log L) par b=L^{o(1)} donne l'équivalence avec un algorithme de parité 3-SAT en temps 2^{L^{o(1)}} où L mesure n+m. Les deux réductions ont taille linéaire en nombre de clauses/variables. Cette classe de temps est stable par multiplication polynomiale et remplacement L par CL ; un seul algorithme doit satisfaire le régime, pas une famille d'algorithmes avec constantes dépendantes de l'exposant. Le calcul du bit de parité par les nouvelles bornes 2^{o(L)} ne donne pas 2^{L^{o(1)}}. Inversement, aucune impossibilité de ce dernier régime n'est établie ici.

**Verrou précis :** pour viser l_J 2^{o(J)} portes par terme et b=2^{o(J)} avec log L=Theta(J), il faut une méthode structurelle préservant les dépendances, pas seulement une contraction 2^{o(L)}. Même le cas arbitraire modulo 1 avec coût global polynomial serait équivalent à P=⊕P. L'algorithme de comptage est une tentative non équivalente à celle des histogrammes : il conserve les incidences, mais son coût par terme est trop élevé. La conjecture de fermeture des historiques réellement atteignables par saving, rehost, reset reste distincte ; ces réseaux ne sont pas prouvés capables d'encoder une 3-CNF arbitraire à coût comparable. La compression ne garantit ni une représentation équivariante, ni le nombre de morceaux, ni la description universelle de Halving. Elle ne s'étend pas aux identités polynomiales formelles d'IPS ni aux extensions arbitraires d'EF.

## 4. Test exact réellement exécuté
Python 3, seed 30122026 : 120 réseaux à deux tables binaires signées, poids entre -3 et 3, appariement uniforme aléatoire des quatre ports, énumération de tous les bits de ports et des deux multiplicateurs 0..3 ; 1426 affectations de multiplicité acceptées au total. Comparaison exacte Z=P-M, congruence Z=P+M modulo 2, reconstruction des chiffres signés sur 6 bits. Toutes assertions réussies. Le code ci-dessous reproduit le test ; il teste la multiplicité, pas les temps asymptotiques ni la conversion CNF.

```python
import itertools, random
r=random.Random(30122026)
count=0
for _ in range(120):
    ports=list(range(4)); r.shuffle(ports)
    pairs=list(zip(ports[::2],ports[1::2]))
    tab=[[r.randint(-3,3) for _ in range(4)] for _ in range(2)]
    z=p=m=0
    for x in itertools.product(range(2),repeat=4):
        if any(x[a]!=x[b] for a,b in pairs): continue
        w=[tab[i][2*x[2*i]+x[2*i+1]] for i in range(2)]
        z+=w[0]*w[1]
        for t in itertools.product(range(4),repeat=2):
            if all(t[i]<abs(w[i]) for i in range(2)):
                if (w[0]<0)^(w[1]<0): m+=1
                else: p+=1
                count+=1
    assert z==p-m and z%2==(p+m)%2
    assert sum((-1 if z<0 else 1)*((abs(z)>>j)&1)*(1<<j)
               for j in range(6))==z
assert count==1426
```

## 5. Provenance et audit de continuité
Tête initiale ee332e5630be1559781349ddc0556b82b625af2a. Mission de la consigne relue ; inventaire du journal et note précédente relus, pas l'intégralité des nombreuses notes historiques. README et docs/complexity consultés. Quatre sources Lean intégralement relues (blobs identiques à la note précédente) ; commit cee50932184204f31f5347b1e4234f3611c56a98 retrouvé et diff relu. Aucun de ces résultats ne prouve de compression générale.

Claude 000139 : version a9d52cd52f439085d5bcb306a8c318cd258878e9, https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits ; licence MIT ou CC0-1.0, exceptions de tiers (README et licences relus). Les sept TeX récupérés, lecture ciblée de leurs définitions et coûts ; invariant précise taille par site et sommation globale sur tau, Stage charge et degré 128, Conversion coût des lookups. PDF direct inaccessible via web, pas de contrôle visuel. Lean Main, DataMovement, Predictors, Language relus (blobs inchangés), chaîne de théorèmes et dichotomie translation/lookup vérifiées au niveau du texte. README Lean annonce 4.34.1 et propext, Classical.choice, Quot.sound ; ce n'est pas un audit transitif ni une compilation indépendante. lean et lake absents de PATH. Pas de preuve Lean nouvelle. La borne Claude annoncée est pour P, n(log n)^c, c>0 non précisé ; la tâche de réordonnancement a un plafond O(n log n) dans le modèle approprié.

Gajesh2007 : commit 6cec711c03c2c0ed2acd857c193e5049b9487b74, https://github.com/Layr-Labs/circuitbreaker-llm-verifier/commit/6cec711c03c2c0ed2acd857c193e5049b9487b74 , huit fichiers MD/JSON, aucun Lean dans le diff. bound.json et submission.json récupérés, compression/diagonal/transfer/walks relus partiellement. Submission 71949bec-ddc8-4933-96ca-42263a7ed15f du 15 décembre, identifiant repris de la note précédente ; lien PR 1152 inaccessible par web cette fois. Borne annoncée N sqrt(log2 N)/5 pour un langage NP total sur longueur réelle N, programme floor sqrt N, B2 une sortie, reste vide=0, endpoint lane=1 ; cela ne signifie pas un exposant polynomial >1. Le minorant interne de H_M est conditionné à l'existence des graphes de walks, et le transfert est conditionnel sur l'hypothèse de petit circuit et le modèle de tables. Ne pas valider la chaîne sur un score. Licence non confirmée, aucune copie de preuve tierce. Les deux bornes quasi linéaires sont compatibles avec P=NP.

Antériorités : Valiant–Vazirani STOC 1985/TCS 1986 (isolation), Calabro et al. CCC 2003 (Unique k-SAT, antécédent rETH devenu problématique), Markov–Shi arXiv:quant-ph/0511069 (contraction), Grochow–Pitassi FOCS 2014/ECCC TR14-052 (IPS), Santhanam–Tzameret ECCC TR21-138 (diagonalisation de formules de minorants), Razborov–Rudich STOC 1994/ECCC TR94-010. Le comptage via gadgets et la réduction parcimonieuse sont classiques ; l'intérêt ici est la rectification du régime de coûts et du seuil de compression du projet, non une prétention de nouveauté mondiale. Aucune propriété naturelle large de tables de vérité n'est proposée. Les réductions utilisent des portes locales explicitement décrites et ne démontrent pas un dépassement des barrières de relativisation ou d'algébrisation. Aucun transfert IPS/EF général, aucun minorant superpolynomial obtenu.
