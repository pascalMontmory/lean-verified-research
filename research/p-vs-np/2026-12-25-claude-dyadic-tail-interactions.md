# 25 décembre 2026 — Interaction des queues dyadiques : calcul exact de la phase à grande échelle

Statut : démonstration mathématique écrite ci-dessous, non vérifiée par Lean ; nouveauté bibliographique non établie. Prose originale CC BY 4.0, script original Apache-2.0 selon LICENSING.md. Suite de 6555ba93c51547583d752017b9b5c21e59502a7d. Note hors catalogue formel. Aucun nouveau minorant de circuits décisionnels.

## Difficulté unique

La note précédente calcule les bits faibles d'un coefficient conjoint à coût soft-O(b^(c+1) log L). Mais la conversion en valeur dyadique peut demander tau=Theta(L) bits. Chercher une condition spécifique aux facteurs du croisement permettant le calcul de C/2^tau modulo 1 à coût quasi linéaire sans supprimer les corrélations de directions indépendantes. Ne pas répéter l'obstruction de troncature générale du 24 décembre (qui donne déjà des inclusions de classes de comptage).

## Théorème (preuve écrite)

Fixer c>=2 et un catalogue fini de polynômes entiers Q_i(z_1,...,z_c), de degrés et coefficients constants. Pour 0<=m_i,u_j,h_j<=L, 1<=tau<=L (ou tous bornés par une constante fois L), poser

    P(z)=prod_i Q_i(z)^m_i,
    C=[z^h] P(z) prod_j ((1-z_j)(1-2z_j)^u_j)^(-1),
    D_j=sum_i m_i deg_j Q_i, s_j=h_j-D_j+1.

Convention Q^0=1 ; un Q_i nul de multiplicité positive donne C=0, à traiter avant tout calcul. Supposer tous les s_j>=1. Pour un paramètre b>=0 fixé, supposer que la somme des deux plus petits s_j vaut au moins tau-b. Alors le résidu C modulo 2^tau, donc la phase C/2^tau modulo 1 EXACTE, est calculable par des circuits booléens déterministes de fan-in borné, uniformément constructibles en temps polynomial en L+b+1, de taille

    soft-O(L + (b+1)^(c+1)).

On peut supposer b<=tau. Les constantes dépendent de c et du catalogue, les facteurs polylogarithmiques sont supprimés. Même si tau=Theta(L), le coût est quasi linéaire quand b<=L^(1/(c+1)). Si b=0 les interactions de deux axes ou plus sont nulles modulo 2^tau. Les axes n'ont pas besoin d'avoir des directions de corrélation communes. Ce n'est pas une évaluation entière générale ni une extraction du signe et de tous les bits de la valeur absolue. La borne est pour une phase locale, avec scale donnée, non pour la somme complète ni pour une nouvelle étape de Stage.

## Preuve

1. Définir les fonctionnelles sur z_j de degré au plus D_j :

    L_j f=[z_j^h_j] f/((1-z_j)(1-2z_j)^u_j),
    A_j f=(-1)^u_j f(1).
    
Pour 0<=e<=D_j, B(u,k)=binom(u+k-1,k) si u>=1, et B(0,k)=[k=0]. Alors L_j(z^e)=sum_(k=0)^(h_j-e) 2^k B(u_j,k). Dans Z_2 la somme complète de la série négative binomiale est (1-2)^(-u_j)=(-1)^u_j (u=0 compris). Ainsi A_j-L_j=2^s_j T_j, où T_j est une fonctionnelle entière (la différence d'entiers est divisible par 2^s_j). Pour e=D_j-d,

    T_j(z^(D_j-d))=sum_(r>=d) 2^r B(u_j,s_j+r) dans Z_2.

En particulier, modulo 2^t, seuls les d<t et d<=r<t comptent. La série 2-adique est justifiée par valuation croissante des termes, indépendamment de leurs signes après multiplication par les coefficients de P. Cela calcule l'entier T_j modulo 2^t.

2. Développer les fonctionnelles commutantes L_j=A_j-2^s_j T_j sur les différents axes. Pour S inclus dans [c], écrire s(S)=sum_(j in S)s_j. On obtient exactement dans Z :

    C=sum_S (-1)^|S| 2^s(S) (-1)^(sum_(j notin S)u_j)
       (prod_(j in S) T_j) P(z_S,1).

Le terme vide est le produit des Q_i(1,...,1)^m_i avec le signe global. Les termes singleton sont évaluables en soft-O(L) chacun par coefficient univarié, voir point 4. Pour |S|>=2, s(S)>=tau-b ; si s(S)>=tau le terme disparaît. Sinon sa contribution nécessite seulement t=tau-s(S)<=b bits du coefficient entier T_S. On peut utiliser partout b bits et réduire au module requis après le décalage. Pour b=0, aucun calcul mixte n'est nécessaire.

3. Pour chaque S mixte actif, inverser les exposants sur ses axes autour de D_j (degré majorant, non degré après spécialisation) :

    P_S^*(z_S)=(prod_(j in S) z_j^D_j) P(z_S^(-1),1)
              =prod_i ( (prod_(j in S)z_j^deg_j Q_i) Q_i(z_S^(-1),1) )^m_i.

Chaque facteur reste un polynôme d'un catalogue fini. Même si une spécialisation annule le terme dominant ou tout le facteur, le degré majorant n'est pas recalculé. Calculer P_S^* dans Z/(2^b)[z_S]/(z_j^b : j in S). Il contient O(b^|S|) coefficients. Par exponentiation binaire et multiplication polynomiale par encodage de Kronecker (base d'exposants 2b, base binaire suffisante pour tous les produits et sommes de coefficients avant réduction), coût soft-O(b^(|S|+1) log(L+2)). Le signe des coefficients est conservé par réduction modulo 2^b. Les facteurs nuls ou d'exposant zéro sont traités sans division.

Calculer les poids W_j(d)=sum_(r=d)^(b-1)2^r B(u_j,s_j+r) mod 2^b, d=0,...,b-1. Pour u_j=0, ils valent zéro car s_j>=1. Sinon calculer exactement B(u_j,s_j) via trois factorielles et division exacte ; arbre équilibré de produits d'entiers <=O(L+b), tailles binaires totales soft-O(L+b) à chaque niveau. Conserver sa valuation et sa partie impaire modulo 2^b. Passer de B_r=B(u,s+r) à B_(r+1)=B_r*(u+s+r)/(s+r+1), en mettant à jour séparément la valuation et les unités impaires (inverse mod 2^b, Newton ou Euclide rapide). Ne jamais déduire une division paire d'un résidu déjà tronqué. Les b mises à jour et les sommes suffixes coûtent soft-O(b^2+L). Les poids permettent le produit scalaire

    T_S(P(z_S,1)) = sum_(d in [0,b)^S) [z^d]P_S^* prod_(j in S) W_j(d) mod 2^b.

Le coût est soft-O(b^(|S|+1)), sans développement de la zone centrale du polynôme. Il reste un nombre fixe 2^c de termes. Les décalages et additions modulo 2^tau se font en soft-O(L+b) portes par terme, avec registres de taille fixée et masques.

4. Coût des termes vides et singleton. Pour S={j}, ne pas calculer le quotient T_j : calculer directement 2^s_j T_j=A_j-L_j en évaluant les autres variables à 1. Le coefficient L_j est univarié et appartient à un catalogue fini de facteurs spécialisés et aux deux facteurs rationnels 1-z et 1-2z. Ecarter facteurs nuls actifs et extraire les monômes de valuation initiale. Pour les facteurs restants p_i(z) de terme constant non nul et puissances a_i (négatives uniquement pour les unités de terme constant 1), f=prod p_i^a_i vérifie U f'=V f, U=prod p_i, V=sum a_i (U/p_i)p_i'. U_0 non nul, dimensions de la récurrence constantes, entrées entières O(log L) bits et dénominateur commun (t+1)U_0. Le produit équilibré des O(L) matrices entières et de leurs dénominateurs a longueur binaire totale O(L log(L+2)) par niveau ; division exacte à la fin, initialisation par produit des puissances des constantes. Si indice après extraction négatif, résultat zéro. Voir la note ea72866834633f84835b3fa51afb0f6e61ad0136. Les circuits de multiplication/division quasi linéaire de Reif–Tate (STOC 1989/SIAM J Comput 1990 DOI 10.1137/0219064) donnent soft-O(L). Tous les choix dépendant des exposants sont des masques ; c et catalogue fixes permettent préallocation et déroulement polynomial. On ne compte pas les grandes opérations arithmétiques comme une seule porte. Cela démontre la borne annoncée.

## Deux tentatives non équivalentes mises en échec

A. Omettre systématiquement les termes mixtes après les évaluations à 1, même dans la zone h>=D. Prendre P=1+zw, u_z=u_w=1 et h,k>=1. D_z=D_w=1, s_z=h, s_w=k. Comme B(1,r)=1, les queues normalisées de z^1 et z^0 valent respectivement -1 et -2 dans Z_2. L'interaction double T_z T_w(P)=1+4=5, impaire. À tau=h+k+1, le terme mixte a exactement la phase 1/2 modulo 1. La borne s(S)>=tau est donc optimale pour supprimer sans calcul ces interactions sur le catalogue contenant 1+zw. Ce facteur a été réalisé localement dans les tests de la note joint-coefficient-synchronization ; sa présence conjointe avec les marges imposées dans un historique complet de saving n'est pas prouvée.

B. Postuler que la zone de queue est automatique pour les vrais facteurs de croisement. Dans la représentation A de la note first-saving-coefficient-normalization (u=floor(3N/16), h=floor(21N/64)-u, facteur local iota-z alpha), les bits (a,a',b,b')=(0,1,0,1) donnent iota=0, alpha=-1, donc le facteur z. Répéter cette configuration N fois donne P=z^N, D=N>h et C=0. L'évaluation à 1 est non nulle. L'hypothèse h>=D est donc fausse même pour des entrées admissibles du facteur isolé, sans réseau général ni table arbitraire. On pourrait extraire le monôme et reconnaître ici zéro ; ce contre-exemple réfute seulement l'hypothèse automatique, pas la possibilité d'une autre décomposition économique. Il ne prouve pas une borne de complexité.

Exemple non séparable couvert mathématiquement : P=(1+zw)^m(z+w)^m, h_z=h_w=3m, u_z=u_w=1, tau=2m+2. Alors D_z=D_w=2m, s_z=s_w=m+1 et toutes les interactions mixtes sont entières après division ; tau croît linéairement en m. Le coefficient exact de la phase reste déterminé par les deux corrections univariées et le terme vide. Il s'agit d'une famille du catalogue abstrait et non d'une preuve de sa réalisation comme branche effective de saving.

## Tests exacts réellement exécutés

Python 3.13.5 avec -W error, graine 20261225. Script claude_dyadic_tail_test.py : 480 coefficients conjoints avec c=1..4, signes, facteurs nuls, u=0, multiplicités variables ; 3120 vérifications de divisibilité des sous-ensembles ; 628 interactions mixtes actives vérifiées modulo 2^b contre une expansion indépendante ; 3744 suites de binomiaux comparées à math.comb ; 400 tests de la demi-unité exactement à la frontière ; 94 régressions sur le facteur z isolé (N=7..100). Toutes les assertions ont réussi. Les comptages se recouvrent, ils ne sont pas un nombre d'expériences indépendantes. Le script utilise l'expansion de référence pour les singletons et le terme vide : il ne valide pas le coût asymptotique de la récurrence, ni une synthèse de circuits, ni Stage.

## Conjecture non validée / verrou précis

Dans les historiques issus de start, peut-on décomposer chaque coefficient de la première étape (puis après J stages) en un nombre 2^o(J) de morceaux, chacun soit univarié à coût quasi linéaire, soit doté d'un certificat de valuation de ses INTERACTIONS tel que, pour le scale résiduel tau et toute interaction mixte non nulle, tau-s(S)<=l^(1/(c+1)) ? Les grandes échelles sont permises ; le contrôle porte sur l'écart de précision après extraction du facteur dyadique. Il faut préserver les coefficients extérieurs et toutes les annulations modulo 1, y compris les carries entre termes et les indices internalisés. La borne de cette note n'établit pas l'existence de cette décomposition ; elle ne traite pas la zone centrale h<D. La normalisation reset dans networks.tex est une décomposition signe-valeur absolue par bits avec exponent affine global et suppression des exponents <=0 ; calculer une phase locale à scale donné ne remplace pas directement cette opération. En particulier, une phase pour tau=O(l) ne suffit pas à contrôler un exponent global beaucoup plus grand, ni le nombre et le coût des branches de Stage. L'objectif soft-O(n_J l_J 2^o(J)) et un minorant super-quasi-linéaire restent hors d'atteinte.

## Audit et provenance (session courante)

Dépôt personnel : branche research/p-vs-np exclusivement, tête initiale 6555ba93c51547583d752017b9b5c21e59502a7d ; README.md, docs/complexity.md, LICENSING.md relus ; liste du journal récupérée, relecture ciblée des six notes liées à la normalisation et à la précision ; journal historique non exhaustivement relu. Commit cee50932184204f31f5347b1e4234f3611c56a98 retrouvé et diff lu. Modules lean/Complexity DirectionObstruction cd142f560d90b36500a2729513aeccdc863dcef1, AdaptiveBranchCounterexample 581edc2793977fddac45297f441c8e1f24930e99, TransferEncodingObstructions 187268314042a664080c447f4dc2a140f13afde6, SparseZeroCutoff c5e8b46b2417942218a5327c97db716f0b132544 relus en entier. Ils ne donnent pas de borne générale ; cette construction ne remplace pas un transcript adaptatif par une branche figée et n'utilise ni test de direction statique ni étiquetage altérant la cancellation. Le dépôt rapporte Lean 4.8.0, non recompilé ici.

Claude : https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits, README racine MIT ou CC0 1.0, hors matériau tiers. Sources TeX diagonal, crossing, saving, invariant, halving, conversion, context récupérées et relues de manière ciblée ; networks.tex blob 3fe90866692009ddb6cf5f153a50506f47e14364, start et reset relus en entier. conversion.tex blob 89bd6ff5b882c7079ed35564f19dd0308d0e32d9 : précision réelle 2^(-Gamma0) par terme ; pas une hypothèse de calcul des chiffres individuels. Main.lean 27beba2cb492c7ade3aecbf3b598063ac65009b5, DataMovement.lean 77648d81edb1bdabe6f4c1bf9123960d0dddffc2, Predictors.lean b3baa77183f7866417de4e35420002ae51f16b71, Language.lean d11ad80cc80abcf0b684f9e1ded4d5f83c77082b récupérés (lecture intégrale des petits fichiers, ciblée pour Predictors). Le premier embranchement est Stage ou non : Stage suit conditionnellement des translations bon marché, puis le lookup bon marché permettrait Halving interdit. La réduction des prédicteurs fait croître l'adresse comme L^J à coût L^k (k indépendant de J fixé), avec quantificateurs de longueurs ; le passage au langage P prend la moitié de l'exposant. Le README Lean annonce 4.34.1 et trois axiomes standard propext, Classical.choice, Quot.sound, et des changements par rapport au papier. Pas d'audit transitif ni de compilation : lean/lake/elan absents du runtime. PDF inaccessible via les URLs raw/blob consultées. La note prétend n(log n)^c pour un langage P et fan-in 2, pas P!=NP ; la note context précise que la tâche a une borne supérieure O(n log n), donc changer de problème est nécessaire pour n^(1+epsilon).

Gajesh : recherche web renouvelée UUID 71949bec-ddc8-4933-96ca-42263a7ed15f, SHA 6cec711c03c2c0ed2acd857c193e5049b9487b74, zero remainder, lane projection ; pas de source primaire exacte. API GitHub retourne 422 dans superlinear-circuit-bounds. Version distincte https://github.com/Gajesh2007/superlinear-circuit-bounds/tree/3380d1789ba4c56e32ae504e7971a57f5ae09e7e, MIT, copyright Gajesh Naik ; README et TeX paper1 blob 5dfdc2ff43a1ec7081ce6e03e3e2a6f081f0fe29 et paper2 blob 8cd70856eaa3c862761f09e7e311d5947043501d récupérés. Le README mentionne explicitement zero subtractive remainder dans une conséquence en puissances de log log n, pas la borne n sqrt(log2 n)/5 de la soumission exacte. Le papier 2 revendique L_joint dans P, exposant existentiel sigma_0>0, B2, et lane packing ; la parité sur F2 après fixation des historiques/labels n'est pas notre calcul modulo 2^tau. Le papier 1 revendique des bornes SPACE[O(n)]/ATIME[O(n)], qui ne donnent pas automatiquement une langue P ni NP. Aucun Lean identifié dans la version distincte lors des audits antérieurs ; arborescence non réinspectée intégralement ici. Valid ne vaut pas preuve. Aucune validation indépendante de ces revendications.

Antériorités : Rowland–Yassawi arXiv:1310.8635, arXiv:2408.00750 ; Bostan–Lairez–Salvy arXiv:1510.07487 ; Granville, Binomial coefficients modulo prime powers (https://www.cecm.sfu.ca/organics/papers/granville/paper/binomial/html/node4-an.shtml), valuations et unités classiques ; Reif–Tate STOC 1989/SIAM 1990 (abstract et pages indexées, PDF complet inaccessible cette fois). La décomposition de fonctionnelles et les queues 2-adiques sont des outils classiques ; aucune priorité établie pour ce critère et sa combinaison avec le catalogue des croisements. Recherche ciblée ECCC/arXiv et références STOC/FOCS/CCC : Santhanam–Tzameret STOC 2021/ECCC TR21-138, Grochow–Pitassi FOCS 2014/ECCC TR14-052, Forbes–Shpilka–Tzameret–Wigderson CCC 2016 DOI 10.4230/LIPIcs.CCC.2016.32. Aucun transfert vers IPS/Extended Frege avec extensions arbitraires : catalogue et valuation non stables sous substitutions libres. Baker–Gill–Solovay 1975, Razborov–Rudich ECCC TR94-010, Aaronson–Wigderson STOC 2008/ECCC TR08-005 : aucune séparation ni propriété de non-relativisation/non-algébrisation ni franchissement des preuves naturelles démontré. Aucune preuve non auditée importée. Aucun e-mail.
