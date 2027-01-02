# 2 janvier 2027 — Relèvement 2-local de la couverture laminaire et limite de l'approximation réelle modulo 1

Statut : preuve écrite, non compilée en Lean ; tests rationnels finis exécutés séparément ; nouveauté internationale non établie. Note cumulative hors catalogue formel, texte original CC BY 4.0. Parent observé f48e179240fc69cfbe9ca022f03148ac88809b66. Difficulté unique : passer de la somme exacte sur un corps (Gajesh) à la congruence dyadique modulo les entiers (Claude), sans supposer que les termes se réduisent individuellement modulo 2.

## 1. Théorème

Soit W le tenseur produit des égalités de D bits demandés entre un ensemble fini de sites, avec ports séparés. Une famille non vide de coupures C est laminaire (ensembles disjoints ou emboîtés). D_C compte les bits de demande traversant C. Soient T_j des tenseurs rationnels de même format, j=1..K, réalisés par des réseaux de fils binaires de capacité S_j(C) à chaque coupe ; les cartes locales sont rationnelles, arbitraires, éventuellement non fonctionnelles. Hypothèse nouvelle :

    sum_j T_j = W/2 + Z, Z entier entrée par entrée.

Les T_j peuvent avoir des pôles dyadiques individuels qui s'annulent dans la somme. Alors

    sum_j min_C (rank_Q(flat_C T_j)/2^D_C) >= 1,
    sum_j 2^(-max_C(D_C-S_j(C))) >= 1.

Plus généralement, 2 sum_j T_j - W peut appartenir à 2R entrée par entrée, R=Z_(2)={rationnels à dénominateur impair}, sans être entier. Même preuve pour R=Z_(p), p premier, avec congruence de sum_j p T_j à W modulo p. La base du nombre de ports binaires reste 2, pas p.

Ce résultat étend le lemme laminaire du 27 décembre 2026 à la congruence exacte, et les conséquences de la note mass-conserving-cuts du 2 janvier. Il ne concerne pas une approximation réelle de tolérance arbitraire.

## 2. Preuve écrite

Lemme de relèvement. Soit U un sous-espace de Q^m de dimension t. Le réseau L=U∩R^m admet une base de t vecteurs à coordonnées dans R dont les réductions modulo 2 sont indépendantes. Preuve constructive : choisir un vecteur non nul de U, diviser par une coordonnée de valuation 2-adique minimale. Le vecteur obtenu est primitif et possède une coordonnée égale à 1. Scinder U selon cette coordonnée : U=Qv⊕U', U' de coordonnée nulle. Pour x dans L, x-x_i v appartient à U'∩R^m, donc la scission vaut aussi sur R. Induction sur t. Les réductions sont indépendantes par les coordonnées pivots successives.

Fixer un ordre de la base ambiante par poids croissant. Dans la réduction modulo 2 de L, choisir par élimination les pivots les plus hauts, avec sous-matrice pivot identité. Les opérations se relèvent à R : échange, division par un coefficient impair au sens 2-local, soustractions. On obtient une base b_i de U telle que b_i(p_j)=delta_ij, et dont les coefficients modulo 2 au-dessus de son pivot sont nuls. Définir P x=x-sum_i x_(p_i) b_i. Alors P(U)=0 EXACTEMENT sur Q, P a ses coefficients dans R et sa réduction modulo 2 est triangulaire non croissante en poids. Elle fixe les non-pivots et est identité sur tout bloc de poids dépourvu de pivots. Le relèvement réel n'est pas nécessairement triangulaire : c'est sa réduction qui l'est. Exemple U=Q(1,2), ordre 0<1 ; P(1,0)=(0,-2) peut augmenter le poids sur Q, mais pas modulo 2. La projection ordinaire au pivot le plus haut introduirait 1/2 et perdrait la congruence.

Pour appliquer le lemme, supposer que la première inégalité du théorème est fausse. Assigner chaque terme à une coupure minimisant le ratio. Orienter chaque bit de demande e, lui attribuer le poids 2^e, puis définir le poids d'une base locale comme somme des valeurs des bits incidents avec signe à l'origine et signe opposé à la destination. Les bases cohérentes de W ont poids global zéro. A une coupure C leurs 2^D_C poids de sous-tuple sont distincts et équiprobables (les bits internes s'annulent et la plus grande puissance de 2 domine toutes les plus petites).

Traiter les C par inclusion croissante. Les projecteurs déjà appliqués sont d'un seul côté de la nouvelle coupure ; ils n'augmentent donc pas le rang sur Q des termes courants. Soit U_C la somme des images-colonnes des termes courants assignés à C. Sa dimension est au plus la somme des rangs initiaux assignés. Appliquer le projecteur 2-local du lemme à la base de C de TOUS les termes. Il annihile exactement les termes assignés, conserve les annihilations antérieures et préserve toute congruence sur R des sommes. Appeler mauvais les poids des pivots. La proportion des bases cohérentes de W de mauvais poids à C est au plus dim U_C/2^D_C. L'union de ces événements a proportion strictement inférieure à 1. Choisir une base cohérente x évitant tous les mauvais poids.

Appliquer la même succession de projecteurs à 2 sum_j T_j = W+2Z. Même si 2T_j n'est pas dans R individuellement, la somme l'est, et les projecteurs sont R-linéaires. Modulo 2 on applique donc leurs réductions à W. Aucun poids global positif n'est créé. Le coefficient de x (poids zéro) reste 1 à chaque étape : une contribution de poids zéro ne provient que du même poids global, et le bloc de poids cible à C est identité. A la fin le côté somme est exactement nul sur Q, tandis que le coefficient de x de son image réduite vaut 1. Contradiction. Enfin fixer les S_j(C) bits des fils traversant la coupure donne au plus 2^S_j(C) produits séparables. QED.

Le résultat n'est pas une réduction terme à terme ni un ensemble de bornes statiques indépendantes : les projecteurs sont choisis successivement sur les images courantes, sur Q, et ne conservent les poids qu'après réduction. Il n'exige aucune borne de hauteur des termes, mais exige une congruence exacte de la somme.

## 3. Contre-exemple à une stabilité réelle sans contrôle de hauteur

Pour un entier L>=1, B=2^L, reprendre les poids locaux w_v(x_v) de la preuve. Poser

    A(x) = (1/2) B^(sum_v w_v(x_v)).

C'est UN produit de facteurs locaux rationnels, sans aucune communication de données. Le poids total est entier ; il est zéro si et seulement si tous les bits de demande sont cohérents (unicité des sommes de puissances de 2 avec coefficients -1,0,1). Si ce poids est positif A est entier ; s'il est négatif 0<A<=1/(2B). Donc

    dist(A(x)-W(x)/2, Z) <= 2^(-L-1) pour tout x.

En particulier une seule branche sans fil approche arbitrairement bien, modulo 1, n'importe quel produit fini d'égalités. Ceci n'est pas une approximation ordinaire dans Q ou R, et ne contredit pas le théorème. Pour expliciter les nombres entiers locaux, poser b_v somme des poids des bits entrants au site v. Alors w_v+b_v>=0 et sum b_v=2^D-1. Prendre facteurs entiers B^(w_v+b_v) et normalisation 2^(-h), h=1+L(2^D-1). Aucun coût de fabrication de ces facteurs n'est prétendu faible. Les exposants peuvent être exponentiels en D. Sur une seule demande de D bits, la matrice est B^(i-j)/2, 0<=i,j<2^D ; hors diagonale, une partie est entière et l'autre est très petite. La borne de couverture serait violée si on remplaçait la congruence exacte par cette approximation.

Pour des sommes sur une grille 2^(-h)Z avec h>=1, une erreur modulo 1 strictement inférieure à 2^(-h) force une congruence exacte et permet le théorème. Mais l'erreur 2^(-k) de Halving n'est pas en général sous cette grille : invariant.tex autorise tau jusqu'à 2^w-1. Dans la diagonale w=64n, k>=7n ; le texte n'impose pas h<k. Le simple passage de l'ordre réel à la valuation est invalide.

Conjecture non validée : pour une demande de D bits et h<=D^2, une somme dyadique A=2^(-h) M avec M entier, rank_Q(M)<=2^(D/2), |M_ij|<=2^(D^2), ne peut pas approcher W/2 modulo 1 avec erreur <=2^(-D) pour tous les D suffisamment grands. C'est une cible intermédiaire précise de robustesse à hauteur contrôlée, pas un minorant IPS/EF et pas une conjecture déjà démontrée. Chercher ensuite une version laminaire qui facture la hauteur réelle et les variables auxiliaires. Ne pas traiter les poids croisés comme laminaires.

## 4. Conséquences et limites

Dans le modèle de masse conservée de la note précédente, la même borne log2 K>=32r(1-sqrt(1-delta)) s'applique si le tenseur de la somme est congru à W/2 modulo Z exactement. La distribution préfixe chargée et la conclusion E_chargee>=E0 se déduisent de la même façon ; les deux résultats restent conditionnés par le budget de masse choisi. Le modèle approché de Claude n'est pas couvert. Le contre-exemple exhibe le prix à analyser : hauteur, coût des circuits locaux et normalisation, pas simplement nombre de fils. Il ne respecte pas nécessairement les contraintes Stage, conversion, invariance ou taille des facteurs. Aucun gain économique ou amplification n'est revendiqué.

IPS : la réduction modulo 2 d'une identité rationnelle exige des coefficients globaux 2-intégraux. Les extensions arbitraires peuvent introduire de nouveaux ports et changer les coupes, et une égalité de fonctions sur des bits n'est pas une identité polynomiale formelle. Aucun transfert arbitraire ni borne générale. P et NP restent distinctes comme classes de définition ; les bornes quasi linéaires annoncées sont compatibles avec P=NP.

## 5. Tests exécutés

Python 3.13.5, fractions exactes, -W error, graine fixe 20270102 (tests générés, non exhaustifs). 300 cas ordonnés à deux coupes sur deux égalités croisées, termes à coefficients dyadiques, 1279 contrôles d'annihilation exacte ou de coefficient survivant modulo 2 ; 3372 évaluations exhaustives d'entrées sur cinq petits graphes de demande et trois valeurs de L. Cas pivot haut pair contrôlé explicitement. Toutes assertions réussies. Script local laminar_dyadic_modular.py SHA256 2b3157e382ab6066b6bd13d75fa438ec4ad2c5bc233d27028de1db1feb49d64c, blob Git calculé d5e99e5bd3ea649a174664ff4024396d27c5aa3c. Tests non substitués à la preuve. Lean/lake/elan absents ; DNS github.com indisponible dans le conteneur, compilation non effectuée.

## 6. Sources, audit et antériorités

Branche research/p-vs-np uniquement. README.fr, README, docs/complexity et quatre modules prescrits relus ; commit cee50932184204f31f5347b1e4234f3611c56a98 (parité adaptative et Nullstellensatz local) relu. Dernière note cumulative et note laminaire du 27 décembre relues ; pas de relecture exhaustive du journal, pas de MISSION.md ou JOURNAL.md identifiés à l'emplacement essayé. Le mandat de la demande fixe la mission.

Claude : https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits ; licences MIT et CC0 vérifiées aux fichiers LICENSE-MIT et LICENSE-CC0. Sept TeX sous tex/ et quatre modules Lean sous lean/Superlinear/ récupérés à ce SHA ; audit ciblé de invariant.tex (Halving et somme universelle), halving.tex (Stage : v>=C0^c5, C0=d0*kappa*ceil(log v), hypothèses de charge), saving.tex (normalisation 2^N), conversion.tex (tables et correction d'erreurs), context.tex. Main.superlinear_bound dépend de no_cheap_data_movement, signed/quantum predictors et Language. README Lean indique uniquement propext, Classical.choice, Quot.sound, Lean 4.34.1 et différences de comptabilité avec le TeX ; c'est la déclaration du dépôt, pas un nouvel audit transitif. PDF tenté via GitHub et raw, inaccessible au rendu ; pas de pages examinées. Résultat annoncé P, n(log n)^c pour tout n assez grand, exact et variantes de prédicteurs. Pas d'importation de preuve non auditée.

Gajesh : https://github.com/Layr-Labs/circuitbreaker-llm-verifier/pull/1152 ; commit https://github.com/Layr-Labs/circuitbreaker-llm-verifier/commit/6cec711c03c2c0ed2acd857c193e5049b9487b74, huit fichiers récupérés à ce SHA. PR fermée ouverte le 15 décembre 2026 à 20:04:21 UTC ; le corps confirme replay 71949bec-ddc8-4933-96ca-42263a7ed15f. bound.json et submission.json : coefficient 1/5, exposant log 1/2, reste vide et lane_endpoint(1), langage NP total et B2 exact non uniforme. geometry.md (1)-(3) sur F2, compression.md (15)-(16), walks.md et diagonal.md (1) conditionnelle aux graphes, transfer.md (certificats existentiels et induction de couverture) consultés. Aucun Lean dans les huit fichiers, licence spécifique non établie (LICENSE à ce SHA non trouvé). L'audit intégral et la preuve de toutes les étapes restent incomplets ; validation de manifeste n'est pas preuve.

Recherche ciblée ECCC/arXiv/STOC/FOCS/CCC : CCC 2026 Asymptotic Rank Speedup Theorems, Revisited https://drops.dagstuhl.de/storage/00lipics/lipics-vol383-ccc2026/html/LIPIcs.CCC.2026.36/LIPIcs.CCC.2026.36.html (dégénérescences algébriques, non identifiées à l'approximation modulo Z) ; CCC 2026 Beyond Bilinear Complexity https://drops.dagstuhl.de/storage/00lipics/lipics-vol383-ccc2026/html/LIPIcs.CCC.2026.11/LIPIcs.CCC.2026.11.html ; Grochow–Pitassi FOCS 2014 https://arxiv.org/abs/1404.3820 ; Chen–Hu–Ren ECCC TR25-184 https://arxiv.org/abs/2511.14038 ; Razborov–Rudich ECCC TR94-010 https://eccc.weizmann.ac.il/report/1994/010/ ; Aaronson–Wigderson STOC 2008 DOI 10.1145/1374376.1374481 ; Baker–Gill–Solovay. La scission d'un réseau saturé sur un anneau de valuation discret est classique ; nouveauté de son application aux sommes laminaires modulo 1 non établie. Aucun franchissement des trois barrières, aucun dépassement des bornes quasi linéaires, aucun résultat P vs NP général.
