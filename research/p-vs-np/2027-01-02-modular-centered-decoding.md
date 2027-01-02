# 2 janvier 2027 — Décodage centré des sommes de lignes modulo 1 : robustesse dyadique à hauteur bornée

Statut : preuve mathématique écrite, non compilée en Lean ; tests finis exacts exécutés ; nouveauté internationale non établie. Note cumulative hors catalogue formel. Texte original CC BY 4.0, script original Apache-2.0 selon LICENSING.md. Parent observé 712d3ea92b155251a4fe0b0d3cef7b3086ca8fb5.

## 1. Difficulté unique et résolution de la conjecture précédente

La note 2027-01-02-laminar-dyadic-congruence.md propose, pour une demande de D bits (N=2^D), d'exclure A=2^(-h)M, M entière de rang rationnel au plus 2^(D/2), h<=D², |M_ij|<=2^(D²), uniformément proche de I_N/2 modulo 1 à erreur 2^(-D).

Cette conjecture est démontrée ci-dessous, sans la borne sur les numérateurs. L'objet intermédiaire est la taille du groupe des sommes de lignes modulo 1 ; ce n'est pas une nouvelle borne par rang statique seul. La preuve reconstruit dynamiquement un mot arbitraire depuis une somme de lignes bruitée et centrée. Elle ne s'appuie ni sur le précédent lemme laminaire ni sur les résultats finis de codage réseau.

## 2. Théorème de décodage

Soit A une matrice réelle N x N, dont les lignes modulo Z appartiennent à un même groupe abélien fini G inclus dans (R/Z)^N. Supposer

    A_ij = (1/2) delta_ij + Z_ij + E_ij,
    Z_ij entier, |E_ij| <= epsilon.

Pour tout m<=N, restreindre à une même liste de m lignes et de m colonnes, avec G_m l'image de G par projection des coordonnées. Si epsilon>0, alors

    |G_m| >= 2^m (1 - 2m exp(-1/(8m epsilon²))).

Plus finement remplacer 2m exp(-1/(8m epsilon²)) par la somme sur j des 2 exp(-1/(8 sum_i E_ij²)) sur les indices choisis, en prenant 0 pour une colonne sans erreur. A epsilon=0, |G_m|>=2^m directement.

Preuve : choisir uniformément X dans {0,1}^m, avec coordonnées indépendantes, et transmettre Y=sum_i X_i A_i modulo 1, restreint aux colonnes choisies. C'est un élément de G_m. Le décodeur connaît E et retranche la constante b_j=(1/2)sum_i E_ij (non dépendante de X). On a

    Y_j - b_j = X_j/2 + sum_i (X_i-1/2) E_ij (mod 1).

Si chaque bruit centré a valeur absolue strictement inférieure à 1/4, le bit X_j est déterminé par le point le plus proche entre 0 et 1/2 sur R/Z. Par Hoeffding, les termes indépendants centrés ont longueurs d'intervalles |E_ij| ; donc la probabilité d'un bruit de valeur absolue >=1/4 est au plus 2 exp(-1/(8 sum_i E_ij²)). L'union sur les m colonnes donne le taux d'échec indiqué. Le décodeur étant une fonction fixe de Y, tous les mots où il réussit ont des images distinctes. Comptage. Aucun calcul des E par un circuit de taille bornée n'est requis : E est fixé par A, et le décodeur sert seulement à prouver l'injectivité sur les bons mots.

Corollaire dyadique : si G est un 2-groupe et 2m exp(-1/(8m epsilon²))<1/2, alors |G|>=2^m, puisque |G| est une puissance de 2 et |G|>=|G_m|>2^(m-1). Pour N=2^D, epsilon<=1/N, N>=64, la condition vaut avec m=N (2N exp(-N/8)<1/2 dès N=64, puis décroît). Donc log2|G|>=N.

## 3. Facturation de la hauteur et des sommes signées

Supposer A=sum_j 2^(-h_j) M_j, M_j matrices entières arbitraires (coefficients négatifs permis), h_j>=0 entiers et r_j=rank_Q(M_j). Les lignes de chaque M_j engendrent un sous-groupe libre de Z^N de rang r_j (ou prendre la forme normale de Smith). Son image dans (Z/2^h_j Z)^N a au plus 2^(h_j r_j) éléments. Le groupe de lignes dyadiques modulo 1 de ce terme, G_j, est isomorphe à cette image. Les lignes de A modulo 1 appartiennent à G=G_1+...+G_K, qui est un 2-groupe et a ordre au plus le produit des ordres des G_j. En particulier, dans le régime précédent,

    sum_j log2 |G_j| >= N,
    sum_j h_j r_j >= N.                                      (1)

On peut remplacer h_j r_j par le budget exact sum_l max(0,h_j-v_2(d_{jl})), où d_{jl} sont les facteurs invariants entiers non nuls de M_j (forme normale de Smith). Le groupe lui-même fournit un invariant sous ajout de matrices à coefficients entiers au terme dyadique.

Pour K=1, h<=D², r<=2^(D/2), (1) contredit D² 2^(D/2)<2^D dès D>=17. La conjecture précédente est donc résolue pour tout D>=17, même sans limite sur |M_ij|. La preuve exploite conjointement la précision modulaire et le nombre de résidus, pas le rang de A-I/2 : les entiers Z_ij peuvent être arbitraires.

Application à UNE coupe C : fixer de façon cohérente les demandes internes aux deux côtés donne une matrice cible I_{2^D_C}. Si, pour chaque terme j, son aplatissement restreint a dénominateur commun 2^h_j et factorise en au plus 2^S_j(C) produits locaux rationnels, on obtient

    sum_j h_j 2^S_j(C) >= 2^D_C

si l'erreur uniforme <=2^(-D_C) et D_C>=6. En particulier pour h_j<=H,

    log2 K + max_j S_j(C) + log2 H >= D_C.

Les fils d'index, y compris les échelles globales, doivent être compris dans la factorisation. Une coupe est fixée ; aucune affirmation de simultanéité laminaire n'est déduite. Pour un terme de réseau binaire exact sur F2, prendre le compte entier des produits locaux 0/1 puis le diviser par 2 : la congruence est exacte, h_j=1, et le nombre de facteurs après fixation des fils est conservé. Ce pont n'identifie pas l'ensemble des géométries de Gajesh aux approximations de Claude.

## 4. Tentative distincte et contre-exemples

Argument déterministe : si m epsilon<1/2, toutes les 2^m sommes de sous-ensembles des m lignes choisies sont distinctes modulo 1. Deux sous-ensembles distincts auraient une différence de coefficients dans {-1,0,1} ; sur une coordonnée où le coefficient vaut +/-1, la phase cible est 1/2 modulo 1 et l'erreur totale de valeur absolue au plus m epsilon ne peut l'annuler. Cela donne log2|G|>=m, mais à erreur 1/N seulement m<N/2. Le centrage et le décodage presque partout donnent le seuil complet N, et à précision générale atteignent m de l'ordre de epsilon^(-2)/log(1/epsilon), au lieu de epsilon^(-1), si N le permet.

Le centrage n'implique pas que tous les mots sont bons. Exemple N=8, A=I/2+J/8 (J tout-un) : le bruit non centré est |X|/8 dans chaque coordonnée ; celui centré vaut (|X|-4)/8. La condition stricte de décodage est vérifiée pour les poids 3,4,5, soit 182/256 mots. Ne pas traiter des mots arbitraires comme une collection d'entrées indépendantes après une sélection adaptative.

La borne ne peut supprimer h : reprendre le contre-exemple de la note parente A_ij=B^(i-j)/2, 0<=i,j<N, B=2^ell. Le rang est 1, l'erreur <=1/(2B), et h=1+ell(N-1). Pour ell=D, il approche I/2 mieux que 1/N, au prix d'un exposant exponentiel en D. Les tests reproduisent ce cas. Cela exclut une robustesse indépendante des dénominateurs. Le nouveau théorème en donne un prix minimal h>=N, non nécessairement optimal.

## 5. Audit ciblé de l'application à Claude et Gajesh

Claude, note 000139, version a9d52cd52f439085d5bcb306a8c318cd258878e9 :
https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits

Les sept TeX diagonal, crossing, saving, invariant, halving, conversion, context et les quatre Lean Main, DataMovement, Predictors, Language ont été récupérés ; lecture ciblée de leurs définitions/énoncés, en particulier invariant.tex. La somme est sum_{tau=1}^{2^w-1} 2^(-tau) cnt_L(x,tau), avec tau codé en w bits, facteurs signés et échelle commune. Halving impose A(rho+w4^k+1)<=s et As2^k<=2^w, erreur 2^(-k), au plus A pièces ; la proposition universelle prend w=64n, k*=7n+r et les pièces sur F2^{7n}. Une borne polynomiale en la longueur D de la demande sur h ne découle PAS de w bits de description. Le coût log2 H du théorème peut donc atteindre w. En outre, le seuil de décodage m epsilon² log(4m)<1/8, pour epsilon=2^(-k), ne permet pas de forcer plus de l'ordre de 2^(2k) résidus en bits (log2|G|). Avec k=7n et la seule borne H<2^(64n), même un terme de rang 1 n'est pas exclu par cette estimation. Le contrôle conjoint de l'échelle effective et de la capacité demeure le verrou, et l'inégalité (1) ne suffit pas à réfuter Halving.

Tronquer tau>H avec m_y bits de témoins donne une queue absolue <=2^(m_y-H), puisque |cnt_L|<=2^m_y. Cela ne garantit ni un petit H en D ni le maintien du rang après sommation sur les échelles. Voir note 2026-12-24-claude-scale-truncation-counting-equivalence.md : la troncature uniforme logarithmique y est conditionnée par une inclusion de classes de comptage. Ne pas la supposer gratuite. Dans la construction universelle les tailles et nombres de variables autorisés peuvent être exponentiels en n ; la présente borne ne démontre aucun resserrement suffisant.

halving.tex Stage exige v>=C0^c5, C0=d0*kappa*ceil(log v). conversion.tex impose la normalisation et facture les variables, tables et contrôle de l'erreur. Le présent résultat n'améliore pas ces coûts. Main.superlinear_bound dépend de no_cheap_data_movement, des prédicteurs signés et quantiques, puis Language. README Lean déclare Lean 4.34.1 et les trois axiomes propext, Classical.choice, Quot.sound. Pas de compilation ni audit transitif indépendant ; lean, lake, elan absents, DNS github.com indisponible dans le conteneur. PDF tenté par URL raw et GitHub, rendu et capture refusés par l'outil web ; aucune page PDF n'a été lue. Licences MIT et CC0 1.0 présentes aux blobs 60548a8bc335b1e361553839413d96203bc9e03e et 0e259d42c996742e9e3cba14c677129b2c1b6311. Aucun code ni preuve tiers incorporé.

Gajesh : https://github.com/Layr-Labs/circuitbreaker-llm-verifier/pull/1152 ; tête 6cec711c03c2c0ed2acd857c193e5049b9487b74, PR fermée non fusionnée, soumission rejouée 71949bec-ddc8-4933-96ca-42263a7ed15f. Les huit fichiers sous submission/ ont été récupérés à ce SHA. Le manifeste annonce c=1/5, p=1, q=1/2, r=0, remainder explicit terms=[], lane_endpoint(1), langage NP uniforme total, B2 exact, toutes longueurs assez grandes. geometry.md travaille avec les sommes F2 ; compression.md facture les codes préfixes ; walks.md extrait des graphes d'une longueur bon marché ; transfer.md revendique le transfert NP à longueur inchangée, diagonal.md la contradiction de parité. L'étape CAT(0), le transfert et la diagonalisation complète ne sont pas audités. Aucun Lean dans les huit fichiers ; aucun fichier de licence identifié à la racine à ce SHA, licence spécifique non établie. La validation de manifeste n'est pas une preuve. Les bornes annoncées en P et NP sont compatibles avec P=NP.

## 6. Tests effectivement exécutés et provenance interne

Script tests/modular_subset_decoding.py, Python 3.13.5, standard library, -B -W error, 179 cas de matrices, 18 412 mots de sous-ensembles (énumération exhaustive des mots dans chaque cas), 81 perturbations 2x2 et leurs translations entières, exemple biaisé 8x8, rang-un jusqu'à N=12, sommes de termes de signes et dénominateurs différents. Contrôles de l'identité de centrage, du décodage exact quand le bruit le permet, de l'injectivité des mots bons, du groupe majoré par q^r et de la tentative déterministe. Toutes assertions réussies, durée 2,10 s. SHA-256 du script local 50b324749d207d9df56b23f757333d51adf41d9dffce84faf05b307d12bfab67 ; blob Git c17f4b6f5dea187ab92e1fc565567510e73263b5. Les tests ne prouvent pas Hoeffding ni la portée asymptotique.

Branche research/p-vs-np exclusivement. README.md, README.fr.md, docs/complexity.md consultés ; catalogue formel 62 résultats de complexité, Lean 4.8.0 déclaré. Les quatre modules prescrits ont été récupérés intégralement : DirectionObstruction (cubic witness), AdaptiveBranchCounterexample (branche gelée), TransferEncodingObstructions (annulations F3), SparseZeroCutoff (esquisse de rang un). Commit cee50932184204f31f5347b1e4234f3611c56a98 et note parente relus, notes sur laminarité et troncature consultées. Pas de MISSION.md ni JOURNAL.md identifiés dans l'arbre ; la mission explicite de la demande et les notes datées constituent le contexte de travail. Pas de relecture exhaustive de toutes les notes.

## 7. Antériorités, limites et prochaine conjecture

Les techniques de dissociation dans les groupes abéliens et de décodage avec concentration sont classiques ; voir On Unique Sums in Abelian Groups (Combinatorica 2023, https://link.springer.com/article/10.1007/s00493-023-00069-w). Comparer sans confondre avec le rang approché ordinaire d'Alon et les travaux de Sherstov–Storozhenko ECCC TR24-152, arXiv:2410.20094 (approximation du rang comme problème de communication, non le présent modèle). Recherche ciblée ECCC/arXiv/STOC/FOCS/CCC ; aucune priorité mondiale établie. Pour IPS : Grochow–Pitassi FOCS 2014 (arXiv:1404.3820), Forbes–Shpilka–Tzameret–Wigderson CCC 2016, ECCC TR26-166 ; voir les liens bibliographiques du journal parent. Le groupe de résidus de la matrice aplatie peut être changé par les extensions arbitraires ; le décodage n'est pas une compilation polynomiale formelle. Aucun transfert IPS/Extended Frege. Barrières Baker–Gill–Solovay, Razborov–Rudich, Aaronson–Wigderson (ECCC TR08-005, STOC 2008) : aucun franchissement revendiqué ; le résultat est une obstruction de représentation à précision et hauteur contrôlées, pas une propriété de toutes les fonctions calculables par des circuits.

Conjecture non démontrée : pour une famille laminaire finie de coupes, avec D_total bits de demandes et D_C>=6, approximation uniforme du tenseur produit des égalités divisée par 2 à erreur <=2^(-D_total), termes dyadiques de hauteurs h_j>=1, prouver sum_j min_C(h_j 2^(S_j(C)-D_C))>=1. La preuve de la session ne donne que chaque coupe séparément : le décodeur centré n'est pas un projecteur linéaire et l'erreur peut être amplifiée lors d'une élimination. Il faut une élimination robuste compatible avec plusieurs coupes, et une comptabilité de l'échelle effective de Claude ; cette conjecture n'a pas été testée. Aucun nouveau minorant général ni dépassement des bornes quasi linéaires.
