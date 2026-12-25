# 25 décembre 2026 — Sections binaires à exposants mobiles : normalisation modulaire des mauvaises coupures multiples

Statut : preuve mathématique écrite, non formalisée ; originalité non établie. Prose originale CC BY 4.0, script original Apache-2.0 selon LICENSING.md. Suite de ea72866834633f84835b3fa51afb0f6e61ad0136. Aucun nouveau minorant de circuits décisionnels.

## Difficulté unique

La note précédente traite les coefficients conjoints des mauvaises coupures multiples de la première étape saving issue de start. Le cas général exact coûte O(l^c log^4(l+2)), pour c variables fixé. Chercher une compression déterministe des annulations signées, sans condition de direction commune. Cette session résout la version à précision 2-adique bornée ; elle ne résout pas la normalisation entière complète.

## Théorème (preuve écrite)

Fixer c>=1 et un catalogue fini de polynômes entiers Q_i(z_1,...,z_c), de degrés et coefficients constants. Les exposants m_i sont entiers, |m_i|<=L, avec m_i>=0 si Q_i(0) n'est pas 1 ou -1. Les indices h_j sont entiers dans [0,L]. Le produit F(z)=prod_i Q_i(z)^m_i est une série formelle entière (convention Q^0=1 même si Q=0). Pour toute précision b>=1, calculer

    C = [z^h] F(z) mod 2^b

par circuits booléens déterministes de fan-in borné, uniformément constructibles en temps polynomial en b+log(L+2), de taille

    soft-O((b+1)^(c+1) log(L+2)).

Soft-O supprime des facteurs polylogarithmiques en b+L+2 ; les constantes dépendent du catalogue et de c. La preuve ne suppose ni direction commune, ni coefficients positifs, ni terme constant inversible pour les facteurs à exposant non négatif. Aucun témoin de comptage. Le coût concerne les bits de poids faible en complément à deux, non la représentation signe-valeur absolue complète.

Application conditionnelle à la réduction de la première étape saving (note a2cc79435cf9399b81b8379bd36a578ffb924906, puis ea72866834633f84835b3fa51afb0f6e61ad0136) : inclure dans le catalogue les facteurs 1-z_j et 1-2z_j avec exposants -1 et -u_j. Les autres exposants sont les multiplicités des facteurs locaux. Pour L=O(l), les compteurs d'entrée coûtent O(l log(l+2)) portes sous les hypothèses antérieures (disposition fixée, petites composantes privées, indices de croisement exposés, c,D,q constants). Dès lors les b bits faibles de la contraction brute coûtent soft-O(l + (b+1)^(c+1)) portes, en incluant le nombre borné de branches, les coefficients de bonne coupure sous les bornes précédentes et les puissances de deux externes. Par prudence ajouter le coût des tests auxiliaires et des facteurs extérieurs non couverts. En particulier b<=l^(1/(c+1)) donne une borne quasi linéaire pour l'extraction conjointe, même c=2 et deux directions mixtes indépendantes. Cette application reprend, ne redémontre pas, le lemme de réduction de la première étape.

## Preuve : un seul polynôme résiduel, sans variables nouvelles pour les multiplicités

Travailler modulo 2^b. Ecarter tout facteur nul d'exposant nul ; si un facteur nul a un exposant positif, retourner zéro. Poser B=b-1. Pour t>=0, définir M_i(t)=floor(m_i/2^t), avec arrondi vers -infini pour les exposants négatifs. Définir la base mobile

    A_i(t) = max(0,M_i(t)-2B)     si m_i>=0,
    A_i(t) = M_i(t)-2B             si m_i<0.

Dans le second cas Q_i est une unité des séries formelles. On ne divise jamais par un polynôme non unitaire. Initialiser

    P_0 = prod_i Q_i^(m_i-A_i(0)),

dont tous les exposants sont dans [0,2B]. Après t sections, conserver exactement modulo 2^b une représentation de la série restante de la forme P_t prod_i Q_i^A_i(t).

Définir l'opérateur de Cartier multivarié Lambda_r sum_e f_e z^e = sum_e f_(2e+r) z^e, pour r dans {0,1}^c. Il vérifie Lambda_r(U(z)V(z^2))=Lambda_r(U(z))V(z). Pour chaque Q poser E(z)=(Q(z)^2-Q(z^2))/2, polynôme entier par la congruence de Frobenius modulo 2.

Ecrire A_i(t)=2q+r_i (r_i dans {0,1}) et delta=q-A_i(t+1). Dans le cas non négatif, q=max(0,M_i(t+1)-B), d'où 0<=delta<=B ; si delta<B, A_i(t+1)=0 et q=delta. Dans le cas négatif, q=M_i(t+1)-B, delta=B. Par binôme généralisé, avec les termes d'ordre j>=b nuls modulo 2^b,

    Q(z)^A_i(t) = H_i(z) Q(z^2)^A_i(t+1) mod 2^b,
    H_i = Q^r_i sum_(j=0)^delta 2^j binom(q,j) E^j Q(z^2)^(delta-j).

Si q>=0, seuls les j<=q contribuent. Si delta<B, q=delta et on peut simplement prendre H_i=Q^A_i(t), de degré borné O(b). Si q<0, delta=B et la formule suit de l'inverse formel de l'unité 1+2E/Q(z^2), dont la série géométrique est finie modulo 2^b. Tous les exposants de polynômes dans H_i sont non négatifs. Cette distinction évite toute division par Q(0)=0 ou par un terme constant pair. Elle évite également d'ajouter s+2c variables pour encoder les compteurs dans une fraction rationnelle fixe.

Si d_t est le vecteur des t-ièmes bits des h_j, prendre

    P_(t+1) = Lambda_(d_t)(P_t prod_i H_i).

Soit D_j=sum_i deg_(z_j) Q_i. La borne deg_(z_j) H_i <=(2B+1)deg_(z_j) Q_i et la division des exposants par deux donnent par induction

    deg_(z_j) P_t <= (2B+1)D_j.

La taille de l'état est O((b+1)^c) coefficients de b bits, indépendamment de L. Après T=ceil(log2(L+1)) sections (T=0 autorisé si L=0), tous les indices sont nuls, les exposants non négatifs ont une base nulle et les autres bases sont négatives sur des unités de terme constant ±1. Retourner P_T(0) prod_i Q_i(0)^A_i(T) modulo 2^b, en interprétant l'exposant nul comme 1. L'identité de section prouve la correction, pas seulement la parité.

## Coût binaire (preuve écrite)

Les calculs de M,A,q,r,delta utilisent des registres signés O(log(L+b+2)) bits et un nombre O(log(L+2)) de tours. Pour les binômes négatifs aussi, calculer successivement les produits q(q-1)...(q-j+1) modulo 2^(2b), pour 0<=j<=B. La valuation v=v2(j!)<=j<=B est fixe. Décaler de v bits le résidu (divisible par 2^v), puis multiplier modulo 2^b par l'inverse impair de j!/2^v, précalculé. On obtient binom(q,j) mod 2^b sans inverser un entier pair. Les b produits coûtent soft-O(b^2) portes avec multiplication quasi linéaire. Les constantes se construisent en temps polynomial en b. Le cas q énorme ne nécessite que ses bits faibles pour ces produits.

Lorsque delta=B, calculer le polynôme homogène sum_(j=0)^B a_j E^j V^(B-j), avec a_j=2^j binom(q,j), V=Q(z^2). Utiliser un arbre équilibré : pour une liste a de longueur t, la sous-liste gauche de longueur p et la droite de longueur t-p ont des évaluations homogènes S_L,S_R ; recombiner en V^(t-p) S_L + E^p S_R. Les puissances fixes sont préconstruites. Un bloc de t coefficients a des degrés O(t) dans c variables. Multiplication polynomiale modulo 2^b par substitution de Kronecker dans une boîte d'exposants O(t)^c, en prenant pour chiffres entiers des représentants non négatifs de b bits et une largeur 2b+O(c log(t+2)) afin d'éviter les retenues entre coefficients. L'entier à multiplier a O((t+1)^c(b+log(t+2))) bits. Les circuits de multiplication logspace-uniforme de taille quasi linéaire (Reif–Tate, SIAM J Comput 1990, DOI 10.1137/0219064, introduction) donnent soft-O((t+1)^c b) portes par noeud. Au niveau de blocs de taille t, O(b/t) noeuds, coût soft-O(b^2(t+1)^(c-1)). Somme des niveaux soft-O(b^(c+1)) pour c>=1. Les branches delta<B et l'initialisation utilisent des puissances de petit exposant <=2B+1 par produits de puissances fixes de deux sélectionnées par les bits, dans la même borne. Les deux branches peuvent être calculées et sélectionnées, donc uniformité même si delta dépend de l'entrée. Le produit par P_t des H_i et la sélection de la section coûtent également soft-O(b^(c+1)), puisque le catalogue est fixé. Ceci donne la taille annoncée. Sans multiplication rapide, une borne polynomiale plus grande suit de la convolution scolaire. Les tests utilisent cette dernière, non les circuits asymptotiques.

## Deux tentatives non équivalentes et verrou

1. Relever directement le Frobenius de F2 modulo 4 : (1-z)^2 a pour coefficient de z -2, tandis que 1-z^2 a coefficient 0. Le défaut E est nécessaire ; les corrections d'ordre j doivent suivre la précision au lieu d'être supprimées. Les exemples à directions indépendantes 1-zw et z+w sont traités ensemble, et non par leurs marges.

2. Assimiler le résidu binaire à la normalisation réelle : même les entiers positifs 2^b et 4^b ont le même résidu modulo 2^b et, après division par 2^(b+1), des valeurs distantes de 1/2 modulo 1. Ils sont des coefficients constants de produits d'un catalogue fixé {2,4} avec b facteurs. Aucune affirmation d'atteignabilité de cette paire dans start/saving. Le contre-exemple concerne la perte d'information, pas une borne inférieure sur tout algorithme. Dans le domaine de conversion, les facteurs normalisés doivent même être approximés en valeur absolue à précision 2^(-Gamma_0) ; Gamma_0=w+129ln2^(k+m)+n dans le texte de conversion. Les résidus locaux ne suffisent pas pour cela. Pour un numérateur connu divisé par 2^e, e<=b, le résidu donne exactement la classe modulo 1, mais on n'a pas établi une telle borne sur les échelles effectives. Voir les obstructions antérieures de troncature uniforme et non uniforme du 24 décembre.

Conjecture (non validée) : trouver, pour les historiques atteignables depuis start, une représentation conservant les annulations lors du passage des résidus aux chiffres significatifs ou à une valeur dyadique modulo 1, sans précision locale b=Theta(l) ou plus, et stable lors de l'internalisation des fils d'index. Le présent coût soft-O(b^(c+1)) ne remplace pas l'évaluation exacte générale O(l^c polylog l) quand b=Theta(l). Aucun contrôle des constantes lorsque c croît avec les stages. Le coût de 576^i, le budget global O(n_J l_J 2^o(J)), les erreurs et la diagonalisation pour un problème au-delà des bornes quasi linéaires restent ouverts. La tâche de permutation elle-même possède des circuits quasi linéaires (sorting), donc une amélioration locale ne peut produire arbitrairement une borne polynomiale pour ce même problème.

## Tests exacts réellement exécutés

Python 3.13.5, python -W error /mnt/data/claude_cartier_precision_test.py, 529 comparaisons : 122 fractions rationnelles générales ; 16 cas de deux directions via encodage rationnel des multiplicités ; 24 cas de valuations/zero ; 30 grands indices via fraction rationnelle ; 84 cas du nouvel algorithme direct bivarié (jusqu'à b=8, facteurs signés et dénominateurs) ; 80 cas directs spéciaux ; 24 très grands exposants directs (jusqu'à 121 bits) ; 84 vecteurs de binômes modulaires ; 65 régressions. Comparaisons avec expansion indépendante, récurrence rationnelle ou formule binomiale exacte. Tous les tests du lancement final passent (13,278 s). Premier lancement de l'approche rationnelle trop coûteux, timeout après 120 s ; ensuite précision réduite sur cette approche de comparaison. L'algorithme direct est testé avec arbre homogène équilibré et calcul des binômes modulo 2^(2b). Pas de synthèse des circuits de multiplication. SHA256 dd306e506479aeda7d671a0f6a08eb7da57ad491a4aa3ffd4deab9aa6e6dea79 ; blob Git 204fff9ca480f67955c20dde2f9290846d22d337. Script joint au rapport, non publié dans ce commit.

## Provenance et audit

Branche research/p-vs-np seulement, tête de départ ea72866834633f84835b3fa51afb0f6e61ad0136. README, docs/complexity.md, LICENSING.md, note précédente, notes du 24 décembre sur troncature et diagonalisation, quatre modules Lean lus intégralement, commit cee50932184204f31f5347b1e4234f3611c56a98 et note associée retrouvés. Journal historique non relu exhaustivement. Les quatre modules ne prétendent pas démontrer une borne générale : DirectionObstruction est un témoin cubique ; AdaptiveBranchCounterexample distingue branche figée et transcript ; TransferEncodingObstructions préserve les objections de cancellation ; SparseZeroCutoff formalise le calcul de rang un. Notre méthode n'infère pas une égalité entière d'un résidu.

Claude : https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits ; licences MIT et CC0 1.0 relues. Sept sources TeX demandées et quatre modules Lean prioritaires récupérés, lecture ciblée de leurs théorèmes et de conversion ; le texte de conversion est relu intégralement. README Lean distingue les constantes et lemmes TeX de la formalisation. Le théorème principal porte sur un langage de P et une borne n(log n)^c pour c>0 existentiel, et la chaîne Main passe par NoCheapDataMovement, prédicteurs, circuits quantiques, puis langage. Le README rapporte une formalisation avec axiomes standard ; audit transitif non exécuté. PDF inaccessible (raw web, API binaire refusée) ; lean/lake/elan absents, aucune compilation Lean. Pas d'hypothèse gratuite d'évaluation individuelle des tables dans le théorème de Claude.

Gajesh : https://github.com/Gajesh2007/superlinear-circuit-bounds/tree/3380d1789ba4c56e32ae504e7971a57f5ae09e7e, MIT, copyright Gajesh Naik ; TeX paper2 et arborescence relus, pas de Lean. La macro PP désigne P. Le théorème annonce un exposant existentiel sigma_0>0 pour n(log n)^sigma_0, langage total P, base B2 ; contraction locale après fixation des historiques et labels partagés. La soumission exacte 71949bec-ddc8-4933-96ca-42263a7ed15f et le SHA 6cec711c03c2c0ed2acd857c193e5049b9487b74 restent introuvables (422 confirmé, recherches web infructueuses). Ni n sqrt(log2 n)/5, ni zero remainder, ni lane projection ne sont vérifiés. Valid ne vaut pas preuve. Une borne quasi linéaire pour P est compatible avec P=NP.

Antériorités : Rowland–Yassawi, Automatic congruences for diagonals of rational functions, arXiv:1310.8635, JTNB 2015 ; Algebraic power series and their automatic complexity II: modulo prime powers, arXiv:2408.00750, PDF daté du 25 juin 2026, pp. 8 et 22 inspectées visuellement (représentations filtrées des états, opérateurs de Cartier). Leur méthode ne doit pas être présentée comme une découverte nouvelle ; ici le décalage d'exposants mobile est une construction directe pour les multiplicités variables et garde seulement c variables. Une autre représentation rationnelle fixe encodant tous les compteurs a été testée, mais ajoute s+2c variables au lieu de c. Bostan–Lairez–Salvy, arXiv:1510.07487, sommes binomiales ; Reif–Tate, DOI 10.1137/0219064, texte introduction accessible via index, ouverture PDF complète échouée ; Santhanam–Tzameret, STOC 2021/ECCC TR21-138 ; recherches ciblées ECCC/arXiv et continuité des références STOC/FOCS/CCC des notes précédentes, sans revue exhaustive. Nouveauté du théorème de coût non établie. Pas de franchissement établi des barrières de Baker–Gill–Solovay, Razborov–Rudich (ECCC TR94-010), Aaronson–Wigderson (STOC 2008) : la construction utilise les facteurs explicites, ne s'applique pas à un oracle arbitraire, ne donne pas une propriété naturelle utile, ni une séparation non algébrisante. Aucun transfert vers IPS/Extended Frege avec extensions arbitraires, qui ne garantissent pas la structure de catalogue fixe.
