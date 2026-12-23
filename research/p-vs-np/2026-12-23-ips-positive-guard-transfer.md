# 23 décembre 2026 — Inversion cyclique positive et transfert de tous les certificats

Brouillon de recherche, non vérifié par Lean. Nouveauté bibliographique non établie. Résultat conditionnel de taille seule, sans borne de précision ni restriction sur les constantes, pour une famille particulière. Aucun résultat de séparation P/NP.

## Audit cumulatif

Mission et historique relus. Tête initiale de research/p-vs-np : 407274eaa7e833525d76c9cef7cc12c7e4cad610 ; main : 22b5f0382c45a77b13d30a4354fe28f7d193f1b1. README.md, docs/complexity.md, 27 notes datées (lecture ciblée des énoncés, limites et passages pertinents), quatre sources Lean DirectionObstruction, AdaptiveBranchCounterexample, TransferEncodingObstructions, SparseZeroCutoff et diff complet de cee50932184204f31f5347b1e4234f3611c56a98 récupérés. Les quatre sources portent respectivement sur un témoin cubique contre des tests comprimés, l'échec du gel des branches adaptatives, les annulations que détruit le marquage, et une identité de rang un; aucune ne donne une borne générale. Pas de réaudit intégral de toutes les preuves du journal. Cette note poursuit le verrou de scalar-bezout-transport et adic-precision-obstruction : transférer la difficulté à TOUT certificat rationnel sans compter ses dénominateurs. On abandonne explicitement la promesse d'unité sur les entrées SAT.

## Modèle et conjecture

Circuits +,-,* fan-in deux, constantes quelconques du corps de coût unitaire, aucun degré maximal. ABP monomial : arêtes parallèles autorisées, exposants entiers non négatifs en binaire. Conjecture examinée : les unités modulo t^N-1 données par des ABP entiers non négatifs de largeur au plus trois ont toujours des certificats de Bézout de taille polynomiale, avec représentants libres. On montre que, déjà pour N pair sans facteur carré, cette conjecture implique l'existence de petits IPS sur C pour toutes les CNF insatisfaisables. Sous GRH et coNP non inclus dans AM, la conjecture est donc fausse. Le résultat général IPS conditionnel est CONNU (Grochow–Pitassi, proposition 3.2); c'est le transfert constructif qui est examiné ici.

## 1. Encodage et défauts exacts

Pour une 3-CNF phi de m variables, r clauses, choisir m premiers impairs distincts p_i de taille polynomiale; N0=produit p_i, N=2N0, s=t^N0, D=t^N-1, G=(1-s)/2, H=(1+s)/2. G+H=1, G²-G=H²-H=D/4, GH=-D/4. Poser E_i=(1/p_i) somme_{k=0}^{p_i-1} t^{kN/p_i}. Sur t=ζ^k racine N-ième primitive paramétrée par k, E_i=1 si p_i divise k et 0 sinon; G=1 si k impair. CRT : tous les bits apparaissent dans cette dernière composante. Exactement E_i²-E_i=D B_i, B_i=(1/p_i²) somme_{k=0}^{p_i-2}(p_i-1-k)t^{kN/p_i}. Ceci suit du comptage des paires d'indices dont la somme dépasse p_i-1.

J=produit E_i, P=produit T_j, T_j=1-produit des valeurs de fausseté des littéraux de la clause j (1-E_i pour un littéral positif, E_i pour un négatif). Produits vides habituels. P vaut l'indicateur de satisfaction sur les racines. J=1 sur une seule racine de la composante H=1 (t=1). Les quotients B_P=(P²-P)/D et B_J=(J²-J)/D ont des circuits explicites, par complément et (uv)²-uv=v²(u²-u)+u(v²-v). Aucun quotient général utilisé. F_g=GP est divisible par D si et seulement si phi est UNSAT.

## 2. ABP positif : calcul dynamique de la première clause fausse

Pour un bloc de clause de support S (au plus trois indices distincts), q=produit_{i dans S}p_i, z=t^{N/q}. q est polynomial et z^q-1=D. Dans ce bloc E_i=(1/p_i) somme_{k<p_i}z^{kq/p_i}. Soit gamma=2 produit des p_i sur les occurrences de littéraux; cette échelle paire efface les dénominateurs des trois polynômes f=T_j,1-T_j,1. Développer LOCALement gamma f en z, réduire modulo z^q-1, obtenir les coefficients pairs f_k pour 0<=k<q. Choisir un même entier pair b>=2,max|f_k| sur les trois polynômes. Construire le bloc positif

L_f = somme_{k<q} [ (b+f_k)/2 + s (b-f_k)/2 ] z^k.

Coefficients entiers non négatifs, description binaire polynomiale; la construction ne développe que des blocs de degré O(q). Identité exacte L_f=G f_red(z)+H b S_q(z), S_q=1+z+...+z^{q-1}. De plus S_q=q E_S modulo z^q-1 avec E_S=produit_{i dans S} E_i, par CRT; la correction exacte est calculable par division ordinaire dans z à degré polynomial. De même f_red-gamma f est un multiple explicite de D. On a donc L_f=G gamma f+H b q E_S+D R_f avec correction compacte. Ajouter après les clauses un bloc factice f=1 de support {i} pour chaque variable, construit pareillement, échelle gamma=2. Cela assure que tous les facteurs E_i sont présents même si la variable n'apparaît dans aucune clause.

Deux états U_0=1,V_0=0; U_j=U_{j-1}L_{T_j}, V_j=U_{j-1}L_{1-T_j}+V_{j-1}L_1. La sortie A est V_r multiplié par les blocs factices. Les transitions positives sont des arêtes monomiales parallèles. Dans G=1, V_j compte exactement la première clause fausse, avec échelles; dans H=1 les trois transitions ont le même facteur. Soit M=produit gamma de tous les blocs et K=r produit(bq) de tous les blocs, donc M>0, K>=0. Alors

A=G M(1-P)+H K J+D R_A.

Preuve constructive de la correction : représenter chaque état f par (g,h,R), f=Gg+Hh+DR. Addition composante par composante. Pour deux états f,f', la multiplication donne nouvelles composantes gg',hh' et correction R f'+(Gg+Hh)R'+(g-h)(g'-h')/4. La récurrence de première clause fausse télescope dans g, et donne K produit E_i^{nu_i} dans h, chaque nu_i>=1. Remplacer E_i^{nu_i} par E_i via le quotient compact B_i somme_{j=0}^{nu_i-2}E_i^j (somme vide si nu_i=1), et télescoper les produits. Tout partage de DAG préservé; pas d'énumération des racines ou des chemins. r=0 donne A=0.

Poser a=A²+(1+s)². ABP de largeur au plus trois : deux copies en série de celui de A, et une branche de largeur un pour (1+s)² alignée avec des transitions 1. Coefficients non négatifs, exposants binaires. Sur les racines de D, a=M²(1-P) dans G=1 et a=4+K²J dans H=1. Par conséquent a est strictement positif sur chaque racine si phi est UNSAT; si SAT au moins une racine donne a=0. L'inversibilité est exactement équivalente à UNSAT, et non une promesse commune aux deux cas.

Écrire a=a0-M²F_g+DR avec a0=M²G+4H+K²HJ. Une correction explicite est

X=M(1-P), Y=KJ, Abar=GX+HY,
R=R_A(A+Abar)+(X-Y)²/4+GM² B_P+HK² B_J+1.

On utilise G²-G=H²-H=D/4, GH=-D/4 et (1+s)²=4H². Toutes les constructions sont de taille polynomiale dans la description de phi.

## 3. Extraction sans jauge et réciproque

Il existe un annihilateur exact compact, même sur les entrées SAT :

a F_g=D B', B'=-M²G² B_P-P-(K²/4)PJ+R F_g.

En effet multiplier a=M²G(1-P)+4H+K²HJ+DR par GP, puis utiliser P²-P=D B_P et GH=-D/4. Ainsi pour N'IMPORTE QUEL certificat a u+Dv=1, on obtient

F_g/D=B'u+F_g v

par multiplication de l'identité et cancellation de D non nul dans l'anneau polynomial. Aucun représentant imposé, aucune hypothèse de petit degré, aucune contrainte sur les constantes ou la précision. Un IPS non linéaire C(t,Y,Z) se linéarise avec O(taille(C)+taille(a,D)) portes partagées : pour chaque gate f maintenir f0,f1 aux deux substitutions (0,0) et (a,D) et deux coefficients du défaut f1-f0; au produit fg le défaut est (f1-f0)g1+f0(g1-g0). Les coefficients de sortie donnent u,v. Les extensions définitionnelles se substituent récursivement en partageant les DAG; leurs axiomes deviennent zéro, puis même extraction. Ceci n'est pas une simulation d'extensions non définitionnelles arbitraires ni une borne EF.

Inversement, soit q_g=F_g/D donné par un petit circuit sur une entrée UNSAT. La classe inverse de a est connue et possède TOUJOURS un petit représentant sur ces entrées :
beta=1/(4+K²)-1/4, w=1/4+beta J, u0=G/M²+H w.
On vérifie exactement a0 u0-1=D R0, où
R0=(M²-(4+K²J))(1/M²-w)/4 + H K² beta B_J.
En effet dans H, (4+K²J)w=1+K² beta(J²-J), et le terme croisé entre G,H est contrôlé par GH. Le certificat v=-R0-(R-M²q_g)u0 donne a u0+Dv=1. Ainsi le problème n'est pas de calculer la classe inverse, mais de produire son relèvement exact. Équivalence de taille avec q_g, à surcharge polynomiale près.

## 4. Suppression du garde et transfert IPS booléen

E_i(t)=e_i(t²), e_i(z)= (1/p_i) somme_{k<p_i} z^{kN0/p_i}. P(t)=F(t²), D=D0(t²), D0=z^N0-1. Sur UNSAT q_g=G q0(t²), q0=F/D0. N0 impair : la partie paire de q_g est q0(t²)/2. Calculer celle-ci sans développer, en maintenant pour chaque gate f ses deux composantes f(t)=f_e(t²)+t f_o(t²). Au produit les nouvelles composantes sont f_e g_e+z f_o g_o, f_e g_o+f_o g_e; addition linéaire, constantes arbitraires. Donc q0 s'extrait de n'importe quel certificat avec surcoût linéaire en son circuit, sans extension de corps. Réciproque q_g=G q0(t²).

Soit Pi(x)=produit des vérités des clauses en variables booléennes x_i, b_i=x_i²-x_i. Rappel du journal : IPS booléen équivaut en taille au relèvement Pi=somme b_i h_i. Pour le sens IPS vers relèvement, linéariser le certificat et multiplier par Pi. Pour chaque violation f_j, Pi f_j=-(f_j²-f_j) produit_{l != j}(1-f_l), avec quotient par l'idéal booléen calculable par propagation des défauts de complément et produit. Réciproque : 1-Pi=somme_j f_j produit_{l<j}(1-f_l). Substituer x_i=e_i(z) dans le relèvement, puis utiliser les quotients compacts des défauts e_i²-e_i par D0 : on obtient q0 sans développer.

Sens inverse sur C (ou un corps contenant les racines primitives d'ordre p_i) : choisir ζ_i primitive p_i-ième, V_i=ζ_i+(1-ζ_i)x_i, T=produit V_i. Sur le cube, T est racine N0-ième et e_i(T)=x_i. Mais il faut des identités EXACTES, pas seulement des évaluations. Pour chaque k, définir r_{jk}=ζ_j^k+(1-ζ_j^k)x_j. Le quotient de V_j^k-r_{jk} par b_j se calcule en O(log k) gates par exponentiation binaire; si Q_{ja},Q_{jb} déjà calculés,
Q_{j,a+b}=Q_{ja} V_j^b+r_{ja}Q_{jb}+(1-ζ_j^a)(1-ζ_j^b).
Télescoper ensuite les facteurs de T^k pour obtenir un relèvement booléen de T^k-produit r_{jk}. Pour k=N0, tous les restes valent 1, ce qui donne un relèvement de D0(T). Pour k=l N0/p_i, tous les restes j!=i valent 1; la moyenne sur l=0,...,p_i-1 donne le reste x_i (somme des puissances de ζ_i^N0/p_i nulle). Donc e_i(T)-x_i a un relèvement compact explicite. Propager ces différences dans les gates de F-Pi; puisque F(T)=D0(T)q0(T), on obtient le relèvement de Pi. Complexité polynomiale en la formule et la taille de q0. Aucune descente rationnelle de cette dernière construction n'est revendiquée (extension potentiellement exponentielle). Sur C on a l'équivalence dans les deux sens. Sur Q l'extraction d'un certificat vers q0 est rationnelle et son transfert vers IPS_C suffit à la conséquence conditionnelle.

## 5. Conséquence conditionnelle, antériorités et limites

Si les certificats de toutes les unités de cette famille étaient polynomialement bornés en nombre de portes, même avec constantes complexes arbitraires de coût unitaire, toutes les CNF UNSAT auraient de petits IPS_C. Grochow–Pitassi, Circuit Complexity, Proof Complexity, and Polynomial Identity Testing (FOCS 2014; version JACM 2018 : The Ideal Proof System), proposition 3.2, donne sous GRH NP inclus dans coAM, soit coNP inclus dans AM. Donc sous GRH ET coNP non inclus dans AM, la taille minimale des certificats de cette famille n'a pas de borne polynomiale. Ce n'est pas une conséquence de P!=NP seul, ni une borne explicite pour une suite particulière, ni une preuve de l'hypothèse. L'idée alternative de représenter les constantes arbitraires par des inconnues puis de vérifier des évaluations et utiliser Hilbert Nullstellensatz/AM est précisément connue dans cette proposition; pas de nouveau théorème général de vérification annoncé.

L'échec central : garder la promesse d'unité pour toute formule. Par exemple a=2-P, strictement positif sur toutes les racines, admet l'identité compacte (2-P)(1+P)/2+D B_P/2=1 pour TOUTE formule. Une telle régularisation détruit l'extraction. Le garde et l'annihilateur exact sont essentiels, et ne permettent pas de transférer cette difficulté à la famille d'unités garanties indépendamment de SAT de la note adic-precision-obstruction. De plus N est pair sans facteur carré, non une puissance de deux. Le quotient Q[t]/(t^{2^n}-1) ne possède que n+1 facteurs cyclotomiques irréductibles, donc une représentation de tous les 2^m types booléens par idempotents rationnels serait impossible par cette méthode pour n polynomial et m grand. Cela ne réfute pas d'autres encodages. Aucune des barrières de relativisation, preuves naturelles ou algébrisation n'est franchie : constructions algébriques explicites, pas de propriété large utile contre tous les petits circuits, pas de traitement de portes oracle.

Antériorités vérifiées : Grochow–Pitassi, proposition 3.2 (https://arxiv.org/abs/1404.3820 ; https://eccc.weizmann.ac.il/report/2014/052/); Plaisted, Some polynomial and integer divisibility problems are NP-hard (1978, DOI 10.1137/0207036), New NP-hard and NP-complete polynomial and integer divisibility problems (1984, DOI 10.1016/0304-3975(84)90130-0) : encodage CRT dans les racines de l'unité connu. Heintz–Schnorr, Testing polynomials which are easy to compute (STOC 1980) ; Koiran, Hilbert's Nullstellensatz is in the Polynomial Hierarchy (1996) : outils classiques de la vérification conditionnelle. Dutta–Jindal–Pandey–Sinhababu, Arithmetic Circuit Complexity of Division and Truncation (CCC 2021, https://eccc.weizmann.ac.il/report/2021/072/), division exacte à degré contrôlé, ne justifie pas une division gratuite par D succinct de degré exponentiel. Alekseev et al., ECCC TR19-142, bornes IPS conditionnelles/constantes. Recherche ciblée, non exhaustive. Contribution potentielle : l'ABP non négatif de largeur constante avec garde, l'annihilateur à correction compacte, l'extraction de tous les représentants malgré la compacité de la classe inverse. Priorité scientifique non établie.

## 6. Contrôles effectués

Script ips_positive_guard_transfer_check.py exécuté en Python avec calculs polynomiaux rationnels exacts. Dernier lancement : 21 formules à une ou deux variables, dont cas vides, tautologies, répétitions et unités contradictoires, 13 UNSAT; N<=30. 52 défauts de projecteurs, 21 défauts de satisfaction, 246 corrections locales, 133 corrections dynamiques, 42 corrections globales, 21 identités d'annihilation, 366 évaluations exactes aux racines dans des corps finis, 21 contrôles de la régularisation toujours inversible; 13 inverses de base et certificats exacts, 39 changements de jauge et extractions, 13 extractions par parité, 28 contrôles IPS non linéaires. Toutes les assertions du dernier lancement ont réussi. Un lancement antérieur à trois variables a dépassé la limite de temps de 120 s pendant les calculs rationnels développés; aucune validation de ces instances revendiquée. Le transfert inverse vers l'idéal booléen est une preuve écrite, non testé par ce script. Les expériences ne démontrent ni la complexité asymptotique ni la nouveauté. Lean et Lake absents : aucune compilation, aucun fichier de preuve formelle modifié.

Verrou restant : obtenir une extraction intrinsèque sur une famille d'unités garanties même pour les formules satisfaisables, avec N puissance de deux et coefficients rationnels, ou démontrer une borne inconditionnelle sur la taille seule. Le résultat actuel déplace la difficulté d'IPS vers un ABP positif très restreint sous une hypothèse conditionnelle connue; il ne résout pas ces verrous.
