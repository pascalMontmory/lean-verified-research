# 2026-12-23 — Remplissage arbitraire compact par compression cyclotomique des présentations

Statut : démonstration mathématique écrite, non compilée dans Lean, contrôles exacts exécutés, nouveauté non établie. Résultat positif sur la TAILLE des circuits sans division avec constantes arbitraires dans un corps contenant les racines indiquées. Aucune séparation P/NP, aucune borne IPS générale. Le résultat ne présuppose ni VP=VNP ni VP!=VNP. Ne pas confondre taille, degré, coût des constantes et temps booléen.

## 0. Audit cumulatif et sources

Mission relue dans la conversation. Branche research/p-vs-np examinée au commit 9c3544aaf9a29b8506314b3b3f8e6298b1f62c4d. Récupérés README.md, docs/complexity.md (62 déclarations), les quatre fichiers Lean complets DirectionObstruction, AdaptiveBranchCounterexample, TransferEncodingObstructions, SparseZeroCutoff, le diff du commit cee50932184204f31f5347b1e4234f3611c56a98 et les dix notes datées du journal (lecture ciblée de leurs résultats et limites, intégrale ou approfondie des passages sur transport, Frobenius, compression d'alphabet et descente). Le premier module est un témoin cubique contre des tests comprimés, le second avertit sur les branches gelées, les deux derniers sont des contre-exemples délimités. La dernière note traite des alphabets de cardinal polynomial par bloc et de la difficulté de la descente linéaire universelle. Ici un seul alphabet de cardinal EXPONENTIEL remplace le cube entier; la cohérence des transports est construite localement, pas postulée.

Antériorités recherchées : Grochow–Pitassi, FOCS 2014/JACM 2018, ECCC TR14-052 https://eccc.weizmann.ac.il/report/2014/052/ et https://arxiv.org/abs/1404.3820 (certificats et syzygies); Plaisted, Some Polynomial and Integer Divisibility Problems are NP-Hard, 1978, DOI 10.1137/0207036, et New NP-hard and NP-complete polynomial and integer divisibility problems, TCS 1984, DOI 10.1016/0304-3975(84)90130-0 (encodages de SAT par des racines de l'unité, le plus proche précédent conceptuel; métadonnées et résumés consultés, DOI 1984 inaccessible directement); Dutta–Jindal–Pandey–Sinhababu, Arithmetic Circuit Complexity of Division and Truncation, CCC 2021, ECCC TR21-072 https://eccc.weizmann.ac.il/report/2021/072/ (division exacte par un dénominateur de petit degré, même lorsque le quotient a degré élevé; ne couvre pas automatiquement notre binôme de degré exponentiel); Hakoniemi–Limaye–Tzameret, STOC 2024, https://eccc.weizmann.ac.il/report/2024/079/ (barrière fonctionnelle); Forbes–Shpilka–Volk, https://eccc.weizmann.ac.il/report/2017/007/ (preuves naturelles algébriques). Recherches ciblées sur racines de l'unité, encodages univariés succincts, changements de présentations de Koszul et division de circuits de grand degré. Pas d'énoncé identique de la construction de remplissage ci-dessous identifié; recherche non exhaustive. Les identités de comparaison, l'élimination linéaire et la fonctorialité de Koszul sont classiques; le point à auditer pour la nouveauté est leur assemblage avec coût polynomial malgré le cardinal exponentiel.

## 1. Conjecture et théorème

Soit K un corps contenant une racine primitive d'ordre 2^n (donc caractéristique différente de 2 si n>=1), R=K[x_1,...,x_n], b_i=x_i^2-x_i. Soit S un circuit multi-sorties de taille s, à portes +,-,* et constantes de K, vérifiant formellement b^T S=0. Conjecture testée : il existe toujours un remplissage NON canonique H alterné tel que H b=S de taille poly(n,s), sans borne de degré.

Théorème (preuve ci-dessous) : O(n s+n^3) portes suffisent dans ce modèle, avec partage des portes, sans développer les monômes, sans division par un polynôme. Les comparaisons de générateurs sont explicites, et aucune identité polynomiale n'est testée pour construire la sortie sur la promesse de cycle. Les constantes nécessaires en plus de celles de S sont 1/2, 1/4 et des racines de l'unité de puissances de deux (leurs inverses sont des constantes). Pour n=1, S=0; n=0 est vide. En particulier, le résultat vaut sur C et Q-bar; sur R (ou un corps réel clos), descendre depuis l'extension de degré deux en prenant la coordonnée de 1. Sur Q, l'extension cyclotomique a degré 2^(n-1) et cette descente n'est PAS justifiée à coût polynomial.

## 2. Deux divisions locales calculables sur DAG sans divisions variables

Pour une variable z, maintenir simultanément F|_{z=0} et Q=(F-F|_{z=0})/z. Pour un produit FG, Q_{FG}=Q_F G+F|_0 Q_G. Pour une variable x booléenne, noter R_F=F|_0+(F|_1-F|_0)x, Delta_F=F|_1-F|_0, Q_F=(F-R_F)/(x^2-x). Alors

 Q_{FG}=Q_F G+R_F Q_G+Delta_F Delta_G.

Cette identité résulte de R_F R_G-R_{FG}=(x^2-x)Delta_F Delta_G. Les additions sont linéaires. Coût constant par porte avec partage, sans hypothèse sur le degré, pour chaque variable traitée séparément. Ne pas itérer le second opérateur sur tout le cube (cela pourrait exploser). Enfin, D_M(a,b)=(a^M-b^M)/(a-b) est un polynôme calculable par carrés et différences divisées en O(log M) portes partagées (D_{2k}=D_k(a^k+b^k), et D_1=1). Les quotients de cette section sont des notations pour des circuits sans portes de division, valables aux zéros des dénominateurs.

## 3. Fusion locale de deux alphabets

Fixer M=2^{j-1}, j>=2, c une racine primitive d'ordre 2M, et variables indépendantes u,x,t. Définir
 L=1+(c-1)x, Lm=1+(c^(-1)-1)x, delta=(c-1)(c^(-1)-1).
 Ancienne liste g=(a,b,v)=(u^M-1, x^2-x, t-u L).
 Nouvelle liste f=(A,h,k)=(t^{2M}-1, x-r, u-t Lm), r=(1-t^M)/2.

Poser T=t^M, q=(L^M-(1-2x))/b, qm=((Lm)^M-(1-2x))/b. Ces quotients sont les Q_F de la section 2, car c^M=(c^(-1))^M=-1. Aussi L Lm=1+delta b. Les six relations exactes suivantes donnent des matrices 3x3 P,Q telles que f=P^T g et g=Q^T f, toutes de taille O(log M) :

 2h=v D_M(t,u L)+a L^M+b q,
 A=2h(T+1-2x)+4b,
 k=-u delta b-v Lm;

 b=h(x+r-1)+A/4,
 v=-t delta b-k L,
 a=k D_M(u,t Lm)+t^M qm b+A-2T h.

Dans les trois dernières formules remplacer b par la première de ce groupe; dans la deuxième formule du premier groupe remplacer h par la première. La vérification est par différences de puissances et r^2-r=A/4. Aucune hypothèse de points génériques; identités dans l'anneau polynomial.

Base j=1 : c=-1, u=1, g=(b,v)=(x^2-x,t-1+2x), f=(A,h)=(t^2-1,x-(1-t)/2). Ici h=v/2, A=v(t+1-2x)+4b et réciproquement v=2h, b=A/4+h(x+r-1). Matrices 2x2 de taille constante.

La fusion ne s'effectue PAS par une matrice de changement de base présumée inversible. Deux comparaisons d'idéaux seules ne suffiraient pas à transporter les remplissages arbitraires; il faut la section suivante.

## 4. Homotopie locale explicite

Pour chaque cycle Z sur l'ancienne liste locale g=(a,b,v), construire un remplissage de taille O(taille du DAG de Z + log M). D'abord remplacer t par v+u L (automorphisme polynomial, la lettre v devient une nouvelle variable). Ecrire Z_a=Z_a^0+v D_a et Z_b=Z_b^0+v D_b par la division linéaire de section 2, où 0 indique v=0. L'identité de cycle donne

 a Z_a^0+b Z_b^0=0,    Z_v=-a D_a-b D_b.

Dans le premier membre, a est indépendant de x et non nul. Spécialiser x=0,1 : Z_a^0 s'annule aux deux valeurs (l'anneau est intègre); donc Z_a^0=b J. Calculer J par la division quadratique locale de section 2, sans jamais diviser par a de degré M. L'identité implique Z_b^0=-a J. La matrice alternée de composantes supérieures

 H_ab=J, H_av=D_a, H_bv=D_b

remplit Z; revenir par v=t-u L. Pour la base (b,v), la spécialisation de la composante Z_b à v=0 est nulle; H_bv=Z_b/v par division linéaire. Cela résout TOUT cycle local, pas seulement ceux provenant d'une comparaison.

Appliquons ceci aux 2 ou 3 colonnes Z_l=(I-PQ)e_l : ce sont des cycles parce que g^T P Q=f^T Q=g^T. Les matrices alternées F_l obtenues, telles que F_l g=Z_l, ne dépendent pas du cycle global S; leur coût est O(log M). Etendre P,Q par l'identité sur les générateurs non concernés, F_l par zéro. Pour un cycle S sur g (liste complète), S'=Q S est un cycle sur f. Pour N'IMPORTE QUEL H' tel que H' f=S', la matrice

 H=P H' P^T + sum_{l dans le bloc} S_l F_l

satisfait H g=P Q S+(I-PQ)S=S. C'est l'étape cruciale : une comparaison avec un défaut de composition, mais une homotopie de ce défaut locale et compacte. La correction est bilinéaire en coefficients et ne requiert pas de remplir un cycle global caché. Elle conserve le partage de circuits.

## 5. Compression dynamique du cube entier et retour

Choisir c_j=zeta^(2^{n-j}) avec zeta primitive d'ordre 2^n. Ajouter des variables t_1,...,t_n, t_0=1, et des générateurs définitionnels

 v_j=t_j-t_{j-1}(1+(c_j-1)x_j).

Le cycle de départ est (S,0,...,0) sur (b_1,...,b_n,v_1,...,v_n) dans un UNIQUE anneau ambiant K[x,t]. Fusionner d'abord (b_1,v_1), puis pour j=2..n le bloc (a_{j-1},b_j,v_j) en (a_j,h_j,k_j), a_j=t_j^{2^j}-1. Les autres générateurs sont inchangés. Toutes les matrices de transport sont R[x,t]-linéaires : pas de nouvelle substitution globale de S à chaque fusion.

La liste finale, à permutation près, est
 (a_n(t_n), h_1,...,h_n,k_2,...,k_n),
 h_j=x_j-(1-t_j^{2^{j-1}})/2, k_j=t_{j-1}-t_j Lm_j(x_j).

Elle se normalise par un automorphisme triangulaire : garder t_n, nommer les autres générateurs w, et reconstruire en ordre j=n,n-1,...,1, d'abord x_j=w_h+(1-t_j^{2^{j-1}})/2, puis t_{j-1}=w_k+t_j Lm_j(x_j) pour j>=2. Cette application et son inverse ont O(n^2) portes partagées. Le système est maintenant (a_n(t_n),w_1,...,w_{2n-1}), UNE équation éventuellement de grand degré et des coordonnées linéaires.

Remplissage final : éliminer les w un à un. Pour w_i, chaque composante restante R_j=R_j^0+w_i D_j, où R_j^0 est la spécialisation w_i=0. Le cycle impose R_i=-sum_{j != i} g_j D_j. Mettre H_{j,i}=D_j, H_{i,j}=-D_j pour les indices encore présents; il reste le cycle sur les R_j^0. A la fin a_n R_0=0 implique R_0=0, car a_n est un polynôme non nul. Pour chaque étape calculer directement sur le DAG original normalisé avec les w précédents spécialisés à zéro, et conserver seulement les restes, pas les quotients des étapes antérieures comme nouvelles entrées. Le coût total est O(n) fois la taille du circuit normalisé, et l'identité est exacte. On n'effectue AUCUNE division par a_n.

Revenir aux coordonnées initiales, puis aux présentations précédentes via la formule de section 4 en ordre inverse. Enfin spécialiser t_j=t_{j-1} L_j(x_j), donc v_j=0, et conserver le bloc n x n de H correspondant aux b_i. Il remplit S.

Coût : les comparaisons et homotopies locales totalisent sum_j O(j)=O(n^2) portes; les cycles S'=QS se construisent avec O(1) portes nouvelles par composante modifiée, partageant le DAG antérieur, coût O(s+n^2). Normalisation par substitution O(s+n^2). Remplissage des 2n-1 variables linéaires O(n(s+n^2)). Conjugaisons de matrices par blocs de taille <=3 et corrections locales O(n^3) au plus (en fait seules quelques lignes/colonnes changent); les deux substitutions finales ne dupliquent pas le DAG par occurrence d'une variable. Donc O(ns+n^3) au total. C'est une borne de taille, pas de profondeur, de degré ni de bits. QED écrit.

Extension : pour des définitions supplémentaires z_i-d_i(x,z_{<i}), les rendre linéaires par l'automorphisme triangulaire à DAG partagé. Les traiter comme les w supplémentaires, en laissant les fusions booléennes inchangées. On obtient une surcharge polynomiale avec les tailles de ces définitions. Ce résultat porte sur la suite régulière ainsi formée et NON sur une liste d'axiomes additionnels redondants ou des clauses arbitraires : boundary-hardness reste intact.

## 6. Corollaire : où la difficulté du premier certificat subsiste

La même compression donne une équivalence de taille avec un problème précis de division univariée. Soit P(x) dans l'idéal des b_i. Soit rho(t) le décodage x(t) dans les coordonnées normalisées de la section 5 avec tous les w=0 et t=t_n. Il possède un DAG de taille O(n^2). Sur les 2^n racines de a_n, rho(t) prend exactement tous les sommets : les deux listes de générateurs engendrent le même idéal, les v_j imposent t_j=t_{j-1} L_j, et l'encodage sigma(x)=prod_j L_j(x_j) est bijectif sur le cube par fusion (deux cosets à chaque doublement). Poser

 q(t)=P(rho(t))/(t^{2^n}-1).

Ce quotient est un polynôme formel unique. Les deux tailles minimales suivantes se contrôlent polynomialement l'une l'autre, en comptant aussi le circuit de P et n : taille d'un relèvement arbitraire P=sum b_i U_i, et taille d'un circuit sans division de q.

Sens direct : transférer les coefficients du relèvement étendu par zéro par Q à chaque fusion, normaliser puis spécialiser w=0; seule la composante du binôme reste, égale à q. Sens inverse : dans les coordonnées normalisées, P_norm(t,w)-P_norm(t,0)=sum w_i D_i par les divisions linéaires de section 2 sur des spécialisations successives; P_norm(t,0)=a_n q. Cette représentation est transférée par les P des comparaisons, puis spécialisée v=0. Aucun choix canonique de U. Cette équivalence de taille est un corollaire écrit; les contrôles ci-dessous portent principalement sur le théorème de remplissage.

Plus généralement, la compacité universelle des divisions exactes F(t)/(t^{2^n}-1), pour F un DAG univarié divisible par ce binôme, est équivalente à celle des relèvements booléens arbitraires sur K. Pour la réciproque supplémentaire, partir de P(x)=F(sigma(x)). Les v_j, exprimés en fonction de la liste finale par les comparaisons Q, après w=0 sont a_n fois des coefficients compacts. L'identité télescopique t_n-sigma(x)=sum_j v_j prod_{k>j} L_k(x_k) donne donc un quotient compact d(t)=(t-sigma(rho(t)))/a_n. Si P admet un relèvement compact, la direction précédente donne q1=F(sigma(rho(t)))/a_n. Par la règle de différences divisées porte par porte, (F(t)-F(sigma(rho(t))))/(t-sigma(rho(t))) est calculable sans division par variables, même si les deux arguments coïncident (prendre la récurrence formelle). Ajouter d fois ce circuit à q1 donne F(t)/a_n. Il ne faut pas supposer que la division exacte par un binôme succinct de grand degré est gratuite. Le théorème de CCC 2021 borne le coût en fonction du DEGRE du diviseur, ici 2^n.

Pour une CNF F insatisfaisable, prendre P=prod_i(1-f_i) où f_i sont les violations de clauses. La note ips-adic-flattening établit une équivalence de taille avec IPS général pour ce P particulier. Ainsi la première refutation IPS est déplacée, à surcharge polynomiale près, vers la production d'un circuit sans division pour ce quotient univarié. Ce n'est pas une réduction de SAT à PIT; la nullité du reste de la division par a_n n'est pas supposée vérifiable en temps polynomial. Le quotient ne doit pas être calculé en développant les coefficients.

## 7. Essais de contournement, hypothèses et limites

Deux mécanismes non équivalents ont été comparés : (i) passer directement par un encodage/decode global et supposer que les deux cartes d'idéaux sont inverses; échec, leur composition laisse des colonnes de syzygies dont le remplissage était précisément le problème; (ii) construire ces homotopies sur des blocs de deux ou trois générateurs dans un anneau ambiant commun, puis concaténer avec partage; réussi ci-dessus. L'élimination finale ne divise jamais par un polynôme de grand degré. Ce n'est pas une jauge triangulaire globale des coefficients booléens, ni une moyenne des caractères. Le résultat se distingue de la note d'alphabets précédente par la compression progressive de 2^n états via des comparaisons non séparées, avec correction localisée.

La tentative de descente immédiate sur Q échoue à donner une borne : Q(zeta) a degré exponentiel; la simulation par toutes les coordonnées ou la moyenne de tous les conjugués n'est pas polynomiale dans n. La note alphabet-field-descent interdit déjà d'inférer une descente universelle de tous les représentants depuis une grande extension; elle ne réfute pas la descente spéciale de ce représentant. Les degrés du DAG final peuvent être très grands en raison des substitutions et des puissances; aucune garantie de degré polynomial même si S a petit degré. Une simple troncature du résultat n'est pas justifiée, car multiplication par x_i^2-x_i mélange les degrés. Ne pas déduire une borne VP (qui impose le degré polynomial) de la borne de taille seule. Le modèle autorise des constantes de K; ce n'est pas une preuve de taille bit-polynomiale sur Q ni un énoncé de Cook-Reckhow sur les chaînes binaires. Le cas des corps réels clos est une descente de degré deux seulement, donc ne présente pas le même problème.

## 8. Contrôles effectivement exécutés

Python 3, SymPy, seed 20261223, script koszul_cyclotomic_check.py (fourni séparément, pas un fichier Lean). 91 identités de polynômes formels développés exactement sur F_17 et F_97 pour les deux matrices locales de comparaison et les remplissages de toutes les colonnes de I-PQ, j jusqu'à 4. Construction complète du DAG et contrôles exacts par évaluation sur F_17, F_97, F_257, n=1..6 (40 points par cas, dont points booléens) : 3080 contrôles de composantes et d'alternance. Un premier lancement a détecté une permutation erronée des indices de h et k dans le code global pour n=3; correction de l'indexation, puis toutes assertions réussies. En caractéristique zéro, arithmétique exacte dans Q(i) et Q(zeta_8), n=2 et 3, 12 points par cas : 168 contrôles supplémentaires réussis. Total 3339 assertions comptabilisées; les tests ponctuels ne sont pas des preuves d'identités, les cycles tests sont générés par des frontières connues. Aucun algorithme général de division univariée n'a été testé ou prétendu. Lean et Lake absents : aucune compilation.

## 9. Portée

Le verrou récurrent du remplissage arbitraire est résolu en caractéristique zéro sur C, Q-bar et R dans le modèle de taille sans degré imposé. Cela exclut d'y chercher une obstruction superpolynomiale sur la taille du transport entre deux relèvements compacts par la seule suite régulière booléenne. Les cas rationnels à constantes rationnelles, et les remplissages simultanément de taille et degré polynomiaux, ne sont pas résolus. Il faut distinguer ce résultat de l'obtention du premier certificat. Le corollaire de division expose un verrou bien défini de ce premier certificat : division exacte de circuits par le binôme succinct t^{2^n}-1, pour les polynômes décodés de CNF. Aucune barrière de relativisation, preuves naturelles ou algébrisation n'a été franchie : le transport utilise des identités polynomiales explicites, ne donne pas une propriété utile contre tous les circuits et ne s'applique pas à des portes oracle arbitraires. Pas de conséquence sur P vs NP ni de borne Extended Frege. La priorité scientifique des énoncés doit être examinée indépendamment.
