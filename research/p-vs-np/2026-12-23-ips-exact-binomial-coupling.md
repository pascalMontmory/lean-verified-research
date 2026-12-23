# 2026-12-23 — Division binomiale exacte : couplage des chemins et potentiel dynamique

Statut : démonstrations écrites, tests finis exacts exécutés, nouveauté non établie, aucune compilation Lean. Pas de séparation P/NP, VP/VNP, ni borne générale IPS/EF. Une seule question : exploiter la promesse de divisibilité exacte de la note cyclotomic-compression sans normaliser les résidus des portes (échec de adaptive-cyclic-normalization).

## 0. Audit cumulatif et littérature

Mission relue. Branche de départ 4d46f76648ac75911851ea686750304051577bc4 ; main avant modification 22b5f0382c45a77b13d30a4354fe28f7d193f1b1. README.md et docs/complexity.md consultés. Sources Lean intégrales relues : DirectionObstruction cd142f560d90b36500a2729513aeccdc863dcef1 (témoin cubique, pas une borne générale), AdaptiveBranchCounterexample 581edc2793977fddac45297f441c8e1f24930e99 (une branche non empruntée ne décrit pas le trajet réel), TransferEncodingObstructions 187268314042a664080c447f4dc2a140f13afde6 (le marquage peut détruire une annulation), SparseZeroCutoff c5e8b46b2417942218a5327c97db716f0b132544 (identités de projection, pas une borne générale). Diff du commit cee50932184204f31f5347b1e4234f3611c56a98 relu : borne limitée aux arbres de branchement de parité avec NS local. Les douze notes du répertoire ont été récupérées ; lecture ciblée de leurs énoncés/limites, lecture intégrale de adaptive-cyclic-normalization et des sections 5–7 de cyclotomic-compression. Aucun README de journal séparé dans l'arbre ; les notes datées constituent le journal.

Antériorités vérifiées :
- Dutta, Jindal, Pandey, Sinhababu, Arithmetic Circuit Complexity of Division and Truncation, CCC 2021, ECCC TR21-072, DOI 10.4230/LIPIcs.CCC.2021.25. Théorème 13, p. 25:10 (page du PDF consultée) : coût O(s deg(h)) pour div et mod univariés ; remarque 15 sur la somme géométrique compacte. Le problème de division exacte de degré exponentiel n'est pas résolu par ce résultat. La présente preuve est une construction pour un modèle différent, pas une amélioration générale de ce théorème.
- Daviaud, Reynier, Talbot, A Generalised Twinning Property for Minimisation of Cost Register Automata, LICS 2016, DOI 10.1145/2933575.2934549, https://openaccess.city.ac.uk/id/eprint/21298/ : automates pondérés sur groupes, fonctionnalité, synchronisation des trajets et variations. Le produit synchronisé et les potentiels de différences ne sont pas revendiqués comme techniques nouvelles. Ici on les applique à une construction de quotient polynomial exact avec deux registres et des annulations signées.
- Raz–Shpilka, Deterministic Polynomial Identity Testing in Non-Commutative Models, CCC 2004 / Computational Complexity 14 (2005), DOI 10.1007/s00037-005-0188-8 : PIT déterministe des ABP non commutatifs et circuits purs. La propagation d'espaces accessibles est classique ; elle est utilisée pour apprendre un normalisateur de multiplicité.
- Strassen, Vermeidung von Divisionen, 1973, DOI 10.1515/crll.1973.264.184 : élimination des divisions à coût polynomial en le degré de sortie (voir également l'introduction de CCC 2021).
- Grochow–Pitassi, FOCS 2014 / JACM 2018, arXiv:1404.3820, ECCC TR14-052 ; Hakoniemi–Limaye–Tzameret, ECCC TR24-079 et arXiv:2412.20114 ; Forbes–Shpilka–Volk, STOC 2017, arXiv:1701.05328 : IPS, limites fonctionnelles et preuves naturelles algébriques.
- Razborov–Rudich, ECCC TR94-010 (STOC 1994, JCSS 1997) ; Aaronson–Wigderson, ECCC TR08-005 (2008) : les barrières de complexité restent pertinentes.
Recherche ciblée ECCC, arXiv, CCC, LICS, STOC et FOCS ; aucune priorité scientifique attribuée. Les résultats d'automates ci-dessus peuvent contenir des outils équivalents ; la comparaison n'est pas exhaustive.

## 1. Modèle et conjecture

K corps, D=t^N-1, N>=1 donné en binaire (en particulier N=2^n). ABP en couches 0..L, source et puits uniques, arête e de la couche i étiquetée par une lettre l, un coefficient c_e dans K et un exposant d_e>=0 en binaire. Les variables X_{i,l} sont distinctes selon couche et lettre. Un mot w détermine le monôme X_w=prod_i X_{i,w_i}; les monômes de mots distincts sont indépendants. La contribution d'un chemin p est c(p) X_{w(p)} t^{d(p)}, c(p)=prod c_e, d(p)=sum d_e. On supprime les arêtes de coefficient nul. Plusieurs chemins peuvent contribuer au même mot, même exponentiellement ; on ne suppose pas de signe positif. On mesure la taille des circuits sans divisions variables ; les constantes du corps sont autorisées. Les puissances sont construites par carrés et non développées.

A est dit fonctionnel modulo N si, pour chaque mot accepté par A, tous ses chemins acceptants ont le même résidu d(p) mod N. Ne pas confondre avec l'unicité de chemin. Conjecture : pour tout ABP A fonctionnel modulo N, sans limite d'ambiguïté, si D divise son polynôme F, alors F/D a un circuit polynomial en la description succincte. La version constructive demanderait un algorithme polynomial dans le modèle arithmétique. Nous obtenons une preuve dans les cas de référence pondérée compacte et, notamment, d'un nombre CONSTANT de multiplicités distinctes. Le cas général, même fonctionnel, reste ouvert ici.

## 2. Lemme de différence couplée, sans reste normalisé

Soit H un graphe en couches dont les arêtes portent c_e, la lettre l, et DEUX exposants a_e,b_e>=0. Supposer que sur tout chemin complet p, sum a_e = sum b_e modulo N. Après suppression des sommets non accessibles ou sans continuation, il existe un potentiel r_v dans [0,N-1], avec r_s=r_f=0 et r_w=r_v+a_e-b_e modulo N sur chaque arête v->w. Preuve : fixer une continuation d'un sommet v vers le puits. Tout préfixe vers v, concaténé à cette même continuation, est un trajet réellement valide. Ainsi la différence modulo N de ses deux sommes est indépendante du préfixe. Prendre son représentant non négatif r_v. Le potentiel se calcule en parcourant le DAG et vérifiant l'accord des valeurs entrantes, en temps polynomial en la taille binaire. Réciproquement, l'existence de ce potentiel certifie la congruence sur TOUS les trajets acceptants. Un H vide donne une différence nulle.

Pour chaque arête e:v->w, poser

 G_e(t)=(t^{a_e+r_v}-t^{b_e+r_w})/D.

Ce polynôme se calcule sans division variable en O(log(2+N+a_e+b_e)) portes : si A0=a_e+r_v et B0=b_e+r_w, le quotient est nul pour A0=B0, et sinon est
 sign(A0-B0) t^{min(A0,B0)} sum_{j=0}^{k-1} (t^N)^j, k=|A0-B0|/N entier.
Construire simultanément u^k et G(k)=sum_{j<k}u^j par doublement : G(2k)=(1+u^k)G(k), G(2k+1)=G(2k)+u^{2k}, avec u=t^N. Le calcul des exposants entiers sur la description ne divise aucun polynôme variable. Pas de Laurent, pas de décalage négatif à enlever à la fin.

Deux registres polynomiaux par sommet :
 U_v=sum_{p:s->v} c(p) X_p t^{b(p)}
 V_v=sum_{p:s->v} c(p) X_p (t^{a(p)}-t^{b(p)+r_v})/D.
Ils sont initialisés U_s=1,V_s=0. L'invariant de V est bien défini par le potentiel. Pour chaque arête e:v->w, ajouter
 U_w += c_e X_{i,l} t^{b_e} U_v,
 V_w += c_e X_{i,l} (t^{a_e} V_v + G_e U_v).
Preuve : décomposer t^{a(p)+a_e}-t^{b(p)+b_e+r_w} en
 t^{a_e}(t^{a(p)}-t^{b(p)+r_v}) + t^{b(p)}(t^{a_e+r_v}-t^{b_e+r_w}).
Donc V_f est exactement le quotient de sum_{p complet} c(p)X_p(t^{a(p)}-t^{b(p)}) par D. Taille O(|E_H| fois la longueur binaire maximale des exposants et de N), partageant les registres entre successeurs. Valable sur tout corps, même si char(K) divise N : on utilise la congruence de monômes dans K[t]/(D), pas des racines distinctes. Le résultat ne calcule aucun représentant cyclique canonique et le nombre de résidus distincts de tous les mots n'entre pas dans la borne.

## 3. Théorème de référence pondérée, annulations arbitraires

Soit F le polynôme de A, avec D|F. Supposer qu'on dispose d'un ABP B sur les mêmes couches/lettres tel que pour chaque mot w accepté par A :
 (i) la somme des coefficients des chemins de B de mot w vaut 1 ;
 (ii) chaque chemin p de A et chaque chemin q de B de ce mot ont d(p)=d(q) modulo N.
B peut accepter d'autres mots ; ils ne participent pas au produit. On n'impose ni coefficient positif, ni unicité, ni égalité de la somme des exposants entiers. Le simple fait que B existe implique la fonctionnalité de A. Dans K[t]/(D), les t^r, 0<=r<N, forment une base sur K. La promesse D|F, l'indépendance des X_w et (ii) impliquent sum_{p:w}c(p)=0.

Construire H comme produit synchronisé de A et B, en ne couplant que les arêtes de même lettre. Sur chaque arête couplée, c=c_A c_B, a=d_A, b=d_B. Tout trajet complet satisfait la condition du lemme. Pour un mot fixé, la somme des contributions de différences est
 sum_{p,q:w} c(p)c(q)(t^{d(p)}-t^{d(q)})
 = (sum_p c(p)t^{d(p)})(sum_q c(q)) - (sum_p c(p))(sum_q c(q)t^{d(q)})
 = sum_p c(p)t^{d(p)}.
Ainsi le lemme calcule F/D sans reste normalisé. Taille O(|E_A||E_B| fois longueur binaire maximale) ; le quotient peut avoir un circuit partagé de haut degré et n'a pas besoin de rester un ABP dont chaque arête est un seul monôme en t. QED écrit.

Cas couverts :
- Deux ABP à chemin unique par mot de même support dont les contributions se compensent modulo D : le produit et le lemme s'appliquent directement (ou B prend les poids 1).
- A arbitrairement ambigu si son résidu par mot est fourni par un ABP de référence déterministe de petite taille, avec une contribution de coefficient 1. Il peut exister exponentiellement de trajets de A.
- La fonctionnalité elle-même se décide en synchronisant A avec lui-même et vérifiant les potentiels du lemme. Si A est fonctionnel, D|F équivaut exactement à F(1,X)=0, testable par la propagation d'espaces accessibles d'un ABP ordinaire (Raz–Shpilka). Ce test polynomial de divisibilité sous fonctionnalité n'exige pas la construction du quotient. Sur Q, les conditions (i) et (ii) pour B fourni sont aussi vérifiables polynomialement : (ii) par potentiel ; (i) par identité de coefficients du produit terme à terme m_A(w)(mass_B(w)-1)=0, m_A comptant les chemins et non les poids, donc m_A>0 sur le support. Les produits terme à terme de séries de mots sont réalisés par synchronisation. Ne pas en déduire un test de divisibilité pour ABP arbitraires non fonctionnels.

## 4. Construire la référence sans connaître les multiplicités

Caractéristique zéro. Soit m(w) le nombre de chemins de A sur w, en oubliant les poids. Supposer qu'il y a au plus k VALEURS POSITIVES DISTINCTES de m(w), k fixé. Les valeurs peuvent être exponentielles, et le nombre de mots exponentiel. Ce n'est pas une hypothèse de faible nombre de résidus ou de monômes.

Il existe R(z)=sum_{j=0}^{k-1} lambda_j z^j tel que m R(m)=1 sur ces valeurs (interpolation). Pour chaque j, construire le produit synchronisé de j+1 copies de A. Ignorer tous les coefficients d'origine, garder l'exposant de la première copie seulement et multiplier par lambda_j au départ. Chaque mot possède m(w)^{j+1} trajets de ce type. La somme de ces k graphes (source et puits communs, copies internes disjointes) donne B avec masse m(w)R(m(w))=1. Les résidus de ses trajets sont corrects par fonctionnalité de A. Taille s^{O(k)}, où s est la taille de la description d'A ; polynomial pour k constant. Ne PAS annoncer une borne polynomiale pour k croissant polynomialement : les produits synchronisés feraient s^{O(k)}.

Renforcement algorithmique : il n'est pas nécessaire de connaître les valeurs de m. Apprendre les lambda_j en résolvant simultanément, pour tous les mots, la relation
 m(w)=sum_{j=0}^{k-1} lambda_j m(w)^{j+2}.
Construire un ABP direct-somme des produits synchronisés de 1,...,k+1 copies non pondérées (t=1). Le vecteur de sortie sur chaque mot est (m,m^2,...,m^{k+1}). Calculer, couche par couche, une base de l'espace des vecteurs de préfixe accessibles : appliquer chaque matrice de lettre à tous les vecteurs de base de la couche précédente, puis ne conserver qu'une base. Linéarité implique que l'espace obtenu est exactement l'espace engendré par les vecteurs de TOUS les préfixes ; l'application de sortie fournit donc une base pour les contraintes linéaires ci-dessus. Résoudre le système de dimension k. Le temps en opérations de corps est s^{O(k)} et aucun mot n'est énuméré. En caractéristique zéro, m non nul permet de simplifier la relation. Réciproquement si le système admet une solution, zR(z)-1 est un polynôme non nul de degré <=k, et a au plus k racines distinctes : le test décide aussi si l'hypothèse sur le nombre de multiplicités est vraie. Si A n'accepte rien, la sortie est zéro. Sur Q les compteurs entiers ont une longueur binaire polynomiale en la description pour k fixé ; le résultat est formulé en opérations de corps et taille de circuits, pas une analyse détaillée des bits des coefficients d'A.

En caractéristique p fixe, une variante sans interpolation ni apprentissage existe si aucun m(w) positif n'est nul modulo p. Utiliser p-1 copies non pondérées, exponent seulement de la première. Leur masse m(w)^{p-1}=1 dans K. Taille s^{O(p)}. Si un nombre de chemins est divisible par p, cette construction échoue : ne pas confondre support combinatoire et masse dans le corps. N peut être divisible par p, ce n'est pas le problème.

## 5. Tentatives de généralisation et limites concrètes

Tentative 1 : supprimer la condition de référence en utilisant directement tous les couples de chemins compatibles modulo N. Le graphe synchronisé de tous ces couples peut être exponentiel, MEME pour une entrée promise et d'ambiguïté quatre. Construction sur Q : mots de longueur 2n encodant (a,b) dans [0,N-1]^2, N=2^n, les n premiers bits encodent a, les n derniers b. Quatre familles de trajets disjoints de largeur constante, une par mot dans chaque famille :
 p_0 : exposant a, poids -1 ; p_1 : a+N, poids +1 ;
 q_0 : exposant b, poids -1 ; q_1 : b+N, poids +1.
Les poids et exposants s'accumulent sur les arêtes de bits, le décalage N et le signe se placent à la première arête. F=(t^N-1) sum_w X_w(t^a+t^b) ; le quotient est manifestement compact. Mais le langage de tous les couples de chemins synchronisés de même résidu, restreint au couple de types p_0,q_0, est exactement a=b. Tout automate nondéterministe en couches, lisant les paires d'arêtes dans cet ordre et acceptant exactement ce langage, doit avoir au moins N états à la coupe n : choisir un trajet acceptant pour chaque (a,a). Si deux partagent un état à la coupe, le préfixe du premier et le suffixe du second se concatènent en un trajet acceptant (a,b), a!=b. Contradiction. C'est une obstruction à la matérialisation de TOUS les appariements, pas une borne de circuit ni une borne sur le meilleur couplage : les couples p_0,p_1 et q_0,q_1 suffisent ici. Cette distinction est essentielle. La méthode du potentiel travaille sur des trajets effectivement acceptés, sans figer une branche fictive.

Tentative 2 : pour un A fonctionnel quelconque, prendre toutes ses propres trajectoires comme référence. La somme de leurs poids unitaires vaut m(w), pas 1 ; la construction calcule alors le quotient multiplié terme à terme par m(w) et ne sait pas l'enlever. L'apprentissage du §4 répare le problème seulement si le nombre de valeurs est borné. Plus généralement un petit ABP calculant la série des réciproques de m(w) sur le support suffirait (synchroniser avec une copie non pondérée de A) ; son existence générale n'est pas démontrée. Une base de vecteurs de préfixe à t=1 certifie les annulations de coefficients, mais ne fournit pas à elle seule une référence de résidu et de masse 1. Aucun argument ici ne montre une borne inférieure sur toute référence possible.

Tentative 3 : transférer au quotient exact la réduction au permanent de adaptive-cyclic-normalization par évaluation ou substitution. Il y a un obstacle général (conséquence classique de Strassen, pas une nouvelle borne). Sur un corps de caractéristique zéro, si F=D Q possède un petit circuit et si Q(g(Y),h(Y)) a un degré polynomial pour des substitutions g,h de petits circuits, alors ce polynôme a déjà un petit circuit : si g^N-1 est un polynôme non nul, la fraction F(g,h)/(g^N-1) est un petit circuit rationnel, et Strassen élimine les divisions avec un coût polynomial en le degré du RESULTAT (pas le degré de Q). Si g^N-1=0 identiquement, g est une constante racine de l'unité (un polynôme non constant ne peut avoir une puissance constante). La racine est simple et Q(g,h)=partial_t F(g,h)/(N g^{N-1}), de taille polynomiale par dérivation du DAG. Ainsi une p-projection ordinaire d'un quotient binomial exact vers le permanent de degré polynomial ne peut pas établir une difficulté nouvelle : elle donnerait déjà un petit circuit pour le permanent à partir du numérateur. Les projections de coefficients ou autres opérations non substitutives ne sont pas couvertes. Cela explique pourquoi il faut traiter la représentation polynomialement exacte de haut degré, pas simplement répéter l'extraction d'un coefficient de reste.

## 6. Contrôles effectivement exécutés

Python 3, Fraction et arithmétique modulaire exacte, seed 20261223, script ips_exact_binomial_coupling_check.py (fourni séparément dans la réponse). Le script construit des graphes dont les résidus complets coïncident mot par mot mais les potentiels intermédiaires et les multiples de N sont aléatoires. Annulations signées avec 2 ou 3 (resp. 2 ou 4) chemins par mot et chemins parallèles supplémentaires. Apprentissage par propagation de bases de vecteurs de préfixe des puissances de compteurs, sans énumération des mots, jusqu'à 100 couches (m=2*3^99 ou 4*3^99 dans le cas le plus ambigu). Vérifications indépendantes par division euclidienne creuse pour les petites instances.
- 30 vérifications de normalisateurs appris, 15 rejets corrects de l'hypothèse d'une seule multiplicité ;
- 1120 vérifications de mots pour les références sur Q, 168 modulo 3 ;
- 15849 contrôles d'accord de potentiels ;
- 180 identités polynomiales exactes sur Q (N=1,2,4,8,16 ; 2 à 4 couches), 18 modulo 3 (y compris N=3,9) ;
- N=2^32,2^128,2^512, 3/5/8 couches : 36 contrôles d'évaluation non singulière et 18 contrôles de dérivée aux racines, sur F_1009. Ne pas confondre ces tests ponctuels avec des identités formelles pour ces grandes instances ;
- 5460 congruences a=b mod 2^n de l'exemple d'appariement (n=1..6). La borne d'états est une preuve écrite, pas une recherche exhaustive d'automates.
Toutes les assertions exécutées ont réussi. L'interpolation a d'abord été testée avec coefficients fournis puis avec apprentissage ; les compteurs ci-dessus sont ceux du dernier lancement complet. Aucun exécutable lean/lake trouvé ; aucune compilation ou modification de preuves formelles.

## 7. Portée et verrou précis

Le cas positif évite vraiment une normalisation intermédiaire : deux registres et un potentiel sur un graphe de couplage, même pour N exponentiel. La promesse de divisibilité est exploitée à travers les annulations de mots, pas une troncature de degré exponentiel. L'hypothèse de mot distinct est importante : marquer arbitrairement les chemins d'un DAG commutatif peut détruire l'annulation initiale (TransferEncodingObstructions). L'ABP fonctionnel est donc un sous-modèle, pas une représentation universelle des numérateurs CNF décodés de cyclotomic-compression. Aucun contrôle des extensions arbitraires ou du partage général des multiplications n'est établi. La conjecture sans référence ni limite sur les multiplicités reste non résolue ; plus généralement il faut trouver un couplage compact SUFFISANT, non le langage de tous les couples compatibles, ou une méthode qui n'exige pas de référence de masse 1.

Aucune des barrières de relativisation, preuves naturelles ou algébrisation n'est franchie : le potentiel suppose des exposants explicites et la structure de chemins, pas des portes oracle ; aucune propriété large et utile contre les circuits généraux n'est démontrée. L'obstruction à la projection est une conséquence de la division éliminable en degré de sortie borné. Aucun résultat de séparation P/NP ou VP/VNP, ni de borne générale IPS/Extended Frege. La nouveauté du lemme appliqué au quotient, du normalisateur appris et de leur combinaison doit être vérifiée indépendamment.
