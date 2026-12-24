# 24 décembre 2026 — Coût exact de la booléanité des extensions sur les corps non binaires

Statut : démonstration mathématique écrite, non vérifiée par Lean ; tests formels exacts exécutés ; nouveauté bibliographique non établie. Résultat de délimitation de modèle, pas de borne inférieure de circuits ou de preuves. Texte original CC BY 4.0, script de test Apache-2.0 suivant LICENSING.md.

## 0. Difficulté et audit cumulatif

Mission relue dans la consigne. Tête initiale de research/p-vs-np : b23e690bc38d770d3c71dde412e3201039b0ede1. Arborescence du journal recensée, dernière note ips-mixed-characteristic-thickening relue (preuve et limites), rank-branching, direct-rehosting-degree-barrier et algebraic-witness-descent consultées ; pas de réaudit exhaustif des notes. README.md, docs/complexity.md, LICENSING.md, et les quatre modules Lean demandés récupérés (lecture ciblée de DirectionObstruction, intégrale des trois autres). Commit historique cee50932184204f31f5347b1e4234f3611c56a98 accessible, note associée consultée. Ces modules n'établissent aucune borne générale.

La difficulté unique de cette session : peut-on conserver le transfert du dernier IPS sur F2 lorsque l'on agrandit le corps, tout en autorisant des extensions arbitraires supposées booléennes ? La réponse dépend de la distinction entre extensions algébriques, extensions booléennes certifiées et extensions seulement sémantiquement booléennes. La dernière variante est dangereuse : elle peut cacher une réfutation entière dans une seule hypothèse d'admissibilité. Nous établissons une équivalence quantitative, sans borne de degré ni linéarité en les placeholders.

## 1. Modèle et théorème

Soit K un corps fixé ayant plus de deux éléments, alpha dans K hors de {0,1}, d=alpha^2-alpha non nul. Pour une CNF phi de longueur L (nombre d'occurrences de littéraux, clauses et variables), f_i est le produit des indicateurs de fausseté des littéraux de la clause i, de sorte que f_i=0 encode sa satisfaction. Sans perte, supprimer les clauses tautologiques et répétitions de littéraux. Poser

    B_j = x_j^2-x_j,
    P = produit_i (1-f_i),
    g = alpha P,
    G = g^2-g.

Sur le cube booléen P est l'indicatrice de satisfaction de phi. Ainsi g est booléenne sur tout le cube si et seulement si phi est insatisfaisable.

Théorème. Il existe des transformations de circuits sans division (constantes du corps autorisées, dont d^-1) avec partage des DAG, de surcoût O(L) et facteur multiplicatif absolu, dans les deux sens entre :

(A) une réfutation IPS standard C(x;Y,b) de (f_i,B_j), de taille s, vérifiant formellement C(x;0,0)=0 et C(x;F,B)=1 ;

(B) un certificat IPS de conséquence T(x;b) de taille t, T(x;0)=0 et T(x;B)=G, depuis les seules Booleanités originales.

En particulier si s_min et t_min sont les tailles minimales (sans restriction de degré), s_min=O(t_min+L) et t_min=O(s_min+L). Les transformations sont effectives au niveau des DAG, et acceptent des certificats non linéaires en leurs placeholders. Il ne s'agit pas de décider l'admissibilité de g.

## 2. De la réfutation à la booléanité : transport pondéré de toute la réfutation

Construire simultanément P et les produits Q_i=produit_{h != i}(1-f_h) en O(L) portes via préfixes et suffixes. Pour chaque clause construire D_i(x;b) de f_i^2-f_i à partir des B_j seuls, au coût O(longueur de clause). Pour un littéral x_j ou 1-x_j, le défaut est B_j ; pour un produit ac, utiliser

    (ac)^2-ac=(a^2-a)c^2+a(c^2-c).

Ainsi D_i(x;0)=0 et D_i(x;B)=f_i^2-f_i. Or P f_i=-Q_i(f_i^2-f_i).

Pour chaque porte de C, calculer sa valeur polynomiale A après substitution de (F,B), sa valeur A0 après substitution de (0,0), et un circuit T_A(x;b) satisfaisant

    T_A(x;0)=0,
    T_A(x;B)=P(A-A0).

Aux entrées x et constantes prendre zéro ; aux feuilles Y_i prendre -Q_i D_i ; aux feuilles b_j prendre P b_j. Aux additions/soustractions transporter par addition/soustraction. Pour une multiplication de portes A,D, utiliser

    T_{AD}=A T_D + D0 T_A.

C'est l'identité formelle P(AD-A0D0)=A P(D-D0)+D0 P(A-A0). Chaque porte originale nécessite au plus deux portes pour les évaluations A,A0, et trois pour T. Le coût total est <=5s+O(L). La construction ne développe jamais les monômes de C.

A la sortie, puisque C(F,B)=1 et C(0,0)=0, T_C(B)=P. Multiplier T_C par alpha^2 P-alpha pour obtenir un certificat de G. Il s'annule à b=0. Pas de restriction sur les puissances présentes dans C.

## 3. De la booléanité à la réfutation

Construire H(x;Y)=-somme_i Y_i produit_{h<i}(1-f_h). Il vaut P-1 à Y=F, zéro à Y=0, coût O(L) avec partage. Poser U=alpha^2(P+1)-alpha. On a G-d=U(P-1). Alors

    C(x;Y,b)=d^-1 [T(x;b)-U H(x;Y)]

est une réfutation IPS standard, de taille t+O(L). Deux identités formelles vérifiées ; aucun appel à un oracle de satisfaisabilité ou de PIT dans les transformations données des certificats.

## 4. Pourquoi la variante sémantique rend les bornes impossibles

Ajouter une seule extension z=g, E=z-g=0, et une Booleanité B_z=z^2-z=0. L'identité

    B_z-(z+g-1)E = G

fournit une réfutation du système étendu de coût O(L), par

    C_ext=d^-1 [b_z-(z+g-1)e-U H(x;Y)].

Cette identité de réfutation est valide formellement pour TOUTE CNF, même satisfaisable ; dans ce dernier cas l'extension n'est PAS conservative. Si phi est insatisfaisable, g est identiquement zéro sur le cube et l'extension est sémantiquement admissible. Donc toutes les CNF insatisfaisables ont des réfutations de taille linéaire dans le modèle autorisant sans preuve les extensions dont le polynôme est booléen sur le cube. Reconnaître cette admissibilité est coNP-complet, déjà sur F3 et F4 : réduction de UNSAT par g, appartenance à coNP par évaluation sur un témoin booléen. La validité IPS du certificat étendu ne vérifie pas cette condition. Ce modèle n'est pas le système standard de Cook–Reckhow ; ne pas lui attribuer la puissance d'Extended Frege. Une procédure déterministe polynomiale de décision d'admissibilité entraînerait P=NP.

La conjecture selon laquelle toute extension sémantiquement booléenne peut être éliminée en ne payant que la taille de sa définition contient donc, même pour une seule extension, la conjecture de bornitude correspondante d'IPS standard sur les CNF. En particulier, une élimination à surcoût polynomial pour ces exemples implique des réfutations IPS standard de taille polynomiale pour toutes les CNF contradictoires. Aucune conclusion que cela est impossible n'est démontrée.

Deux réparations non équivalentes :
- Variables d'extension algébriques non forcées à être booléennes : substitution des définitions et zéro pour les placeholders d'extension, coût linéaire avec partage. Mais ne donne pas les Booleanités nécessaires à une preuve booléenne.
- Variables d'extension booléennes avec certificats de booléanité explicitement comptés : substituer le certificat T de chaque Booleanité en plus de la définition. Si les certificats utilisent les Booleanités précédentes, substituer récursivement en DAG acyclique partagé. Coût linéaire en la somme des tailles effectivement fournies. Le théorème montre pourquoi il n'est pas justifié de déclarer ce coût négligeable pour des polynômes arbitraires sur K.

Sur F2, tout polynôme en bits est booléen sur le cube et le calcul des défauts de portes du dernier théorème donne directement des certificats courts. Il n'y a pas de contradiction avec ips-mixed-characteristic-thickening. Sur F4, une alternative sûre si les extensions peuvent prendre des valeurs dans F4 est de n'ajouter que z^4-z : la Frobenius quatrième puissance et le transport des défauts donnent un certificat linéaire (défaut d'entrée x^4-x=B^2+B ; défaut des constantes nul). Cela n'implique pas z^2-z.

## 5. Tests exacts réellement exécutés

Script ips_extension_booleanity_test.py, SHA256 130ff408eca79c661b73093a0064ee95e7ed8288992cece004d0283960ae98ad, Python 3, dictionnaires de monômes, coefficients F3 et F4=F2[a]/(a^2+a+1), graine 20261224. Pas de réduction x_j^2=x_j dans les tests polynomiaux. Pour chaque corps, n=1,2,3 et 25 tirages : permuter aléatoirement les clauses non tautologiques non vides et prendre le premier préfixe insatisfaisable et le préfixe précédent satisfaisable. Pour une CNF insatisfaisable, construire un certificat C0 de 1 en affectant à chaque affectation a une clause violée : son indicatrice formelle chi_a est divisible par le produit de fausseté f_i, et somme_a chi_a=1 formellement. Rendre le certificat non linéaire par C=C0^2+(x_0+alpha)C0(C0-1). Appliquer le transport pondéré porte à porte, vérifier les identités polynomiales et les valeurs nulles des placeholders. Résultats :

- 300 contrôles d'admissibilité sémantique par énumération exacte du cube ;
- 300 contrôles de l'identité formelle de réfutation étendue (150 cas satisfaisables non conservatifs, 150 insatisfaisables) ;
- 300 contrôles du transport (150 pour P et 150 pour G, incluant la condition de zéro du transport) ;
- 150 contrôles du transport inverse.

Toutes les assertions réussissent. Le script complet est fourni avec le rapport de session ; aucun test n'établit une borne asymptotique ou la nouveauté. La preuve du théorème est la construction de DAG ci-dessus.

## 6. Audit Claude, Gajesh, littérature et limites

Claude, anthropics/crypto-notes, version a9d52cd52f439085d5bcb306a8c318cd258878e9, https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits ; licence MIT/CC0 1.0 confirmée dans README et fichiers de licence. Sept sources TeX demandées et quatre modules Lean prioritaires récupérés (lecture ciblée), README Lean, Statements et LinearSystems récupérés. Halving paie les coûts de rééquilibrage, routage et look-up ; DataMovement compose la dichotomie translations/lookups et l'impossibilité de halving. Statements définit SuperlinearBound pour un langage L dans P à toutes les grandes longueurs et SolvingIsHard pour une famille explicite de matrices creuses sur F2. La taille des circuits compte les portes binaires ; la borne de vérification est linéaire. La borne n(log n)^c revendiquée n'est pas n^(1+delta), ni une séparation P/NP. La construction de cette session ne dépend pas de la validité de Claude et ne réutilise aucun de ses lemmes comme acquis. Elle délimite les modèles dans lesquels chercher un transfert ultérieur de son mécanisme de cancellation.

PDF c9a23a3045a8b77f737150d491e11475c74202ab, ouverture du raw échouée ; pas d'inspection visuelle. Lean 4.34.1 annoncé ; README annonce propext, Classical.choice, Quot.sound seuls, non audités transitivement. lean, lake et elan absents du runtime : aucune compilation effectuée. Ne pas confondre annonces de compilation et audit indépendant.

Gajesh : commit 6cec711c03c2c0ed2acd857c193e5049b9487b74, HTTP 422 dans Gajesh2007/superlinear-circuit-bounds et Gajesh2007/math ; recherche web de l'identifiant 71949bec-ddc8-4933-96ca-42263a7ed15f et du SHA sans résultat primaire correspondant. Manuscrit distinct du 15 décembre, version 3380d1789ba4c56e32ae504e7971a57f5ae09e7e, https://github.com/Gajesh2007/superlinear-circuit-bounds/tree/3380d1789ba4c56e32ae504e7971a57f5ae09e7e, MIT confirmé. README et paper2 TeX récupérés ; P déterministe revendiquée, facteurs locaux et largeurs pouvant varier selon les lanes, vérificateurs Python mais aucun fichier Lean dans cet arbre. Ce n'est pas la soumission demandée ; ni zero remainder, ni lane projection, ni la borne n sqrt(log2 n)/5 ne sont validés.

Antériorités : Grochow–Pitassi, Circuit Complexity, Proof Complexity and Polynomial Identity Testing (JACM 2018), https://arxiv.org/abs/1404.3820 ; Forbes–Shpilka–Tzameret–Wigderson, CCC 2016, https://eccc.weizmann.ac.il/report/2016/098/ ; Hakoniemi–Limaye–Tzameret, STOC 2024, https://eccc.weizmann.ac.il/report/2024/079/ (limites des bornes fonctionnelles sur CNF) ; Elbaz et al., https://arxiv.org/abs/2506.17210 (IPS restreint en corps finis, références FOCS 2022 et CCC 2024) ; Santhanam–Tzameret, https://eccc.weizmann.ac.il/report/2021/138/ (diagonalisation de formules de bornes inférieures). Les systèmes de preuves sémantiques ont déjà des problèmes de vérification coNP ; l'argument de cette note donne un cas spécifique et une équivalence de taille de certificats. Aucune priorité revendiquée. Le texte de Ryan Williams daté du 13 décembre 2026 sur la diagonalisation distribuée en espace linéaire a été repéré, sans audit PDF ici. Ne pas le confondre avec une preuve dans P.

Relativisation, preuves naturelles, algébrisation : aucun franchissement établi. La construction ne donne pas de propriété distinguant des tables de vérité aléatoires de petits circuits, ni un théorème sur des oracles ; ces constats ne prouvent pas le dépassement d'une barrière. Le verrou pour une vraie borne générale demeure la construction d'une réfutation standard dont toute preuve est coûteuse ; rendre gratuitement disponibles des Booleanités sémantiques sur un corps agrandi ne peut y contribuer. Le mécanisme de compression de Claude et une amplification polynomialement superlinéaire restent à découvrir. Aucun résultat de séparation P/NP, VP/VNP ou de borne générale EF.
