# 24 décembre 2026 — Certificat IPS intégral de taille linéaire pour la dualité de Claude

Statut : démonstration mathématique écrite, non compilée en Lean ; tests exacts exécutés ; nouveauté non établie. Le certificat est inconditionnel ; la dureté de l'interpolant reste conditionnelle à la validation complète du théorème 1.3 de Claude. Aucune nouvelle borne de circuits, IPS ou EF ni séparation P/NP. Texte original CC BY 4.0, code original Apache-2.0 conformément à LICENSING.md.

## 0. Difficulté unique, provenance et audit

Suite de 2026-12-24-claude-primal-dual-total-interpolation.md (commit 7b63ffffe4bfcf0b32b2663dcfdd63b29b8409a5, tête initiale vérifiée). La preuve précédente exploitait 1+1=0 dans F2. Question : existe-t-il un seul certificat sans division, de taille linéaire, valide en toutes caractéristiques, et transportable par substitutions/extensions arbitraires ? Réponse affirmative ci-dessous. Le but à terme est d'éliminer un obstacle de changement de corps dans les approches IPS, non de fabriquer une borne de preuve à partir d'une preuve courte.

Mission relue. Arborescence du journal recensée, note précédente et notes rank-branching (commit historique cee50932184204f31f5347b1e4234f3611c56a98 accessible), algebraic-witness-descent, integral-degree-restoration récupérées, lecture ciblée, non exhaustive du journal. Les quatre sources Lean requises ont été relues intégralement : DirectionObstruction cd142f560d90b36500a2729513aeccdc863dcef1 ; AdaptiveBranchCounterexample 581edc2793977fddac45297f441c8e1f24930e99 ; TransferEncodingObstructions 187268314042a664080c447f4dc2a140f13afde6 ; SparseZeroCutoff c5e8b46b2417942218a5327c97db716f0b132544. Aucune de leurs bornes restreintes n'est réutilisée comme borne générale.

Source primaire Claude, MIT ou CC0 1.0, version a9d52cd52f439085d5bcb306a8c318cd258878e9 :
https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits .
Sept sources TeX récupérées (lecture approfondie diagonal, halving, context, ciblée crossing, saving, invariant, conversion). Sources Lean Main, DataMovement, Predictors, Language, Statements, LinearSystems récupérées. Main relie no_cheap_data_movement, signed_predictor_bound, quantum_predictor_bound et solving_is_hard ; Statements définit une famille explicite de matrices avec Sparse, et le modèle non uniforme à portes binaires. LinearSystems vérifie un coût 7n pour vérifier une solution et annonce la borne n(log_2 n)^c pour une coordonnée sous promesse d'inversibilité. Le c n'est pas explicite. Halving dépend d'une hypothèse de translations bon marché pour Stage et de look-ups bon marché pour Conversion ; on ne suppose pas la réduction de taille inconditionnelle. Le langage LookupParity est dans P et possède une borne supérieure O(n log n) d'après context.tex ; il ne peut servir directement à une borne n^(1+epsilon). Cette session ne réaudite pas les centaines de dépendances/axiomes transitifs. Le PDF brut n'est pas accessible au visualiseur web. Lean, Lake, Elan absents et résolution DNS GitHub indisponible dans le conteneur : aucune compilation locale. Un compte rendu tiers du 24 décembre affirme une recompilation mais n'établit pas l'adéquation des définitions (https://news.sulat.com/2026/12/24/anthropic-crypto-notes/).

Gajesh : recherche de l'identifiant 71949bec-ddc8-4933-96ca-42263a7ed15f et des termes zero remainder / lane projection, sans source primaire exacte retrouvée. SHA 6cec711c03c2c0ed2acd857c193e5049b9487b74 donne HTTP 422 dans superlinear-circuit-bounds et math. Manuscrit distinct du 15 décembre 2026 : https://github.com/Gajesh2007/superlinear-circuit-bounds/blob/3380d1789ba4c56e32ae504e7971a57f5ae09e7e/papers/paper2_elementary_p_lower_bound.tex (MIT, auteur Gajesh Naik ; blob 8cd70856eaa3c862761f09e7e311d5947043501d). Son réseau exact F2 autorise les facteurs locaux variables suivant les lanes ; annonce un langage total dans P (macro PP = mathsf P), pas PP probabiliste ; sa contradiction est 1+Z=Z dans F2. Arborescence à ce SHA : Python, TeX, PDF, aucun Lean. Ce manuscrit annonce une puissance positive de log, pas une vérification de la borne demandée n sqrt(log_2 n)/5. Ne pas les identifier ni considérer la capture Valid comme preuve.

## 1. Énoncé

A matrice n x n sur F2 avec au plus trois 1 par ligne et colonne, n>=1. M=A+diag(u), e=e_0, entrées communes u,v, témoins privés x d'un côté, y,b de l'autre. Relations L : Mx=v et x_0=0 ; R : M^T y=b e et y^T v=1. Exactly one is satisfiable sur chaque (u,v), par séparation linéaire de v et M(ker e^T). Sur M inversible, R est le bit (M^{-1}v)_0. Le langage total est dans P par élimination linéaire.

Encodons chaque équation locale de ligne/colonne par une CNF à nombre constant de variables, excluant chacune de ses affectations invalides, et x_0=0 par une unité. Pour la dernière parité de R, introduire p_i=y_i v_i et w_{i+1}=w_i XOR p_i, w_0=0 (constante), w_n=1. Les auxiliaires sont tous privés à R. CNF scindée de O(n) occurrences, avec les axiomes booléens z^2-z pour toutes les variables.

Théorème : il existe un circuit arithmétique C(z,Y) de O(n) portes +,-,* fan-in 2 et constantes entières bornées, linéaire en les placeholders Y des polynômes de clauses et de Booleanité, satisfaisant formellement sur Z
C(z,0)=0, C(z,F(z))=1.
Ainsi le même certificat fonctionne par changement de base dans tout anneau commutatif unitaire, y compris toutes les caractéristiques. Ce résultat porte sur un DAG, pas sur sa forme développée ni sur la longueur binaire de sa description (O(n log n) en codage usuel).

## 2. Lemme local de compilation sur Z

Pour une relation locale R_0 portant sur au plus d variables (d constant), tout polynôme P de degré et coefficients bornés (et éventuellement quelques variables booléennes supplémentaires) s'annulant sur les points booléens satisfaisant R_0 admet une représentation intégrale à coût constant dans l'idéal des clauses locales et des axiomes booléens. Réduire chaque puissance z^k en z par z^k-z=(z^2-z)(1+z+...+z^{k-2}), k>=2. Le reste est multilinéaire. Il est exactement la somme sur les affectations a de P(a) delta_a, où delta_a=produit des z_i si a_i=1 et des (1-z_i) sinon : unicité de l'interpolation sur le cube sur Z, démontrable variable par variable sans division. Pour P(a) non nul, choisir une clause violée ; son polynôme de falsification divise delta_a. Ainsi la représentation est formelle et non un simple accord sur le cube. Les constantes dépendent de d et du degré local, jamais de n. Même argument pour l'ancien encodage par portes locales de la note précédente. Ce lemme est classique ; la contribution est le recollement de deux certificats ci-après, pas le lemme.

## 3. Premier canal : un élément 1+2T de l'idéal

Travailler maintenant sur Z[z]. I désigne l'idéal ci-dessus. L'ensemble des termes de ligne i est la liste r_i des x_j pour A_ij=1 suivie de u_i x_i ; la liste c_j de colonne contient les y_i pour A_ij=1 et u_j y_j. Même si A_ii=1, on conserve séparément les deux termes diagonaux. Poser
F_i=sum r_i+v_i, G_j=sum c_j+b[e_j=1], H=x_0, K=sum_i y_i v_i+1.
Sur les cubes locaux valides F_i et G_j sont pairs. Soient Q_i,R_j les interpolations multilinéaires intégrales des valeurs floor(F_i/2), floor(G_j/2) sur leurs cubes locaux. Par le lemme, F_i-2Q_i et G_j-2R_j appartiennent à I, avec certificats constants. Ceci n'est pas une division dans le circuit : les valeurs entières sont calculées sur une table de taille constante lors de la construction.

Pour la chaîne de parité, D_i=p_i-y_i v_i, L_i=w_{i+1}-w_i-p_i+2w_i p_i appartiennent à I à coût constant. Avec w_0=0,
K-2(1+sum w_i p_i)=(w_n-1)-sum_i(D_i+L_i) appartient à I avec certificat de coût O(n).
Donc
J=sum_i y_i(F_i-2Q_i)+sum_j x_j(G_j-2R_j)+bH+K-2(1+sum_i w_i p_i)
est dans I, avec un certificat C_J de O(n) portes.
Chaque terme de croisement est présent exactement deux fois dans le calcul formel. Posons E=sum_i y_i sum r_i, V=sum_i y_i v_i.
Alors J=1+2T, où
T=E+V+b x_0-sum_i(y_i Q_i+x_i R_i)-1-sum_i w_i p_i.
T est calculable avec O(n) portes, sans division, degré borné. Aucun argument de degré inférieur n'est utilisé.

## 4. Deuxième canal : un élément 2 de l'idéal sans inverser 2

Soit s(t)=1-2t. Les facteurs
a_i=s(y_i v_i), r'_i=produit_{t dans r_i} s(y_i t),
c'_j=produit_{t dans c_j} s(x_j t), d_0=s(bx_0), d_j=1 si j>0.
Sur les points booléens satisfaisant la ligne i, a_i=r'_i ; sur ceux satisfaisant la colonne j, c'_j=d_j. Ce sont donc des résidus d'idéal à coût constant grâce au lemme local, incluant la Booleanité du multiplicateur privé de l'autre côté. Les facteurs de r'_i et de c'_j sont exactement les mêmes avec un ordre différent : s(y_i x_j) sur chaque 1 de A, s(u_i x_i y_i) sur chaque terme diagonal. Ainsi produit r'_i=produit c'_j comme polynômes, sans restriction booléenne ni division.

Pour deux listes a,r, identité télescopique :
P(a)-P(r)=sum_i (produit_{h<i} a_h)(a_i-r_i)(produit_{h>i} r_h).
Préfixes et suffixes partagés : O(n) portes. Appliquée aux deux listes de résidus, elle donne un certificat C_V de O(n) portes pour W=produit a_i-s(b x_0).
Pour la dernière parité, B_i=s(w_{i+1})-s(w_i)a_i est localement nul, donc dans I. Multiplier chaque B_i par le suffixe produit_{j>i} a_j et sommer : s(w_n)-produit a_i (w_0=0). En négativant puis en ajoutant -2(w_n-1), on obtient Ksign=produit a_i+1 dans I, coût O(n).
Ainsi
B=Ksign-W+2b x_0=2.
Le certificat C_2 correspondant est de O(n) portes, linéaire en les placeholders.

## 5. Recollement intégral, extensions arbitraires

Définir C=C_J-T C_2. Alors C(z,0)=0 ; C(z,F(z))=(1+2T)-2T=1.
C'est un seul circuit sur Z, taille O(n), linéaire en Y car T ne dépend que de z. Contrairement à une construction en caractéristique impaire avec 1/2, aucune division ne subsiste. Les deux canaux ne sont pas individuellement des réfutations intégrales : J peut s'annuler dans un anneau quotient où 2 est inversible, et 2=0 n'est aucune contradiction en caractéristique 2. L'identité de Bézout entre 1+2T et 2 est la clef du transport uniforme.

Toute substitution polynomiale phi: Z[z]->R[t] conserve l'identité formelle, y compris des substitutions non multilinéaires, de degré arbitraire. Il faut substituer aussi les axiomes booléens et les clauses ; ne pas supposer que les images arbitraires restent booléennes modulo les axiomes d'un autre système. Coût O(n+S) si le DAG commun des images a S portes. Des définitions d'extension ajoutées comme prémisses peuvent être ignorées. La scission logique est conservée seulement par les substitutions respectant les dépendances des deux côtés ; une extension mélangeant x et y ne fournit pas automatiquement un nouvel interpolant. Aucune élimination économique des extensions arbitraires dans un certificat quelconque n'est établie.

## 6. Conséquence conditionnelle, et verrou d'amplification

Si le théorème 1.3 de Claude est correct, ces familles de CNF (mêmes entrées 2n communes et témoins disjoints) possèdent un certificat IPS de taille O(n) sur chaque corps, tandis que tout interpolant booléen total a plus de n(log_2 n)^c portes. Sur un corps fini fixe, un circuit arithmétique calculant exactement le bit sur le cube se simule par O(1) portes booléennes par opération : même conséquence. Sur Q, R ou un corps de taille croissante, pas de telle simulation à coût constant en général ; ne pas prétendre à une borne arithmétique sur ces corps.

Cette construction étend l'obstruction quantitative à une extraction d'interpolants booléens linéaire en nombre de portes de preuves IPS indépendamment de la caractéristique. Elle ne réfute pas l'interpolation polynomiale, ne donne pas une borne IPS (les preuves sont au contraire courtes), ne donne pas un coût linéaire de traduction vers EF, et ne dépasse pas la borne source quasi linéaire. Verrou : obtenir pour une nouvelle famille un interpolant ayant une borne n^(1+epsilon) avec une taille de CNF et de certificat O(n), ou une conversion de toute preuve arbitraire en un objet dont la complexité est déjà minorée à une échelle superpolynomiale. Le lemme intégral est une brique positive pour le changement de corps, pas un mécanisme d'amplification. Même une borne n^(1+epsilon) pour un langage dans P ne séparerait pas P et NP.

## 7. Tentatives différentes et contrôles exacts

Tentative additive seule : l'ancien certificat F2 est 1+2T sur Z et non 1. Exemple local brut : x_0=0, b=0, y=0, v=0, n=1, le résidu de parité K vaut 1, mais avec des valeurs non booléennes ou d'autres affectations l'erreur entière n'est pas universellement zéro. Exemple purement algébrique plus net : l'idéal (1+2t) dans Z[t] ne contient pas 1, puisque t=-1/2 dans Q en annule le générateur. Tentative multiplicative seule : (2) est un idéal propre de Z ; le certificat devient zéro dans F2. Le recollement est nécessaire pour ces deux voies prises seules. Pas de revendication d'impossibilité d'une autre construction.

Python 3 + SymPy, script original exécuté localement (claude_integral_ips_test.py). 19 identités locales vérifiées coefficient par coefficient sur Z : pour d=0,1,2,3, résidu additif avec interpolation de floor, résidu signé, puis versions colonne à second membre nul ; trois résidus de la chaîne. Les d termes constants sont distincts dans les templates ; les identifications de variables, notamment diagonales, préservent les identités formelles. 2000 tests de recollement sur matrices n=1..8, degrés ligne/colonne <=3, valeurs entières -3..4 hors cube, valeurs de Q/R arbitraires (les identités de recollement doivent fonctionner indépendamment de leur choix). Tous réussis. La vérification locale est symbolique ; les tests du recollement global sont des évaluations exactes, pas une vérification symbolique générale ni une compilation Lean. Procédure reproductible : graine 24122026, 250 matrices par dimension, insérer les arêtes dans l'ordre d'une permutation aléatoire sous les deux contraintes de degré ; évaluer J,T,W,Ksign,B et contrôler J=1+2T, B=2, J-TB=1. Le test local réduit chaque monôme modulo z^2-z et reconstruit le reste par delta_a ; comparer les coefficients avec sympy.Poly. Pas de tests d'une séparation P/NP.

## 8. Antériorités et barrières

Recherche ciblée ECCC, arXiv, STOC, FOCS, CCC : Grochow-Pitassi (FOCS 2014, JACM 2018), définition de l'IPS et coût par circuit ; Forbes, Shpilka, Tzameret, Wigderson, CCC 2016, les bornes fonctionnelles et certificats ; Elbaz et al., https://arxiv.org/abs/2506.17210 (2025), résultats sur fragments IPS en corps finis ; Bonet, Pitassi, Raz, FOCS 1997, https://doi.org/10.1137/S0097539798353230 ; Hakoniemi ICALP 2020, interpolation de systèmes faibles et obstruction cryptographique à l'interpolation EF générale ; Krajicek, https://arxiv.org/abs/2606.13367 (2026), réécriture de circuits et EF, sans coût linéaire déduit ici. Voir aussi la note historique sur Tseitin et Grigoriev FOCS 1998 : les identités de parité et les certificats multiplicatifs ont des antériorités classiques. Le recollement intégral appliqué à la famille de Claude n'a pas été identifié dans cette recherche limitée ; nouveauté scientifique non établie.

Relativisation Baker-Gill-Solovay (1975), preuves naturelles Razborov-Rudich (STOC 1994, https://eccc.weizmann.ac.il/report/1994/010/), algébrisation Aaronson-Wigderson (https://eccc.weizmann.ac.il/report/2008/005/). Le pont intégral n'est pas une nouvelle preuve de borne de circuits : il ne fournit aucun franchissement de ces barrières ; il dépend de la borne non uniforme de Claude. Les oracles arbitraires n'ont pas l'encodage local requis ; cela ne suffit pas à démontrer une non-relativisation. Aucune propriété naturelle constructive-large ni analyse complète d'une extension algébrique d'oracle n'est proposée.

Journal : cette note datée constitue une entrée cumulative distincte des modules Lean validés. Pas d'écriture sur main.
