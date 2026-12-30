# 30 décembre 2026 — Composition adaptative : causalité et masse négative des approximations signées

Statut : preuves écrites ci-dessous, tests entiers exacts, pas de compilation Lean, nouveauté bibliographique non établie. Aucun minorant général nouveau. Une seule difficulté : remplacer des consultations exactes partagées et adaptatives par un prédicteur de parité bon marché sans amplification exponentielle de l'erreur. Suite de 2026-12-30-multitable-dictionary-obstruction.md (commit 00e0b2b37a5f09b84b82e1a3137ac00c2b7e9b51). Texte original CC BY 4.0, script Apache-2.0 selon LICENSING.md.

## 1. Modèle et identité de compilation

Une table exacte f:X→{0,1}, un entier q≥1, une politique déterministe a_i(y_1,...,y_{i-1}) (les contrôles et les portes intermédiaires sont arbitraires mais facturés). Pour un transcript y∈{0,1}^q, A(y) désigne le lot d'adresses obtenu en devinant ces réponses. Le lot A a pour réponse exacte v_A=(f(A_i))_i. Il existe exactement un transcript y* tel que v_{A(y*)}=y*, par induction causale. Soit σ(y)∈[-1,1], en pratique dans {-1,0,1}. Pour chaque lot A, P_A est une loi réelle signée normalisée (somme 1, pas nécessairement positive). Son prédicteur de parité est B(A,m)=Σ_v P_A(v)(-1)^{m·v}. L'orthogonalité de Walsh donne exactement

    Z = 2^{-q} Σ_{y,m} σ(y)(-1)^{m·y} B(A(y),m)
      = Σ_y σ(y) P_{A(y)}(y).

Pour P_A=δ_{v_A}, Z=σ(y*). Si B=2^{-e}Σ_z η(A,m,z), η ternaire, s est la taille du circuit de η et c celle de la génération des adresses et de σ, un terme de Z utilise O(s+c+q) portes et |z|+2q bits sommés, avec exposant e+q. Les fils et les bits d'adresse doivent être payés dans c/s selon le modèle ; la répétition locale est possible seulement si l'agencement est identiquement translaté. Ceci n'est pas une réduction automatique de la taille au sens de Halving (les variables, arguments, échelles et nombre de pièces restent à contrôler).

Hypothèse forte : pour tout A, TV(P_A,δ_{v_A}) = (1/2)Σ_v |P_A(v)-δ_{v_A}(v)| ≤ ε. Même pour une loi signée normalisée, |P_A(v_A)-1|≤ε. Cette hypothèse implique une erreur de parité ≤2ε ; la réciproque ne suit pas.

## 2. Théorème : même des lois positives très proches peuvent échouer

Si P_A≥0 pour chaque A, alors |Z-σ(y*)|≤(2^{q-1}+1)ε. En effet, pour chaque préfixe h de longueur q-1, A(h0)=A(h1). Dans un préfixe faux les deux feuilles diffèrent de v_A, donc leur masse totale est ≤ε ; dans le préfixe vrai la feuille fausse a masse ≤ε. La masse de la feuille vraie diffère de 1 d'au plus ε. D'où la borne.

Elle est atteinte par une famille explicite bon marché, non par un oracle arbitraire difficile. Prendre f=0, X=[q]×{0,1}, a_1=(1,0) et a_i=(i,y_{i-1}) pour i≥2. Le lot encode h=y_1...y_{q-1}. Définir, pour θ=2^{-λ}, λ≥1,

    P_{A_h}=(1-θ)δ_{0^q}+θ δ_{h1}.

Pour les autres lots, utiliser les deuxièmes composantes des positions 2..q pour définir h. Chaque loi est positive, normalisée, TV=θ ; tout coefficient de Walsh est dans [1-2θ,1]. Choisir σ=-1 au transcript 0^q et +1 ailleurs. Alors Z=-(1-θ)+2^{q-1}θ, tandis que le résultat exact est -1. Erreur (2^{q-1}+1)θ. Le prédicteur utilise λ bits pour choisir la branche rare et O(q+λ) portes hors lecture des adresses ; aucun stockage de 2^q lois. L'adresse est composée d'un index fixe et d'un bit, soit O(log q) bits de représentation par consultation.

Première tentative écartée : la positivité et la proximité uniforme de tous les lots hors ligne, même en variation totale, ne suffisent pas à composer adaptativement.

## 3. Théorème : caractérisation de la conservation de masse adaptative

Appeler les lois cohérentes par préfixe si, pour j≤q, les marginales sur les j premiers bits coïncident pour tous lots A,A' ayant les mêmes j premières adresses. Alors les deux énoncés suivants sont équivalents, y compris pour des lois signées normalisées :

(i) cohérence par préfixe ;
(ii) Σ_y P_{A(y)}(y)=1 pour toute politique adaptative déterministe.

Preuve (i)⇒(ii). Pour chaque h de longueur j, compléter h par des zéros et poser p(h)=masse du cylindre h pour le lot de ce transcript complété. Par causalité de la politique, tous les prolongements de h partagent les j premières adresses ; les deux enfants partagent également les j+1 premières adresses. La cohérence impose p(h0)+p(h1)=p(h). À la racine p(∅)=1 et aux feuilles p(y)=P_{A(y)}(y). Télescoper.

Preuve (ii)⇒(i). Si deux lots A,B de même préfixe d'adresses de longueur j ont des marginales différentes, choisir un cylindre h qui les distingue. Faire les j premières consultations communes ; utiliser le suffixe de B uniquement si le préfixe observé est h, sinon le suffixe de A. La somme des feuilles vaut 1-P_A[h]+P_B[h]≠1. Cette politique est un test de préfixe suivi d'un choix entre deux suffixes fixes.

Corollaire : pour des lois positives et cohérentes, la masse des feuilles fausses est 1-P_{A(y*)}(y*)≤ε, donc |Z-σ(y*)|≤2ε indépendamment de q. Une graine commune choisissant une table déterministe globale fournit un exemple de cohérence, mais ce n'est pas une hypothèse nécessaire. Cette partie rejoint la littérature des systèmes aléatoires interactifs, et n'est pas revendiquée comme nouvelle.

## 4. Contre-exemple principal : cohérence signée et parités bornées ne suffisent pas

Reprendre f=0 et la politique à 2q adresses. Soit U_q la loi uniforme sur les mots de q bits. Pour chaque lot encodant h, poser

    P_{A_h}=(1-θ)δ_{0^q}+θ U_q+(θ/2)(δ_{h1}-δ_{h0}).

La somme est 1 ; TV≤3θ/2. Les deux derniers termes de la perturbation se compensent sous toute projection sur moins de q premiers bits. Toutes ces marginales sont donc communes à tous les lots ; la cohérence au rang q est triviale. Pourtant les masses peuvent être négatives (q≥2, préfixes faux). Pour m≠0, le coefficient de Walsh vaut

    B(A_h,m)=1-θ+(θ/2)((-1)^{m·h1}-(-1)^{m·h0}).

Il est dans [1-2θ,1], comme B(A,0)=1. Ainsi même une approximation uniformément bornée en valeur absolue, extrêmement précise pour chaque parité, peut échouer après composition adaptative cohérente. Prendre σ(y)=2 y_q-1 : le fond uniforme s'annule dans Z, chaque préfixe h contribue θ via la perturbation, et

    Z=-(1-θ)+2^{q-1}θ,
    Z-σ(y*)=(2^{q-1}+1)θ.

En particulier M=Σ_y P_{A(y)}(y)=1, mais Z peut devenir arbitrairement grand. Aucun problème de normalisation globale n'explique cette seconde obstruction.

Le prédicteur est effectivement une petite somme signée : avec λ+1 bits devinés, distribuer 2^{λ+1} états en 2^{λ+1}-4 états de contribution +1, deux états contribuant 1 si m=0 et 0 sinon, un état de contribution (-1)^{m·h1}, un de contribution -(-1)^{m·h0}. Pour m=0 cela donne 1-θ, pas 1 : il faut une correction. Une construction correcte et uniforme consiste plutôt à utiliser λ+1 bits et DEUX bits de mode, en comptant les contributions suivantes : 2^{λ+1}-2 états +1, deux états de contribution 1_{m=0}, un état de signe χ_m(h1) et un de signe -χ_m(h0), tous les autres états 0. Le dénominateur est 2^{λ+1}. Les catégories sont disjointes grâce aux bits de mode, et testables par comparaisons à constantes. Les comptes donnent exactement 1-θ, θ·1_{m=0} et ±θ/2. Taille O(q+λ) hors lecture des adresses, y compris produit scalaire binaire ; le nombre de variables sommées est λ+3. La première allocation sans mode est volontairement rejetée, car elle ne normalise pas le prédicteur. Pas de table exponentielle. Avec θ=2^{-λ}, une garantie uniforme d'erreur 2^{-r} pour cet exemple exige λ≥r+q-1 ; une précision polylog(q) ne suffit pas en général.

Deuxième tentative écartée : imposer la conservation de masse par préfixe et les bornes usuelles des coefficients de Walsh, tout en autorisant des signes négatifs, ne suffit pas. C'est l'amplification de la variation négative adaptative, pas simplement un défaut de cohérence.

## 5. Critère quantitatif et conjecture de travail (non prouvée)

Sans cohérence, définir p(h) comme en §3 et d_h=p(h0)+p(h1)-p(h) pour les nœuds internes. Toujours

    M=1+Σ_h d_h.

Avec N_- = Σ_{y:P_{A(y)}(y)<0} |P_{A(y)}(y)|, la variation sur les feuilles fausses vaut M-p(y*)+2N_-^{faux}. Donc sous l'hypothèse TV de §1,

    |Z-σ(y*)| ≤ 2ε + |M-1| + 2N_-
              ≤ 2ε + Σ_h |d_h| + 2N_-.

Ce critère précise le coût à contrôler : non la seule précision de chaque lot, mais la somme des défauts de préfixe et la masse négative du transcript adaptatif. Le nombre de nœuds peut être exponentiel, aussi une borne locale identique sur chaque nœud ne ferme pas la preuve.

Conjecture ciblée, NON prouvée : pour les familles de consultations produites par la réduction effective des croisements de Claude (et non pour tous prédicteurs de parité), construire un compilateur partagé qui borne Σ|d_h|+2N_- par 2^{-r} avec coût total (incluant les contrôles, témoins, arguments, échelles et routage) quasi linéaire en la description et polynomial dans r, sans énumérer les transcripts, et de manière stable sous répétition invariante. Variante à examiner : obtenir une loi positive cohérente avec graine commune à coût comparable, ou utiliser un compilateur exact d'un autre type. Les deux familles explicites démontrent qu'une implication fondée uniquement sur la précision hors ligne, la cohérence et les bornes de Fourier est fausse. Elles ne réfutent pas les hypothèses structurelles plus fortes d'un futur compilateur, ni les lemmes existants de Claude.

Même ce critère satisfait ne donnerait pas à lui seul une nouvelle borne : il faudrait encore une contraction stricte de la taille de chaque pièce avec les budgets universels (variables, arguments, taille locale, nombre de pièces, paramètres et erreurs modulo 1). Le langage de réordonnancement de Claude a déjà une borne supérieure O(n log n), donc une puissance >1 nécessiterait un autre langage. L'identité de Walsh est dyadique sur le cube booléen ; elle ne se transfère pas par réduction modulo 2 (division par 2 impossible) et ne certifie pas une identité polynomiale IPS/Extended Frege avec extensions arbitraires. Pas de transfert acquis. Aucune des barrières de relativisation, preuves naturelles ou algébrisation n'est franchie.

## 6. Audit ciblé et provenance

Mission relue dans la consigne de recherche. Journal = notes datées de research/p-vs-np (pas de fichier MISSION/JOURNAL autonome trouvé) ; relecture du dernier résultat multitable, des notes ciblées sur précision, sélection, trace et lots courts ; pas de relecture intégrale de toutes les notes. README et LICENSING relus, commit historique cee50932184204f31f5347b1e4234f3611c56a98 accessible. Les quatre sources Lean de notre branche ont été relues : DirectionObstruction cd142f560d90b36500a2729513aeccdc863dcef1 (obstruction cubique aux tests), AdaptiveBranchCounterexample 581edc2793977fddac45297f441c8e1f24930e99 (branche réelle vs gelée), TransferEncodingObstructions 187268314042a664080c447f4dc2a140f13afde6 (annulations F3), SparseZeroCutoff c5e8b46b2417942218a5327c97db716f0b132544 (identités de rang un). Aucun de ces résultats n'est une borne générale.

Claude : anthropics/crypto-notes, version a9d52cd52f439085d5bcb306a8c318cd258878e9, note 000139-p-needs-superlinear-circuits, licence racine MIT/CC0, exceptions de tiers. Sources TeX diagonal, crossing, saving, invariant, halving, conversion, context récupérées et examinées de façon ciblée. Sources Lean Main, DataMovement, Predictors, Language ainsi que Oracles et Sums/Easy relues. La conversion facture p=129l et le lookup exact p^4 2^m, précision Γ_0=w+ν2^k+n, κ=4·10^8 d_0(T+1)(κ_0+1). Stage impose v≥(d_0 κ ceil(log v))^{c_5}. Halving utilise A(ρ+w4^k+1)≤s et As2^k≤2^w, pièces de taille locale (2^{a-1}s,A(ρ+w)), au plus A pièces par étape ; la répétition multiplie leur nombre, donc l'erreur doit rester sous la séparation 1/2 modulo 1. DataMovement procède par disjonction sur l'existence de Stage ; Predictors dérive une mobilité bon marché de prédicteurs bon marché ; Language transfère à un langage de P et à toute longueur suffisante. IMPORTANT : Oracles.lean, Oracle.Removable.extend (blob 3a9fbf60deb42f64a148861e0384fbf5dbe2a9a8), emploie des conditions NormLE, du pooling et des appels exacts pour contrôler précisément l'amplification. Notre exemple concerne un raccourci de compilation envisagé ici, pas une erreur démontrée dans Claude. Easy (24f7bad16bd2f53c10dda5e6b7e10d99a2bb50ec) facture aussi les échelles. README Lean annonce 4.34.1 et propext, Classical.choice, Quot.sound ; fermeture transitive des axiomes et compilation non vérifiées indépendamment. PDF brut inaccessible lors de cette session ; pas d'inspection ni de capture des pages.

Sources primaires :
- https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits
- https://github.com/Layr-Labs/circuitbreaker-llm-verifier/commit/6cec711c03c2c0ed2acd857c193e5049b9487b74

Gajesh : commit primaire relu, titre Validate submission db91ec1c-6ea5-4798-bae0-24a49353c4b0 ; l'identifiant 71949bec-ddc8-4933-96ca-42263a7ed15f fourni dans la mission n'a pas été relié indépendamment à ce commit. Aucun Lean dans les huit fichiers de la soumission, licence non confirmée (LICENSE introuvable à la racine), donc pas de reproduction de la preuve. bound.json et submission.json annoncent n sqrt(log2 n)/5, reste zéro, projection lane_endpoint d'exposant 1 (superlinéarité, non puissance >1). proof.md définit un langage NP, programme universel, témoin et horloge polynomiaux, circuits B2 exacts. diagonal.md : minorant intermédiaire de puissance sur H_M conditionné à l'existence des graphes de walks ; H_M utilise des requêtes privées dont le temps peut être exponentiel dans k. Geometry/compression opèrent sur F2, et transfer relie conditionnellement au langage NP ; on ne peut pas identifier cette classe au langage P de Claude ni importer les coefficients signés dyadiques sans preuve. La mention Valid n'est pas une preuve. Pas de validation indépendante du théorème intégral.

Antériorités recherchées : ECCC, arXiv, STOC, FOCS, CCC, ainsi que cryptographie interactive ; Maurer, "Indistinguishability of random systems", EUROCRYPT 2002, et Maurer/Pietrzak, TCC 2004, rendent classique la distinction entre réponses hors ligne et systèmes interactifs. L'équivalence de §3 et les estimations positives ne sont pas revendiquées comme nouveautés. Je n'ai pas établi la priorité du contre-exemple signé explicite de §4. Recherche bibliographique non exhaustive. Pour les barrières : Baker-Gill-Solovay (1975), doi:10.1137/0204037 ; Razborov-Rudich ECCC TR94-010 ; Aaronson-Wigderson ECCC TR08-005. Pour IPS : Grochow-Pitassi, FOCS 2014, arXiv:1404.3820 ; Forbes-Shpilka-Tzameret-Wigderson, CCC 2016. Références de comparaison, pas des preuves importées.

## 7. Tests exécutés

Python 3, script adaptive_trace_test.py : calculs entiers sur dénominateurs dyadiques, q=1..8, λ=1,3,7, transformation et inverse de Walsh, marginales, normalisation et amplification exacte : 392493 coefficients/marginales/cas comptés. Puis 240 politiques aléatoires reproductibles (graine 20261230) jusqu'à q=6 : 5040 feuilles pour le modèle positif cohérent, 5040 pour les lois hors ligne, 600 tests de changement de suffixe. Toutes les assertions ont réussi. Ces compteurs ne sont pas des nombres de théorèmes ni d'assertions indépendantes. SHA256 du script exécuté : bb53be154fe95c239e2598140bf063cd8bb4d8b0460f58558921551f9a08e8b1. Lean, lake, elan absents du PATH ; compilation non exécutée. Les tests ne prouvent pas les théorèmes asymptotiques et ne simulent pas la totalité du compilateur de Claude.

## 8. Verrou restant

La difficulté désormais isolée est une borne structurelle sur la variation négative après rétroaction adaptative dans les VRAIES contractions, ou une transformation exacte qui l'évite, sans payer à nouveau le lookup exact ni dépasser les budgets de Halving. Pas de nouveau minorant général, pas de séparation P/NP.
