# 2027-01-01 — Rafraîchissement tensoriel exact à degré logique sous-polynomial

Statut : preuve écrite du lemme de composition et des deux constructions logiques ; déclenchement géométrique conditionnel aux étapes de la soumission Gajesh ; conjecture de réalisation physique ouverte. Ni nouveau minorant inconditionnel, ni certification Lean, ni priorité internationale établie. Prose originale CC BY 4.0, crédit Pascal Montmory ; script original Apache-2.0 suivant LICENSING.md. Parent de la recherche : 6dff49a5d097b41a26553ff7b09b5f2a4d8688a3. Script vérifié au commit c13d93a1e6cb0151172946d996ed8042c0e072bd.

## Difficulté unique

Les notes du 29 décembre sur le rafraîchissement uniforme, partiellement diffus et le sandwich d'expansion demandaient une dispersion dense. Le seuil logarithmique du 1er janvier permet une autre approche : remplacer cette densité par des compositions logiques équilibrées, sans calculer les sommes, sans imposer des branches disjointes, et en payant la largeur de toutes les copies. Le but est de réduire l'hypothèse physique, non de prétendre la réaliser.

## 1. Lemme de composition exacte

Soit G un graphe physique de degré quatre sur D sites, D puissance de deux. H est un graphe logique orienté sur les mêmes sites, régulier de degrés entrant et sortant q. Boucles logiques autorisées ; leurs égalités sont locales. Chaque arc logique a ses arguments de demande indépendants, de largeur entière a>=1. Supposons une identité tensorielle exacte F2 : le produit de ces égalités est une somme ordinaire de k>=1 réseaux sur G, cartes locales arbitraires. Dans chaque terme, le vecteur des largeurs de provision b satisfait

    sum_e b_e^2 <= C^2 a^2 q^2 D ; log2 k <= L a q.

Les indices de provision sont ceux du graphe physique, distincts des arcs logiques. C,L sont indépendants de D dans la conjecture asymptotique. Les termes peuvent se recouvrir et s'annuler. On suppose que pour chaque paire ordonnée de sites, y compris diagonale, sont fixés r>=1 chemins logiques étiquetés, de longueur s, et qu'à chacune des s positions chaque arc logique est utilisé exactement R=rD/q fois (entier).

Alors il existe une identité exacte réalisant toutes les paires ordonnées de largeur B=ar, sur le MEME graphe physique, avec

    max_b sum_e b_e^2 <= s^2 C^2 B^2 D^3,
    log2 k_out <= s L B D.

Preuve : à chaque position, prendre R copies indépendantes du tenseur logique. Sur chaque arc, allouer bijectivement ses R demandes de a bits aux R chemins qui l'utilisent à cette position. Connecter localement les arguments consécutifs de chaque chemin par égalités et contracter. La chaîne d'égalités a un seul historique interne si ses extrémités coïncident et zéro sinon. Les coordonnées des chemins restent indépendantes, même si les sites physiques se répètent. Cela donne le produit des égalités demandées, largeur ar ; pinner à zéro les arguments des paires diagonales. Cette unicité concerne uniquement les raccords d'égalité, pas les historiques des réseaux initiaux. Par distributivité des sommes finies sur F2, la substitution des sR copies conserve l'identité avec toutes ses annulations ; aucune disjonction des supports ni moyenne probabiliste n'est supposée. Il y a au plus k^(sR) termes. Les provisions des copies sont concaténées sur chaque arête physique : Cauchy donne ||sum_i b_i||_2^2 <= (sR)^2 C^2 a^2 q^2 D = s^2 C^2 B^2 D^3. De même sR log2 k <= s L B D. Les cartes de raccordement sont locales et finies, sans nouvelle arête physique. CQFD.

## 2. Deux architectures logiques exactes

### 2.1. De Bruijn, degré sous-polynomial possible

Poser q=2^h, D=q^m ; sites = mots de longueur m sur q symboles. Les arcs décalent un mot vers la gauche et ajoutent un symbole à droite. Pour relier x à y, ajouter successivement les m symboles de y. C'est un chemin de longueur s=m et r=1 par paire. A la position j, fixer un arc revient à fixer le suffixe de x de longueur m-j+1 et le préfixe de y de longueur j ; il reste m-1 symboles libres. Ainsi chaque arc a charge exacte R=q^(m-1)=D/q à chaque position. Le lemme fournit B=a, énergie <=m^2 C^2 a^2 D^3, log2 k_out<=m L a D.

Pour m fixé, la fraction de demandes logiques parmi toutes les paires est D^(-1+1/m). Plus intéressant : choisir h=m^2, D=2^(m^3), q=2^(m^2)=2^((log2 D)^(2/3))=D^o(1). Alors m^2=(log2 D)^(2/3)=o(log D). Le coût métrique croît seulement comme m^2, et le seuil du journal précédent pourra être utilisé. Aucune hypothèse de routage bon marché des décalages n'est introduite comme résultat acquis : elle est remplacée par une conjecture de réalisation tensorielle précise.

### 2.2. Incidence biaffine, trois positions

q=2^h, D=q^2 ; identifier points et paramètres de droites avec F_q^2. Adjacence (x,y) vers (a,b) si y=ax+b, symétrique en caractéristique deux. Pour p=(x,y) et v=(a,b), choisir x' différent de x. Poser z=(x',a x'+b) et u=(s,t), la droite unique par p,z : s=(y+z_y)/(x+x'), t=y+s x. Les chemins p,u,z,v sont exactement ceux de trois pas dont les deux points intermédiaires de type point (p,z) ont des abscisses distinctes. Il y en a r=q-1 par paire. A la première position, pour un arc p,u fixé, q-1 choix de z sur u puis q choix de v incident à z ; à la deuxième, q-1 choix de p puis q de v ; à la troisième, q choix de u incident à z puis q-1 de p. Charge exacte R=q(q-1) à chaque position. Le lemme donne B=a(q-1), énergie <=9C^2 B^2 D^3, log2 k_out<=3 L B D. Ce graphe d'incidence est classique ; aucune nouveauté revendiquée pour le graphe lui-même.

## 3. Passage au seuil géométrique

On utilise l'inégalité homogène (3) de geometry.md de Gajesh : pour une réalisation exacte d'une demande, sa somme de distances pondérées est bornée par le maximum des sommes pondérées des provisions plus log2 du nombre de termes multiplié par la longueur d'un arbre couvrant. Ce passage est conditionnel à la validité et à la portée de cette inégalité dans le modèle source.

Superposer au graphe physique G un expanseur scalaire de degré quatre sur D sites, avec trou spectral normalisé supérieur delta>0 uniforme (existence classique ; boucles et arcs appariés permis). Noter E8 la moyenne quadratique sur ses huit arcs par site, mu la distance moyenne de deux sites uniformes indépendants et V la moyenne de leurs distances carrées. La longueur d'un arbre couvrant est <=sqrt(8D(D-1) E8). Cauchy et le lemme donnent

    BD^2 mu <= s C B D^(3/2) sqrt(8D E8) + s L BD sqrt(8D(D-1) E8)
    mu^2 <= 8s^2(C+L)^2 E8.

Sur l'expanseur scalaire, l'inégalité de Poincaré appliquée à j->d(x_i,x_j), puis à i->mean_j d(x_i,x_j), toutes deux 1-Lipschitz sur les placements, donne par variance totale Var(d)<=2 E8/delta. Donc V<=Gamma8 E8 où Gamma8=8s^2(C+L)^2+2/delta. Cette variance n'est qu'un passage métrique L1 vers L2, pas une borne inférieure par moments.

Remplacer chaque site par un cycle de huit ports, un port par arc ancien, apparier les ports des arcs inverses, puis ajouter une attente à chaque port (degré quatre, ordre D'=8D). Pour tout placement sur les nouveaux sites, choisir le port 0 comme représentant. Si v désigne la distance carrée moyenne des ports à leur représentant, les chemins de longueur <=4 donnent v<=64 E4. Pour les représentants E8<=3(2v+4E4)<=396 E4 ; le triangle en trois segments donne Vlift<=3(2v+Vrep)<=(384+1188 Gamma8) E4. Les constantes sont indépendantes de D,s. Cette étape est celle du certificat uniforme du 29 décembre, réexplicitée pour le budget variable.

Ainsi Gamma4=O(1+s^2(C+L)^2). Si s(C+L)=o(sqrt(log D)), alors Gamma4/log2(8D)->0. Pour de Bruijn h=m^2, s=m, C,L fixes, cette condition est satisfaite. En appliquant le seuil logarithmique du journal 2027-01-01-gajesh-logarithmic-port-bootstrap.md (sous la réalisation CAT(0) des prix de Gajesh et ses hypothèses), on obtiendrait des comparaisons uniformes sur les ports. Les étapes ultérieures de compression (16)-(19), diagonale et transfert doivent encore être auditées. Le lemme présent n'établit aucune borne inférieure de circuits inconditionnelle.

## 4. Conjecture et deux échecs exacts

Conjecture : pour une suite non bornée de m, h=m^2, q=2^h, D=q^m, réaliser le tenseur de toutes les égalités logiques de de Bruijn (arguments distincts) sur un graphe physique de degré quatre, avec a>=1 et C,L absolus satisfaisant le budget du §1. La longueur des cartes peut dépendre de D, aucune efficacité de recherche n'est postulée. Contrairement à la densité constante du certificat précédent, q/D tend vers zéro presque comme 1/D. Ce n'est pas une simple analogie avec l'expansion : une identité exacte à ce budget déclencherait la composition et le critère antérieur.

Echec A — densité et régularité seules : sur q^2 sites, q blocs disjoints de q sites, inclure les q arcs sortants de chaque site dans son bloc. Mêmes degrés et densité que le graphe biaffine ; aucune puissance ne connecte deux blocs. La distance 0 dans chaque bloc et 1 entre blocs annule toutes les demandes logiques mais a une moyenne globale positive. Cela invalide la stratégie par seule densité, non la conjecture.

Echec B — chemins physiques séparés : dans un graphe de degré quatre, une boule de rayon r contient au plus 2*3^r-1 sites. Pour r=floor(log_3(q/4)) et q assez grand, au moins q/2 destinations logiques distinctes par site sont à distance >r. Le routage séparé exige au moins a D q (r+1)/2 unités de largeur-étapes. Sur au plus 4D arcs physiques, Cauchy implique énergie >=a^2 D q^2 (r+1)^2/16. Le C constant demandé est donc impossible pour cette réalisation par chemins séparés quand q tend vers l'infini. Aucun minorant pour le codage tensoriel avec mélange ou sommes n'en découle. Avec q fixe, m~log D ne suffit pas au seuil via ce lemme. Il faut une réalisation non triviale du tenseur de décalage enrichi, et non uniquement un routage de degré borné.

## 5. Tests exécutés

Script tests/sparse_logical_refresh_test.py, Python -W error, 5.213 secondes mesurées. SHA256 849cc5bddf2efa4d36c092d0bde2caeb3046d09546a540bce4096585ea8631dc ; blob Git 662c09f8b79abfc81bbbf3f757bea8319ce7433d. Tous les contrôles ont réussi :
- incidence biaffine q=2,4,8,16 : 69 904 paires, 1 012 496 chemins ; énumération indépendante pour q<=8 de 29 456 chemins ; 3 037 488 allocations de créneaux, 14 040 charges par arc et position ;
- de Bruijn : neuf instances, q=2,4,8,16, m jusqu'à 7, D jusqu'à 512 ; 419 088 paires, 1 320 480 allocations, 28 624 charges ;
- 4096 triplets exhaustifs de matrices 2x2 sur F2, pour contrôler la composition de sommes à supports non disjoints ; 300 contrôles exacts de l'inégalité d'énergie ; quatre contre-exemples par blocs.

Les tests vérifient les chemins, leurs charges, la composition miniature et le budget algébrique. Ils ne synthétisent PAS les cartes physiques conjecturales et ne valident pas la soumission Gajesh. Lean/lake/elan absents de l'environnement : aucune compilation exécutée.

## 6. Sources, limites et antériorités

Branche research/p-vs-np : README.fr.md, docs/complexity.md, LICENSING.md, inventaire du journal et notes pertinentes du 29 décembre et du 1er janvier consultés ; journal non relu exhaustivement, aucun fichier autonome mission identifié. Quatre modules Lean demandés récupérés et déclarations inspectées (DirectionObstruction cd142f560d90b36500a2729513aeccdc863dcef1 ; AdaptiveBranchCounterexample 581edc2793977fddac45297f441c8e1f24930e99 ; TransferEncodingObstructions 187268314042a664080c447f4dc2a140f13afde6 ; SparseZeroCutoff c5e8b46b2417942218a5327c97db716f0b132544). Le commit cee50932184204f31f5347b1e4234f3611c56a98 et son diff sur le branchement paritaire restreint ont été récupérés ; ne pas assimiler ces obstructions à des bornes générales.

Claude : https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits ; licence MIT ou CC0-1.0 selon README. Les sept TeX (diagonal, crossing, saving, invariant, halving, conversion, context) et quatre modules Lean (Main, DataMovement, Predictors, Language) récupérés ; inspection ciblée et non audit complet. Stage dans halving exige v>=(d0*kappa*ceil(log v))^c5, conversion paye kappa=4*10^8 d0(T+1)(kappa0+1), Predictors exige un exposant indépendant de la profondeur J ; Language réalise les longueurs effectives. Le README Lean annonce 4.34.1 et seulement propext, Classical.choice, Quot.sound ; audit transitif et compilation non réalisés. PDF blob c9a23a3045a8b77f737150d491e11475c74202ab récupéré en base64, les ouvertures web n'ont pas rendu les pages ; PDF non inspecté. Le modèle Claude utilise des sommes signées rationnelles/réelles et prédicteurs, revendique un langage P et une borne n(log n)^c ; sa permutation a des circuits O(n log n). Le modèle F2 présent n'est pas un transfert de ce résultat.

Gajesh2007 : https://github.com/Layr-Labs/circuitbreaker-llm-verifier/pull/1152 ; créée le 15 décembre 2026 ; commit 6cec711c03c2c0ed2acd857c193e5049b9487b74, huit fichiers Markdown/JSON récupérés, aucun Lean dans ce commit. PR fermée non fusionnée, replay 71949bec-ddc8-4933-96ca-42263a7ed15f -> db91ec1c-6ea5-4798-bae0-24a49353c4b0 confirmé. Licence spécifique non établie ; aucun texte de preuve reproduit. bound.json annonce NP total B2 exact à une sortie, n sqrt(log2 n)/5, remainder.terms=[], lane_endpoint(1), toutes longueurs assez grandes ; la projection 1 n'est pas une puissance strictement >1. Vérificateur uniforme, témoin (N+2)^500, horloge (N+2)^10000 ; les témoins ne sont pas des entrées du circuit. geometry.md (1),(3) et compression.md (16)-(19) sont des dépendances de l'application, non certifiées ici. Le statut Valid n'est pas une preuve indépendante.

Antériorités ciblées (arXiv/ECCC/STOC/FOCS/CCC, recherche non exhaustive) : Reingold–Vadhan–Wigderson, Entropy waves / zig-zag (FOCS 2000, Annals of Mathematics 2002), graphe biaffine AP_q classique ; Efficient routing and sorting schemes for de Bruijn networks, IEEE TPDS 1997, DOI 10.1109/71.642950 ; Bermond–Fraigniaud, Broadcasting and Gossiping in de Bruijn Networks, SIAM J Comput, DOI 10.1137/S0097539791197852 ; Stricker–Hardwick SPAA 1996 all-to-all personalized communication ; Mendel–Naor, Nonlinear spectral calculus and super-expanders, arXiv:1207.4705 ; Zhang–Li–Li arXiv:2610.09367 et Braverman–He arXiv:2610.10108 (annonces de codage réseau, sans identification démontrée avec notre hypothèse) ; Grochow–Pitassi, FOCS 2014/ECCC TR14-052, IPS. Les graphes, routages logiques et techniques spectrales sont classiques ; l'intérêt candidat est la comptabilité exacte des compositions de sommes F2 à supports recouvrants et son couplage au seuil logarithmique permettant q=D^o(1). Priorité non établie. Les travaux de Baker–Gill–Solovay, Razborov–Rudich et Aaronson–Wigderson restent des barrières à une séparation générale. Aucun franchissement établi de relativisation, preuves naturelles ou algébrisation. Aucun transfert vers IPS/Extended Frege avec extensions arbitraires : une contraction sémantique F2 n'est pas une identité polynomiale de certificat avec coût de substitution contrôlé. Même un minorant NP d'exposant fixe >1 ne sépare pas P et NP.

Conclusion : nouvelle condition suffisante de rafraîchissement tensoriel beaucoup moins dense, avec budget exact et obstruction au routage physique séparé. Le verrou est la réalisation effective du tenseur logique de de Bruijn à ce budget, pas une nouvelle optimisation d'exposant du transfert.
