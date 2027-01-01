# 1er janvier 2027 — NAND et COPY dans les facteurs fermioniques effectifs de Gajesh

Statut : preuve écrite finie et réduction générale dans une classe explicitement définie ; tests Python exacts exécutés ; pas de Lean, originalité non établie. Note de recherche hors catalogue certifié.

## Difficulté unique
La note dual-rail-local-energy-universality posait la question de l'orbite effective des facteurs. Au lieu d'introduire un filtre d'énergie externe arbitraire, chercher des restrictions de facteurs qui figurent DÉJÀ dans geometry.md §3, équation (6). Résultat : NAND et COPY apparaissent sur des alphabets binaires de même énergie et même cardinalité. Cela écarte la fermeture évaluable générale des facteurs séparés, non la compression des identités complètes.

## 1. Facteur effectivement présent
Noter e(T)=2h(T)=somme des (2j+1) pour j dans T. Pour J, A, B états finis, écrire F_b(J,A,B) = coefficient de z^b de <A|Y_J(z)|B>, sur F2, avec le normal ordering SANS termes de commutation de la source. Une insertion j dans le champ différencié i a coefficient binom(j,i) ; une suppression j a coefficient binom(-j-1,i). Leur exposant total est (e(A)-e(B)-e(J))/2.

Soient a=A comme ensemble et b=B comme ensemble. Dans un monôme non nul, toutes les insertions a\b et suppressions b\a sont obligatoires. Pour chaque mode commun choisi, il faut une insertion ET une suppression, et pour les autres modes communs aucune. Rien hors a union b. Chaque choix ayant exactement |J| opérateurs distincts donne un terme pour chaque bijection de J sur ces opérateurs. Il contribue 1 si tous les coefficients binomiaux sont impairs, 0 sinon. La somme modulo 2 des contributions est F_b quand la condition d'exposant est satisfaite, sinon zéro. Cette justification est directe et ne requiert ni Pfaffien ni évaluation globale.

Choisir les paires ordonnées de configurations (indices à partir de zéro):
P=((0,1,2,5),(0,1,3,4)), e=20 ;
Q=((0,1,4),(0,2,3)), e=13 ;
R=((0,1,6),(0,3,4)), e=17 ;
S=((0,1,8),(1,2,6)), e=21.
Dans chaque paire la cardinalité est constante (4 pour P, 3 pour les autres).

L'énumération précédente, dans l'ordre lexicographique des bits j,a,b de P,Q,T, donne les nombres ENTIERS de bijections de poids 1 :
T=R : 0,0,0,1,1,3,1,2 ;
T=S : 1,0,2,0,4,0,2,1.
Ces comptes se vérifient avec au plus 4! bijections par choix de modes communs ; le script joint calcule directement chaque compte. Réduction modulo 2 : 00011110 et 10000001. En particulier
 F_{-12}(P_z,Q_x,R_y) = [z=NAND(x,y)],
 F_{-14}(P_x,Q_y,S_z) = [x=y=z].
Les nombres 2 et 4 sont de vraies annulations en F2 ; ne pas interpréter les comptes bruts comme les valeurs entières des facteurs.

Placement dans (6) : H=10, E=21/2, h(I)=h(J)=10, cardinalité 4, L=19, s=-12. Dans le premier ordre Y_I(z)Y_J(w), le facteur droit a exposant s-a, a indice du multiplicateur. Choisir a=0 pour NAND et a=2 pour COPY. Les deux binom(19,a) sont impairs ; l'énergie de la configuration intermédiaire Q est 13/2 <= E+H+s = 17/2. Les entrées R,S sont admissibles (<= E). Le facteur J n'est PAS modifié par l'inversion C^{-1}, qui agit sur I. Pour chacun des deux états de Q, le facteur gauche possède une entrée non nulle avant inversion, vérifiée au script ; le bloc ne disparaît donc pas identiquement sur ce Q après un changement de base inversible. Ceci concerne les facteurs de la décomposition finie AVANT les limites de largeur. On peut conserver ces états dans le choix d'une restriction des alphabets (pas affirmation pour toutes les restrictions ou tous les blocs préfixés par compression.md).

## 2. Universalité typée avec recodages dérivés
Considérer la classe fermée par restrictions de chaque port aux deux états indiqués, pins logiques, somme sur ces deux états et contraction d'alphabets identiques. Les restrictions peuvent être des masques unaires locaux ; elles ne sont pas déclarées gratuites dans une comptabilité de circuits arbitraires. Définir N(q,r,p) et C(p,q,s) par les deux facteurs précédents.
- E_PQ(p,q)=somme_s C(p,q,s)=[p=q].
- E_PS(p,s)=somme_q C(p,q,s)=[p=s].
- D_PR(p,r)=N(1,r,p)=[p!=r].
- D_PP(p,u)=somme_q E_PQ(p,q)N(q,1,u)=[p!=u].
- E_PR(p,r)=somme_u D_PP(p,u)D_PR(u,r)=[p=r].

Les sommes ont un unique témoin pour une valeur non nulle. En précomposant N par E_PQ et E_PR et C par E_PQ et E_PS, on obtient NAND et COPY à trois ports de type P. Pas besoin d'un recodeur non linéaire arbitraire. Toutes les valeurs des facteurs réduits sont 0 ou 1. Les recodages et pins sont de taille constante.

Un circuit NAND à fan-in 2 et fan-out arbitraire est transformé en réseau de ces facteurs par arbres de COPY, pins de sortie et entrées libres. Pour chaque entrée acceptée il y a un unique choix des bits des portes et de tous les recodages. Taille O(n+s) nœuds, degré borné, description O((n+s)log(n+s+2)) bits. Contraction en F2 = parité du nombre d'entrées acceptées. Elle est donc complète pour ⊕P, par réduction parcimonieuse et appartenance immédiate. Si on relève les DEUX tables binaires, et non les comptes bruts, en Z, le comptage est #P-complet. Une fermeture uniforme de cette classe sous fusion avec représentation de taille polynomiale et évaluation polynomiale entraînerait P=⊕P, donc RP=NP (Valiant–Vazirani). Ce n'est pas une séparation inconditionnelle.

## 3. Tentatives et frontière
A. Invariant de cardinalité et d'énergie des alphabets : réfuté par les deux tables, avec véritable annulation interne.
B. Restriction plus forte à des contractions typées sans recodages arbitraires : réfutée par les recodages dérivés ci-dessus. Il subsiste une restriction beaucoup plus forte : réécrire seulement des IDENTITÉS COMPLÈTES, garder la paire de facteurs, le même indice de bloc et la somme de branches. On n'a pas le droit de supposer que le terme sélectionné est isolable à coût négligeable dans cette réécriture. La preuve de Gajesh compresse sans évaluer les contractions privées, et compression.md §1 autorise des cartes arbitraires finies ; son §8 évalue seulement les tests locaux et laisse les bits cachés au test de parité. Il n'y a donc pas contradiction avec sa preuve.

Conjecture de travail, non prouvée : il existe une représentation des HISTOIRES de substitutions complètes, avec les deux facteurs compagnons et leur indice commun, dont le coût public reste sous-linéaire en nombre de bits initiaux par bloc et qui n'exige jamais l'évaluation de la contraction privée. Pour réfuter l'invariant de représentation particulier, construire NAND/COPY en ne projetant que des ports réellement disponibles d'identités complètes, avec un coût contrôlé de sélection des branches. La présente preuve ne le fait pas. On ne doit pas revenir à une fermeture gaussienne des facteurs individuels. Aucun gain super-quasi-linéaire, ni transfert de certificats IPS/EF, n'est démontré. Sur les entrées booléennes la porte NAND a une arithmétisation locale 1-xy, mais l'égalité d'une contraction de valeurs booléennes ne fournit pas une identité polynomiale formelle IPS avec extensions arbitraires. Pour Claude le relèvement dyadique est possible à partir de tables réduites, pas à partir des coefficients entiers bruts.

## 4. Tests exécutés
Python 3.13.5, script tests/fermionic_actual_factor_gate_test.py. 16 entrées locales exactes, 4 contrôles de non-annulation du secteur compagnon, recodages binaires et 16 entrées des portes recodées, 8 contractions explicites d'un XOR composé de quatre NAND et trois COPY (4096 affectations internes). Toutes les assertions ont réussi. SHA256 2572f96da0a534407bb5d9979711a4d57004be0b63323b93eafc0286a2799531 ; blob git 3cca76365bc528aec794a527b0e52d1a51df67a3. Le script ne prétend pas simuler les histoires effectives de compression.

## 5. Provenance et état des audits
Branche research/p-vs-np, tête initiale 2b7ad30d57d83a35bc92c24c0792331428c31845. Inventaire du journal et relecture ciblée de la dernière note dual-rail ; pas relecture exhaustive. README.md, docs/complexity.md, les quatre modules demandés récupérés (respectivement blobs cd142f560d90b36500a2729513aeccdc863dcef1, 581edc2793977fddac45297f441c8e1f24930e99, 187268314042a664080c447f4dc2a140f13afde6, c5e8b46b2417942218a5327c97db716f0b132544), commit cee50932184204f31f5347b1e4234f3611c56a98 et son diff relus. Ils concernent des obstructions restreintes, pas des minorants généraux.

Gajesh : https://github.com/Layr-Labs/circuitbreaker-llm-verifier/commit/6cec711c03c2c0ed2acd857c193e5049b9487b74 ; 15 décembre 2026 20:04:12 UTC ; geometry.md blob 2a901929ab277f0edad4be5fc9e8e76bbc9b6d99. Huit fichiers récupérés, lecture approfondie §3 geometry, §§1–2 compression, walks et fin de diagonal/proof, ciblée ailleurs. Titre du commit : Validate submission db91ec1c-6ea5-4798-bae0-24a49353c4b0 ; recherche commit UUID 71949bec-ddc8-4933-96ca-42263a7ed15f sans résultat. Pas de correspondance établie. checks: [] ; aucun Lean parmi les huit fichiers. Licence spécifique non identifiée (LICENSE absent à ce ref), pas de copie de source. B2 à fan-out libre, taille en portes, langage NP uniforme, borne annoncée n sqrt(log2 n)/5 à toutes longueurs assez grandes, reste zéro, projection lane_endpoint C(n)/n→infini, pas un exposant polynomial >1. Audit intégral non achevé.

Claude : https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits ; licences MIT et CC0 présentes au ref. Sept TeX et Main, DataMovement, Predictors, Language récupérés ; énoncés, imports et coûts ciblés relus. Saving : facteurs entiers avec grand coefficient et deux coupes ; Conversion : approximations, compactage, exact pour reste, bornes sur dénominateurs et erreur ; Invariant : sommes dyadiques, taille du circuit d'un terme multipliée par nombre de sites. Rien ne permet d'identifier les coûts au modèle exact F2 de ce travail. Lean README annonce 4.34.1 et trois axiomes usuels (propext, Classical.choice, Quot.sound) ; non vérifié transitivement. Lean/Lake/Elan absents. PDF listé (blob c9a23a3045a8b77f737150d491e11475c74202ab), web raw inaccessible, téléchargement local DNS échoué ; pas de rendu. Borne annoncée pour un langage P : n(log n)^c ; compatible avec P=NP comme celle de Gajesh. Ni l'une ni l'autre ne doit être confondue avec un minorant superpolynomial.

Antériorités (recherche ciblée arXiv/ECCC/STOC/FOCS/CCC) : Cai–Gorenstein, Matchgates Revisited, ToC 2014, DOI 10.4086/toc.2014.v010a007 (CC-BY) ; Brod–Galvão arXiv:1106.1863 et Brod–Childs arXiv:1308.1463 (universalité matchgates en modèles quantiques différents) ; Grochow–Pitassi arXiv:1404.3820 ; ECCC TR13-024 Compression of Boolean Functions ; STOC 2026 Lower Bounds against the Ideal Proof System in Finite Fields (fragments). Aucune revendication d'antériorité pour la construction P,Q,R,S sans comparaison plus approfondie. Les barrières : Baker–Gill–Solovay 1975 ; Razborov–Rudich 1997 ; Aaronson–Wigderson ECCC TR08-005/STOC 2008 et Chen–Hu–Ren ECCC TR25-184. Ce résultat local dépend de la structure interne des facteurs, mais ne prouve aucun franchissement des trois barrières. Ne pas prendre Wang–Wu ou une prépublication externe comme théorème audité : la preuve de cette note n'en dépend pas.
