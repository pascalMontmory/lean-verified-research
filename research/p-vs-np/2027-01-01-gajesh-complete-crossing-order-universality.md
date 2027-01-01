# 1er janvier 2027 — NAND et COPY après contraction complète d'un ordre du croisement

Statut : calcul fini exact et preuve écrite reproductible, non Lean-certifiée ; nouveauté non établie. Note de recherche distincte des preuves certifiées. Pas de nouveau minorant de taille générale.

## Difficulté unique

La dernière note (2027-01-01-gajesh-actual-fermionic-factor-universality.md) isolait le facteur droit d'un produit de l'équation (6) de geometry.md, en fixant notamment l'indice du multiplicateur. Peut-on encore obtenir une porte non linéaire en conservant LES DEUX facteurs compagnons, en sommant tous les indices intermédiaires et tous les indices du multiplicateur, et en effectuant l'inversion C^{-1} prescrite ? Oui, pour un ordre entier. Il reste nécessaire de distinguer les deux ordres, ce qui ne constitue pas une opération gratuite sur l'identité complète.

## 1. Calcul des deux ordres

Ecrire e(A)=2h(A)=somme des (2j+1) pour j dans A. Noter f(J,A,B) le coefficient de <A|Y_J|B> à son unique exposant possible (e(A)-e(B)-e(J))/2, zéro si cet exposant est non entier. Sur F2 le coefficient est la parité des bijections compatibles : choisir toutes les insertions de A\B et suppressions de B\A, plus des paires insertion/suppression sur un sous-ensemble des modes communs, pour obtenir |J| opérateurs. A chaque bijection des indices de J vers ces opérateurs, multiplier les binomiaux binom(r,i) pour une insertion r, binom(-r-1,i) pour une suppression r. Il s'agit du normal ordering de la source, sans ajouter les termes scalaires de commutation au sein d'un bloc. En caractéristique 2, les signes sont triviaux. Ceci fournit une énumération finie directe, indépendante d'un algorithme pfaffien.

Pour I,J de même cardinalité et L=h(I)+h(J)-1, s entier, extraire le coefficient z^{-s-1}w^s dans (z+w)^L des deux ordres séparément :
 U_{I,J}(A,B)= somme_{a=0}^L binom(L,a) somme_{T:e(T)=e(B)+e(J)+2(s-a)} f(I,A,T) f(J,T,B).
 V_{I,J}(A,B)= somme_{a=0}^L binom(L,a) somme_{T:e(T)=e(B)+e(I)+2(-s-1-L+a)} f(J,A,T) f(I,T,B).
Ces formules sont pour e(A)=e(B). Sinon les deux coefficients sont nuls, car l'exposant total impose une variation d'énergie nulle. Il faut prendre ce test AVANT d'évaluer les f : ignorer ce point produit de faux NAND (voir test négatif).

Les sommes portent sur TOUS les a et T admis, y compris les contributions qui s'annulent. Dans le bloc cardinalité quatre à H=10, les états sont
 I0=(0,1,2,3), I1=(0,1,2,4), I2=(0,1,2,5), I3=(0,1,3,4).
La matrice C=(det[binom(i+j,i)]) est
 [[1,0,0,0],[0,1,1,1],[0,1,0,1],[0,1,1,0]],
 et son inverse sur F2 est
 [[1,0,0,0],[0,1,1,1],[0,1,1,0],[0,1,0,1]].
Les autres blocs de cardinalité ne contribuent pas à cette inversion. Pour le port I fixé à I2, la première branche transformée est donc U'=U_{I1,J}+U_{I2,J}, et V'=V_{I1,J}+V_{I2,J}. Pour les deux blocs d'énergie on emploie respectivement L=18 et L=19 quand J=I2 ou I3. Fixer E=21/2, s=-12, et J_x=I_{2+x}.

Théorème fini : avec le MEME H,E,s et port I fixé, les restrictions suivantes de U' sont des portes.
- NAND : B_0=(0,2,7), B_1=(0,4,5), A_0=(0,2,7), A_1=(0,3,6). Toutes ces occupations ont e=21 et cardinalité 3.
- COPY : B_0=(0,1,6), B_1=(1,2,4), A_0=(0,2,5), A_1=(0,1,6). Toutes ont e=17 et cardinalité 3.

Dans l'ordre lexicographique z,x,y, compter les produits non nuls de coefficients déjà réduits modulo 2 et les additionner dans les entiers, incluant la combinaison des deux lignes de C^{-1} :
 NAND U' : 2,2,6,1,3,5,3,2 ; V' : 51,14,96,3,29,9,27,6.
 COPY U' : 3,4,2,2,2,4,4,3 ; V' : 35,24,28,22,45,22,94,27.
Ce sont des comptes de produits de COEFFICIENTS BINAIRES, pas les coefficients entiers d'une identité signée. Le code joint énumère intégralement ces sommes. Pour les états intermédiaires, une récursion choisit les indices croissants i avec 2i+1 au plus l'énergie restante, jusqu'à épuisement exact. Elle parcourt tous les sous-ensembles de l'énergie demandée une fois. Les binomiaux négatifs sont évalués modulo 2 par binom(k-n-1,k) pour n<0. Les bijections sont énumérées explicitement. Les deux tableaux donnent U'=00011110 pour NAND et U'=10000001 pour COPY ; en particulier U'(A_z,J_x,B_y)=[z=1-xy] et U'(A_z,J_x,B_y)=[z=x=y]. La somme U'+V' vaut respectivement 10000000 et 00001000, exactement [I2=J][A=B]. Le code vérifie également l'identité avant inversion pour les quatre I de ce bloc, et non seulement pour les deux lignes retenues.

C'est une extension stricte du test précédent : aucun état T, aucune valeur a, aucun facteur compagnon n'est supprimé, et le véritable changement de base a été effectué. La sélection du PREMIER ORDRE est la seule sélection interne restante. Les deux entrées J et B appartiennent au même côté de sa bipartition. Les restrictions d'alphabet sont des masques explicites sur les ports externes du tenseur fini ; il n'est pas affirmé qu'ils correspondent aux choix de préfixes ou aux placements de toutes les étapes de compression.md, ni que les ports séparés soient disponibles au niveau physique après regroupement. Pas de réduction à une classe de contractions de tous les historiques licites.

## 2. Annulation couplée : impossibilité de ne garder que des historiques à coefficient constant

Sur chacun des deux gadgets ci-dessus il existe des frontières p(0),p(1) donnant (U',V')=(0,1),(1,1). Pour NAND prendre 000,011 ; pour COPY prendre 100,000. Pour r croisements indépendants, indexer un historique par S sous-ensemble de [r] où l'ordre U' est choisi, les autres choisissant V'. Sur la frontière p(t_i) par croisement, t dans {0,1}^r, l'historique S a valeur produit_{i dans S} t_i. Si un repondérage fixe (w_S dans F2) des historiques doit préserver l'identité complète sur TOUTES ces frontières, alors pour chaque T sous-ensemble de [r],
 somme_{S sous-ensemble de T} w_S = [T=vide].
Pour T vide, w_vide=1. Par induction sur |T|, la somme des coefficients strictement inclus est 2^{|T|}-1=1 dans F2, donc w_T=1 pour T non vide. Tous les historiques sont nécessaires dans CETTE écriture, même en permettant des repondérations globales arbitraires plutôt que des suppressions locales. Les coefficients n'ont pas le droit de dépendre de la frontière, et les tenseurs des historiques restent inchangés.

Cette rigidité n'est pas un minorant du nombre de bits pour décrire les historiques : une règle uniforme décrit les 2^r coefficients égaux à 1. Elle ne s'applique pas à une réécriture nouvelle, à des groupements, à une sélection dépendante de l'entrée ou à une contraction privée laissée non évaluée. La réduction des croisements vise précisément des réécritures nouvelles ; ne pas présenter cette preuve comme une réfutation de Gajesh.

Tentatives non équivalentes : (A) isoler un gadget sans fixer l'indice a ni T : succès ci-dessus ; (B) le conserver en supprimant l'autre ordre dans un produit de croisements, éventuellement via un masque global constant : échec démontré. Une troisième piste, non résolue, est de remplacer les deux ordres par une représentation à index commun succincte qui conserve leur somme sous regroupement et fusion de facteurs arbitraires. La conjecture de travail doit imposer le coût des masques et du routage physique, pas seulement la taille d'un tableau de coefficients. Les exemples ci-dessus sont des tests minimaux d'un invariant préservant les deux ordres.

## 3. Lien avec Claude et IPS/EF

Le passage F2 vers le groupe dyadique modulo 1 ne préserve pas les dénominateurs arbitraires. Par exemple pour NAND à 011, U'=V'=1 et la cible binaire vaut zéro. Relever les deux valeurs à 1 dans Z puis multiplier par 1/4 donne 1/2, pas zéro modulo 1. Le relèvement à l'échelle 1/2 seulement est compatible avec la parité. Il faut une correction entière des retenues (et payer sa représentation) pour transférer le calcul aux sommes de invariant.tex, dont les exposants tau varient. Ni cette correction avec gain, ni une réduction de la taille par terme, ni un certificat IPS formel stable sous extensions arbitraires ne sont fournis. Le résultat ne présuppose aucune évaluation de la contraction globale de Gajesh, et n'attaque pas directement sa diagonalisation.

## 4. Contrôles effectués

Script tests/complete_crossing_order_test.py, Python 3.13.5, arithmétique exacte sans dépendance : 16 entrées de C*C^{-1}, 64 identités de croisement avant inversion, 16 identités et portes après inversion, 8 cas d'énergie totale incorrecte rejetés, 65812 vecteurs de coefficients de masques exhaustivement testés pour r=1,2,3,4. Toutes assertions réussies. SHA256 17e4c453688428e55aa446c6d4b27ce1c17cdd72a3556a8e57035e4c46bab987 ; blob Git fdcee06610be70e2cc38e700162ce82de1f8adb0. Le script ne prétend pas simuler une compression entière ni tester la borne asymptotique. L'essai initial d'un NAND à énergie de sortie 19 et énergie d'entrée 17 a été rejeté après correction explicite de la condition d'exposant ; ne pas reprendre cette fausse table.

## 5. Provenance et audit

Branche research/p-vs-np, tête initiale 084ad8d4f787acc68875122b2ca4cc03208442e4. README.fr.md, docs/complexity.md, les quatre fichiers Lean demandés et leurs compagnons Markdown récupérés, leurs énoncés revus ; commit historique cee50932184204f31f5347b1e4234f3611c56a98 et son diff consultés. Inventaire du journal et relecture ciblée des deux notes les plus pertinentes, pas relecture exhaustive. Ces modules attestent des obstructions restreintes, non des minorants généraux.

Gajesh : https://github.com/Layr-Labs/circuitbreaker-llm-verifier/commit/6cec711c03c2c0ed2acd857c193e5049b9487b74, 15 décembre 2026 à 20:04:12 UTC. Huit fichiers récupérés, geometry.md blob 2a901929ab277f0edad4be5fc9e8e76bbc9b6d99 §3 et compression.md §3 (18) relus en priorité. Titre Validate submission db91ec1c-6ea5-4798-bae0-24a49353c4b0 ; aucune correspondance avec 71949bec-ddc8-4933-96ca-42263a7ed15f établie. checks: [] ; pas de Lean parmi les huit fichiers. Licence spécifique non identifiée (LICENSE, LICENSE.md absents à ce ref), pas de reproduction de la source. Modèle exact non uniforme B2 à fan-out libre, langage uniforme NP, borne annoncée N sqrt(log2 N)/5 à toute longueur assez grande, reste soustractif nul, projection lane_endpoint C(N)/N -> infini, pas un exposant polynomial >1. Audit intégral non achevé ; notre calcul local ne valide pas toute la chaîne.

Claude : https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits ; licences MIT et CC0 présentes au ref. Les sept TeX demandés et Main, DataMovement, Predictors, Language ainsi que Statements et README Lean récupérés, lecture ciblée. Saving utilise des coefficients entiers et un facteur 2^N, conversion paie les lectures de tables (approximation, compaction, reste exact), invariant compte le coût d'un terme multiplié par les sites, diagonalisation produit la contradiction de 1/2 modulo 1. DataMovement.lean sépare l'existence d'une Stage et son absence ; ne pas transformer cette disjonction en deux minorants indépendants. Statements.lean définit SuperlinearBound, Language.lean en déduit NoLinearCircuits, Main appelle la chaîne des preuves. README déclare Lean 4.34.1 et trois axiomes usuels propext, Classical.choice, Quot.sound ; audit transitif et compilation non exécutés (lean, lake, elan absents). PDF listé (blob c9a23a3045a8b77f737150d491e11475c74202ab) ; deux accès web au PDF échoués, rendu non obtenu. Borne annoncée pour un langage P : n(log n)^c ; compatible avec P=NP comme Gajesh. Les coûts des deux modèles ne sont pas identifiés.

Antériorités : recherche ciblée arXiv/ECCC/STOC/FOCS/CCC. Brod-Galvao arXiv:1106.1863 et 1207.2126 (matchgates quantiques, autre modèle) ; ITCS 2026 Vanishing Signatures, Orbit Closure, and the Converse of the Holant Theorem, DOI 10.4230/LIPIcs.ITCS.2026.32 (contractions de signatures) ; Kabanets-Kolokolova ECCC TR13-024 (compression de tables de vérité, autre tâche) ; Forbes et al., CCC 2016, DOI 10.4230/LIPIcs.CCC.2016.32 (minorants d'IPS restreints). Originalité de ces deux tables finies et de leur utilisation dans la procédure de Gajesh non établie. Barrières Baker-Gill-Solovay, Razborov-Rudich, Aaronson-Wigderson et Chen-Hu-Ren ECCC TR25-184/ITCS 2026 : aucun franchissement revendiqué ; le calcul emploie la structure des facteurs mais ne donne pas une méthode de séparation de P et NP.
