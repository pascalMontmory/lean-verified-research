# ECDLP — identités algébriques et obstructions

[Accueil](../README.fr.md) · [English overview](../README.md) · [Vérification](../verification/README.md)

**17 théorèmes dans le corpus du 12 décembre et 27 dans le complément du 16 décembre 2026.**
Les deux ensembles ont des reçus de vérification distincts.
[Corpus initial](../verification/latest.json) · [Complément](../supplements/ecdlp/verification/latest.json) · [Audit des vingt-sept théorèmes](../supplements/ecdlp/verification/axioms.txt)

[Manifeste des 44 théorèmes et preuves OTS](../timestamps/README.md) ·
[Événement Securaw](https://www.timechain2.com/securaw/proof.php?event=fileproof-20261216233128-2268)

## Que vérifions-nous par rapport au message de Dennis Yao ?

Le [message de Dennis Yao](https://x.com/DennisYao0306/status/2133065026273726722)
relaie [Matt Corallo](https://x.com/TheBlueMatt/status/2133011040644571405)
sur la portée asymptotique du [résultat annoncé par Zhang](https://github.com/kzoacn/math/releases/tag/ec-dlog-lean-v1).
Les trois modules du complément séparent trois questions nécessaires pour
interpréter une annonce de complexité.

| Question | Ce que Lean établit ici | Ce qui reste à justifier pour une publication externe |
|---|---|---|
| Une borne sous-exponentielle finit-elle par être plus petite ? | Pour toutes constantes positives fixées, la comparaison vaut à partir d'un certain rang. | Le rang effectif, en particulier la situation à 256 bits. |
| Le prix des opérations prédit-il le coût machine ? | Un transfert de majoration sous des hypothèses explicites de couverture et de frais. | Une réalisation de ces hypothèses sur les opérations réelles. |
| Un temps en espérance borne-t-il toutes les exécutions ? | Un contre-exemple à deux issues et un critère uniforme exact dans le cadre fini. | La loi des exécutions et la portée des quantificateurs. Cette distinction intervient dans la comparaison avec Kiltz. |

Aucun des modules ne vérifie de bout en bout le théorème de Zhang. Ils
n'établissent ni une amélioration de sa constante ni un coût pratique.

## Espérance et pire cas — 7 nouveaux théorèmes

Dans le [résumé de Kiltz, version 1](https://hexagonmath.org/pdf/2612.03048v1#page=1),
la garantie de temps change selon les renseignements disponibles sur
l'ordre. Quelle différence cela fait-il de borner une espérance ?

**Une moyenne égale à 1 est compatible avec un pire coût arbitrairement élevé.**
Pour $R>1$, attribuer le coût $R$ à une issue de probabilité $1/R$ et
le coût zéro à l'autre suffit. Même si les deux probabilités sont positives,
le pire coût peut croître comme $\exp(p s_n)$ pour tout $p>0$ à une échelle
$s_n\to+\infty$.

Pour une loi finie de poids $w_i$ et $K>0$, le critère uniforme est exact.
Chaque coût est au plus $K$ fois la moyenne **pour toute famille de coûts
non négatifs** si et seulement si chaque poids vaut au moins $1/K$.
La preuve ne suppose aucune loi particulière pour les algorithmes cités.

[Étude, hypothèses et contre-exemple](../supplements/ecdlp/MEAN-WORST.md) ·
[Preuves Lean](../supplements/ecdlp/lean/ECDLP/MeanWorst.lean) ·
[Relectures](../supplements/ecdlp/REVIEWS.md)

## Du coût arithmétique aux pas machine — 11 nouveaux théorèmes

**Une borne sur des opérations facturées suffit-elle à borner le temps machine ?**
Il faut aussi couvrir toutes les étapes et contrôler les frais annexes.
Notre [étude CT-01 à CT-06](../supplements/ecdlp/TRANSFER.md) précise les
hypothèses et distingue les démonstrations locales des propositions externes.

À l'échelle $s_n$ tendant vers $+\infty$, supposons que la somme des charges,
le facteur uniforme de conversion et les frais annexes aient des taux
logarithmiques supérieurs respectifs $p,q,b$. Sous les conditions de positivité
et de couverture de [CT-03](../supplements/ecdlp/TRANSFER.md), le taux
supérieur garanti pour le coût total est

$$
\max(p+q,b).
$$

Si $q=0$ et $b\le p$, la majoration initiale est conservée.
Deux contre-exemples montrent pourquoi une majoration seule ne fournit
pas une limite exacte et pourquoi les frais omis comptent. Les preuves
ne valident aucune implémentation particulière de l'algorithme de Zhang.

[Module Lean](../supplements/ecdlp/lean/ECDLP/CostTransfer.lean) ·
[Relectures du transfert](https://github.com/pascalMontmory/lean-verified-research/blob/36c4ec12ad5607e87e32f0f7ed7b741dc169dafe/supplements/ecdlp/REVIEWS.md) ·
[Reproduire](../supplements/ecdlp/README.md)

## Complément du 16 décembre 2026 — deux coûts concurrents

**Que gagne-t-on en changeant le découpage du calcul ?** Dans le modèle
étudié par Kaiyi Zhang, le meilleur réglage donne déjà $\sqrt{12}$.
Nous généralisons le calcul à deux coefficients pour déterminer lequel
limite la borne. La preuve porte sur des fonctions réelles. Elle ne
certifie ni l'algorithme de Zhang ni un temps de calcul sur secp256k1.

### D'où vient le maximum ?

Après l'équation (10.5), le [guide de Zhang](https://github.com/kzoacn/math/blob/90fe9f2b74a83b6138af0063688356711ea81b78/preprints/Elliptic-Curve-Discrete-Logarithms-in-L-half-Time-December-16-2026/proof-guide.md)
présente un majorant de la forme $D_*(Y^{10}+Y^6 n^{d/2})$.
Le lemme [log_sum_rate](../supplements/ecdlp/lean/ECDLP/ExponentEnvelope.lean#L98)
isole le passage analytique. Soient $u_n,v_n,D_n$ trois suites réelles
strictement positives à partir d'un certain rang et $s_n\to+\infty$.
Si leurs logarithmes naturels divisés par $s_n$ tendent respectivement
vers $p,q,0$, alors

$$
\lim_{n\to\infty}\frac{\log(D_n(u_n+v_n))}{s_n}=\max(p,q).
$$

La somme est comprise entre le plus grand terme et son double.
L'écart après normalisation est donc au plus $\log(2)/s_n$ pour $n$
assez grand. La limite décrit le majorant. L'appliquer au manuscrit
demande encore de vérifier les hypothèses pour ses paramètres arrondis.

### Quand le minimum change-t-il ?

Pour $x>0$ et $a,b$ réels, on définit

$$
F_{a,b}(x)=\max\left(\frac{a}{x},\frac{b}{x}+\frac{x}{2}\right).
$$

- Si $b>0$ et $a\le 2b$, poser $t=\sqrt{2b}$. Le minimum vaut $t$,
  uniquement en $x=t$. L'écart est au moins $(x-t)^2/(2x)$.
  Preuves [gap](../supplements/ecdlp/lean/ECDLP/ExponentEnvelope.lean#L12)
  et [unique_min](../supplements/ecdlp/lean/ECDLP/ExponentEnvelope.lean#L20).
- Si $a>0$ et $2b\le a$, poser $t=\sqrt{2(a-b)}$. Les deux termes
  coïncident en $t$, unique minimum de valeur $a/t$.
  Preuve [crossing_min](../supplements/ecdlp/lean/ECDLP/ExponentEnvelope.lean#L69).
  L'hypothèse $a>0$ compte. Pour $a=0,b=-2$, les points 1 et 2 donnent
  tous deux le minimum zéro.
  [Contre-exemple formalisé](../supplements/ecdlp/lean/ECDLP/ExponentEnvelope.lean#L92).

Pour $t>0$ et $a<t^2$, le [critère exact](../supplements/ecdlp/lean/ECDLP/ExponentEnvelope.lean#L43) est

$$
\left(\exists x>0,\ F_{a,b}(x)<t\right)\iff 2b<t^2.
$$

Avec [les coefficients 10 et 6 du guide](../supplements/ecdlp/lean/ECDLP/ExponentEnvelope.lean#L37),
diminuer uniquement 10 laisse le minimum à $\sqrt{12}$. Tant que $a<12$,
passer sous ce seuil équivaut à $b<6$. Pour $a=10$, le changement de
régime a lieu à $b=5$. Ce seuil appartient à cette expression de coût.

### Portée asymptotique

Pour tous réels fixés $c,r>0$ et tout réel $n$ assez grand,

$$
c\sqrt{n\log n}<rn,\qquad
\exp(c\sqrt{n\log n})<\exp(rn).
$$

Les preuves [sur les exposants](../supplements/ecdlp/lean/ECDLP/ExponentEnvelope.lean#L56)
et [sur les exponentielles](../supplements/ecdlp/lean/ECDLP/ExponentEnvelope.lean#L88)
ne donnent aucun seuil numérique à 256 bits.

### Sources et vérification

- Kaiyi Zhang, [A machine-checked subexponential algorithm for elliptic curve discrete logarithms, v1](https://github.com/kzoacn/math/releases/tag/ec-dlog-lean-v1).
  L'auteur annonce une formalisation pour une constante existentielle
  dans cette [révision](https://github.com/kzoacn/math/tree/da1a0f64cfafdffb6dc58934c458d2684a0ea0b2).
- Kaiyi Zhang, [Elliptic Curve Discrete Logarithms in L[1/2] Time, v1](https://github.com/kzoacn/math/releases/tag/ec-dlog-sqrt12-v1).
  Le théorème 1.2 concerne un autre algorithme. L'auteur donne une
  démonstration mathématique pour la constante explicite et signale
  une formalisation partielle. Le calcul du minimum pour 10 et 6 figure
  déjà dans son guide.
- Les messages de [Matt Corallo](https://x.com/TheBlueMatt/status/2133011040644571405)
  et [Dennis Yao](https://x.com/DennisYao0306/status/2133065026273726722)
  ont orienté la recherche bibliographique.

[Reproduire le contrôle du complément](../supplements/ecdlp/README.md).
La vérification locale couvre nos énoncés. Les preuves externes de Zhang
n'ont pas été rejouées dans ce contrôle. Aucun horodatage antérieur du
corpus ne couvre le complément.

## Corpus du 12 décembre 2026 — 17 déclarations

Ces lemmes concernent des identités algébriques, des inégalités explicites et
des obstructions à certaines compressions. Ils ne formalisent pas un algorithme
complet de logarithme discret, ne prouvent aucun temps d'attaque et ne montrent
aucune récupération de clé. Les fonctions polynomiales et les paramètres
sont définis dans Lean ; une interprétation cryptographique demande d'autres preuves.

## Formules, hypothèses et limites

### Décomposition exacte de phase et convolution

Dans un monoïde commutatif, pour $a,b,j_1,j_2,t_1,t_2\in\mathbb N$ et
$\omega^{ab}=1$ :

$$
\omega^{(bj_1+j_2)(t_1+at_2)}
=(\omega^b)^{j_1t_1}\omega^{j_2t_1}(\omega^a)^{j_2t_2}.
$$

La version à sommes finies est vérifiée dans un semi-anneau commutatif.
Dans le même cadre, la convolution pondérée satisfait

$$
\left(\sum_{i<n}a_iB^i\right)\left(\sum_{j<n}b_jB^j\right)
=\sum_{i<n}\sum_{j<n}a_ib_jB^{i+j}.
$$

Il s'agit des identités algébriques utilisées dans une décomposition de
Cooley–Tukey, sans preuve de correction d'une implémentation FFT ni de
construction de racines de l'unité.
[Phase, sommes et convolution](../lean/ECDLP/ArithmeticPacking.md).

### Retenues, relèvement et paramètres

Pour des entiers $B,c_i,z_i,k_i$ satisfaisant
$c_i+k_i=z_i+Bk_{i+1}$ pour $i<n$ :

$$
\sum_{i<n}c_iB^i+k_0=\sum_{i<n}z_iB^i+k_nB^n.
$$

Pour des naturels $x,y<p$, l'égalité $x\bmod p=y\bmod p$ implique $x=y$.
Les inégalités réelles de la région proposée donnent

$$
4\varepsilon<\delta,\quad \delta+96\varepsilon<1
\quad\Longrightarrow\quad \varepsilon<\frac1{100}.
$$

Le choix $\delta=1/8$, $\varepsilon=1/128$ satisfait les contraintes vérifiées.
Pour $q\ge2$ et $0\le A\le6$, un modèle de coût normalisé satisfait

$$
2(6+A)^2\le\frac{(3q+A)^2q}{q-1}.
$$

Ce sont des identités et des inégalités sur les expressions indiquées,
sans borne de complexité du problème ECDLP.
[Retenues et inégalités](../lean/ECDLP/ArithmeticPacking.md).

### Enveloppe d'exposants et polynôme symétrique

Pour $b\ge0$, $m,t>0$ :

$$
\frac{2b}{t}\le\frac bm+\frac{mb}{t^2},\qquad
\left.\left(\frac bm+\frac{mb}{t^2}\right)\right|_{m=t}=\frac{2b}{t}.
$$

Dans un anneau commutatif, le polynôme défini dans le module vérifie

$$
S_3(x,y,z)=x^2y^2+x^2z^2+y^2z^2-2xyz(x+y+z)-28(x+y+z)
=(xy+xz+yz)^2-4(x+y+z)(xyz+7).
$$

Si $\beta^2+\beta+1=0$, alors $S_3(x,\beta x,\beta^2x)=0$.
Cette annulation polynomiale n'extrait aucun scalaire inconnu. Le théorème
ne construit pas la loi de groupe d'une courbe elliptique.
[Enveloppe et identités polynomiales](../lean/ECDLP/Obstructions.md).

### Une contrainte locale ne distingue pas la parité complète

Soient un ensemble fini $I$, $S\subseteq I$ et $j\notin S$. Toute affectation
$a:I\to\mathbb Z/2\mathbb Z$ admet un prolongement $b$ conservant les valeurs
sur $S$ avec $\sum_i b_i=0$. Par conséquent, si une contrainte dépend seulement
des coordonnées de $S$ et accepte toutes les affectations de parité paire,
elle accepte toutes les affectations.

La version pour une clause omettant un bit, la parité opposée de $d$ et $n-d$
pour $n$ impair et $d\le n$, et une identité booléenne sur deux étiquettes
opposées sont également vérifiées. Ces résultats portent sur les contraintes
définies, sans borne générale de cryptanalyse.
[Complétion et obstructions](../lean/ECDLP/Obstructions.md).

## Attribution et lecture anglaise

La factorisation de Cooley–Tukey, la convolution et le polynôme de Semaev
sont des antécédents mathématiques, pas des inventions revendiquées ici.
Les nouveaux éléments de cette version sont leur inclusion dans la collection,
la recompilation commune et la documentation de leur portée.

**English scope.** Seventeen exact lemmas cover phase/sum factorization,
weighted convolution, carries, parameter inequalities, a polynomial identity
and finite parity obstructions. Original mathematical source bytes are
preserved. These are not a formalization of a complete ECDLP algorithm,
a runtime theorem, or a practical cryptanalytic speedup.

## Catalogue exhaustif des preuves

<details>
<summary>Ouvrir les 17 déclarations et leurs sources Lean</summary>

## ArithmeticPacking

[Source intégrale](../lean/ECDLP/ArithmeticPacking.lean) · [Lecture Markdown](../lean/ECDLP/ArithmeticPacking.md)

- [`ECDLPArithmetic.block_count_tradeoff`](../lean/ECDLP/ArithmeticPacking.lean#L99)
- [`ECDLPArithmetic.bounded_residue_unique`](../lean/ECDLP/ArithmeticPacking.lean#L63)
- [`ECDLPArithmetic.carry_telescope`](../lean/ECDLP/ArithmeticPacking.lean#L68)
- [`ECDLPArithmetic.cooley_tukey_phase`](../lean/ECDLP/ArithmeticPacking.lean#L19)
- [`ECDLPArithmetic.cooley_tukey_sum`](../lean/ECDLP/ArithmeticPacking.lean#L30)
- [`ECDLPArithmetic.packing_parameter_ceiling`](../lean/ECDLP/ArithmeticPacking.lean#L93)
- [`ECDLPArithmetic.product_as_weighted_convolution`](../lean/ECDLP/ArithmeticPacking.lean#L47)
- [`ECDLPArithmetic.proposed_parameters`](../lean/ECDLP/ArithmeticPacking.lean#L86)

Exact Cooley-Tukey phase/sum factorization under w^(a*b)=1, finite weighted convolution and carry identities, bounded residue uniqueness, and explicit real parameter inequalities. No complete FFT implementation, finite-field construction, contraction algorithm or ECDLP runtime bound.

## Obstructions

[Source intégrale](../lean/ECDLP/Obstructions.lean) · [Lecture Markdown](../lean/ECDLP/Obstructions.md)

- [`ECDLPCompression.cm_orbit_automatic_zero`](../lean/ECDLP/Obstructions.lean#L49)
- [`ECDLPCompression.even_completion`](../lean/ECDLP/Obstructions.lean#L64)
- [`ECDLPCompression.exponent_balance_attained`](../lean/ECDLP/Obstructions.lean#L30)
- [`ECDLPCompression.exponent_balance_bound`](../lean/ECDLP/Obstructions.lean#L19)
- [`ECDLPCompression.invariant_predictor_pair`](../lean/ECDLP/Obstructions.lean#L110)
- [`ECDLPCompression.local_constraint_is_trivial`](../lean/ECDLP/Obstructions.lean#L80)
- [`ECDLPCompression.negation_flips_parity`](../lean/ECDLP/Obstructions.lean#L105)
- [`ECDLPCompression.semaev3_symmetric`](../lean/ECDLP/Obstructions.lean#L42)
- [`ECDLPCompression.short_clause_not_implied`](../lean/ECDLP/Obstructions.lean#L95)

Exact exponent-envelope inequality for b>=0 and m,t>0; polynomial Semaev identity; CM-orbit zero under beta^2+beta+1=0; finite parity-completion and locality obstructions, complement parity, and a Boolean prediction-pair identity. No elliptic-curve group formalization, cryptanalytic attack or speedup.

</details>
