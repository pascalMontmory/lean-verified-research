# ECDLP — identités algébriques et obstructions

[Accueil](../README.fr.md) · [English overview](../README.md) · [Vérification](../verification/README.md)

**17 déclarations dans deux modules mathématiques**, importées sans modification
de leurs sources historiques. Les dates Git et l'ancien journal de contrôle
ne valent pas nouvel horodatage public ; le reçu courant couvre cette publication.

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
