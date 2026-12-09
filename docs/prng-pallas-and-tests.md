# Pallas, Threefry et diagnostics statistiques

[Catalogue des 317 théorèmes PRNG/TACM](prng-tacm.md) · [Portée TACM](tacm-coverage.md) · [Sources exactes](../provenance/prng-tacm-sources.json)

Les 55 énoncés ajoutés dans cette extension sont des preuves mathématiques
nouvelles du 9 décembre 2026. Ils formalisent des propriétés tirées des travaux
archivés ; ils ne transforment pas les anciens tests Python ou TPU en preuves Lean.
Le catalogue relie chaque énoncé à sa déclaration complète.

## Pallas et moteurs

| Source et résultat | Preuve | Portée |
| --- | --- | --- |
| Produit spécialisé $x\bigl(1+2(x\bmod2)\bigr)$ | [PallasArithmetic](../lean/PRNG/PallasArithmetic.lean) | Pour tout entier $0 \le  x < 2^{32}$, recomposition exacte de la partie basse et de la retenue ; retenue au plus 2. |
| Multiplication portable avec morceaux de 16 bits | [WideMultiply](../lean/PRNG/WideMultiply.lean) | Identité de recomposition et quotient haut exact ; les intermédiaires $t$ et $u$ restent sous $2^{32}$ lorsque les quatre morceaux sont sous $2^{16}$. |
| Adresses Pallas $128(b\,n_{\mathrm{lignes}}+\ell)+c$ | [PallasArithmetic](../lean/PRNG/PallasArithmetic.lean) | Injectivité sous les bornes explicites de ligne et colonne. |
| Threefry2x32 | [Threefry](../lean/PRNG/Threefry.lean) | Inverse du mélange addition–rotation–XOR sur `BitVec 32`, injectivité des injections de clé, puis du bloc complet à 20 tours. |
| Deux sites de dropout par étape | [DropoutIndex](../lean/PRNG/DropoutIndex.lean) | Adresses distinctes avec $\mathrm{mot}<\mathrm{stride}$, couche 0 ou 1 ; absence de débordement sous une borne explicite. |
| Décalage numérique XOR du prototype Sobol | [DropoutIndex](../lean/PRNG/DropoutIndex.lean) | Involution et injectivité pour un vecteur de décalage fixé. |

Le modèle Threefry reprend les huit rotations $13, 15, 26, 6, 17, 29, 16, 24$,
la constante de parité `0x1BD11BDA` et les injections de sous-clés des cinq
groupes de quatre tours. Le noyau Pallas archivé réduit ensuite le bloc de
64 bits à **32 bits par XOR des deux mots**. La preuve d’injectivité du bloc
ne concerne pas cette réduction : le module conserve le contre-exemple
$0\mathbin{\mathrm{xor}}0=1\mathbin{\mathrm{xor}}1$.

Threefry est un algorithme de Random123 : Salmon, Moraes, Dror et Shaw,
[*Parallel Random Numbers: As Easy as 1, 2, 3*](https://www.thesalmons.org/john/random123/papers/random123sc11.pdf).
Les optimisations Montmory et le portage Pallas sont distingués de cet algorithme.

La compilation JAX/XLA, les exécutions natives TPU, l’indépendance des masques,
les sémantiques `split`/`fold_in`, la récurrence en code de Gray et la faible
discrépance de Sobol restent hors de ces preuves. Aucun gain de débit matériel
n’est déduit de Lean.

## χ² de Pearson

Pour des effectifs attendus strictement positifs, le module
[Pearson](../lean/PRNG/Pearson.lean) définit

$$
X^2=\sum_i\frac{(c_i-e_i)^2}{e_i}.
$$

Il vérifie la positivité, le cas nul exactement lorsque $c=e$, le développement
algébrique et le passage des effectifs aux fréquences. Pour $q>0$, $N\ne 0$
et $\sum_i c_i=N$, il donne

$$
X^2=\frac qN\sum_i c_i^2-N.
$$

Pour les fréquences $p_i=c_i/N$, l’inégalité de Cauchy–Schwarz donne aussi

$$
\left(\sum_i |p_i-1/q|\right)^2\leq
\sum_i\frac{(p_i-1/q)^2}{1/q}.
$$

Cette dernière borne concerne **l’histogramme observé**. Elle ne mesure pas
la distance entre la loi inconnue du générateur et l’uniforme.
L’espérance $q-1$ est démontrée sous les hypothèses explicites
$\mathbb E[(C_i-N/q)^2]=(N/q)(1-1/q)$ ; la déduction de ces moments depuis un
modèle multinomial reste à formaliser.

Aucune approximation asymptotique par une loi χ², exactitude de `scipy.stats.chi2.sf`,
calibration Wilson–Hilferty, ou p-valeur sous dépendance n’est certifiée ici.
Le [NIST rappelle le caractère approximatif et les conditions du test de Pearson](https://www.itl.nist.gov/div898/handbook/eda/section3/eda35f.htm).
Les paires temporelles chevauchantes nécessitent une analyse particulière : les
[identités de leur opérateur de covariance](../lean/PRNG/OverlapCovariance.lean)
ne constituent pas encore une preuve de loi limite.

## Radar, corrélation et ratios de lobes

Le module appelé « radar » dans les sources de l’API réutilise les métriques
PRNG. [RadarDiagnostics](../lean/PRNG/RadarDiagnostics.lean) formalise
l’énergie au retard nul, Cauchy–Schwarz, le changement d’échelle de la
corrélation et les propriétés des ratios suivants, pour une famille finie
non vide de lobes $r_{i}$ et un pic central $E$ :

$$
\mathrm{PSLR}=\frac{\max_i |r_i|}{|E|},\qquad
\mathrm{ISLR}_{\mathrm{API}}=\frac{\sum_i |r_i|}{|E|}.
$$

Les deux ratios sont positifs ou nuls et $\mathrm{PSLR}\le\mathrm{ISLR}_{\mathrm{API}}$.
Sous les hypothèses $E\ne 0$ et $\vert r_{i}\vert \le \vert E\vert$, Lean vérifie $\mathrm{PSLR}\le1$ et
$\mathrm{ISLR}_{\mathrm{API}}\le n_{\mathrm{lobes}}$. Ces hypothèses de bornes sur les lobes sont
explicites ; ce module ne dérive pas toute l’autocorrélation apériodique du
code NumPy. Le cas $E=0$ renvoie zéro dans la convention formalisée.
La famille vide est traitée séparément dans le code API et n’est pas incluse
dans la définition Lean du maximum.

L’ISLR de cette API additionne les **amplitudes absolues**, sans carré.
La convention doit être conservée dans toute comparaison avec un indicateur
fondé sur l’énergie. Le module vérifie également l’identité
$\frac{f_s}{N}P=\frac{f_s^2P}{f_sN}$, utile pour repérer les
conventions de normalisation du périodogramme. Il ne prouve ni Parseval,
ni la FFT, ni une densité spectrale unilatérale. Les unités et le repliement
des fréquences sont décrits dans la [documentation SciPy](https://docs.scipy.org/doc/scipy/reference/generated/scipy.signal.periodogram.html).

## Optimisations et garantie Monte Carlo

[MarkovOptimization](../lean/PRNG/MarkovOptimization.lean) démontre que
l’encodage $q\,d+s$, avec $s<q$, est injectif et
conserve exactement les comptages. C’est la justification mathématique
pour remplacer la boucle de comptage par un histogramme vectorisé. Le temps
d’exécution et les types entiers NumPy ne font pas partie de cette preuve.

Le même module établit que concaténer une liste de tirages avec ses opposés,
puis ne garder que la longueur initiale, rend la liste initiale. Cette
opération n’introduit donc aucun tirage antithétique supplémentaire.

[FlowMSE](../lean/PRNG/FlowMSE.lean) construit les marginales et lois de paires
à partir d’une loi finie de seeds $\mu$, de sorties $U_{i}$, et d’une loi cible $\nu$.
Pour `f∈[a,b]`, $N>0$, $I=\mathbb E_\nu[f]$, $v=\operatorname{Var}_\nu(f)$ et
$\widehat I=N^{-1}\sum_i f(U_i)$, il vérifie

$$
|E_\mu[\widehat I]-I|\leq\frac{b-a}{N}\sum_i\delta_i,
\qquad
E_\mu[(\widehat I-I)^2]\leq\frac vN+
\frac{(b-a)^2}{N^2}\left(\sum_i\delta_i+\sum_{i\ne j}\eta_{ij}\right),
$$

où $\delta_i=\operatorname{TV}(\mathcal L(U_i),\nu)$ et $\eta_{ij}=\operatorname{TV}(\mathcal L(U_i,U_j),\nu\otimes\nu)$.
La seconde somme porte sur **toutes les paires ordonnées distinctes**.
Aucune indépendance ni stationnarité n’est supposée. Ces distances doivent
être établies séparément ; les scores empiriques de l’API ne les remplacent pas.

Les nouveaux fichiers ne sont pas couverts par les anciens reçus Securaw/OTS.
