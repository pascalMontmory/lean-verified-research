# Collatz–Montmory : fonctions, rebonds et bornes vérifiés

[Catalogue des 57 énoncés](collatz-montmory.md) · [English](collatz-montmory-scope.en.md) · [Vérification](../verification/latest.json) · [Sources inspectées](../provenance/collatz-montmory-sources.json)

Cette formalisation du 9 décembre 2026 reprend des formules exactes des travaux
sur Collatz, les changements de borne et les comptages filtrés. Les six modules
contiennent **57 théorèmes et lemmes**. Les types Lean, avec leurs hypothèses,
définissent la portée de chaque résultat. Les documents historiques entiers ne
sont pas déclarés vérifiés.

## Deux accélérations, deux comptages d'étapes

La transformation utilisée pour les bornes de temps est :

```math
T(n)=\begin{cases}n/2&n\equiv0\pmod2,\\(3n+1)/2&n\equiv1\pmod2.\end{cases}
```

L'autre transformation, appliquée à un départ impair, retire **tous** les
facteurs de deux :

```math
U(n)=\frac{3n+1}{2^a},\qquad
2^aU(n)=3n+1,\quad a\ge1,\quad U(n)\text{ impair}.
```

`stripTwos` est une fonction récursive totale qui effectue ces divisions.
Lean prouve la positivité et l'imparité de son résultat pour une entrée positive,
l'existence d'une factorisation exacte, puis le lien avec les itérations de $T$ :
$U(n)$ est le premier impair rencontré après le départ. Ce lien inclut la parité
paire de toutes les étapes intermédiaires. Le cas $n=1$ est inclus : le cycle
de $T$ est $1 \to  2 \to  1$, et $U(1)=1$.

Les modules prouvent aussi que $3$ ne divise pas $U(n)$ et que, pour $n>1$,
une factorisation avec $a\ge 2$ implique $U(n)<n$. Ils ne prouvent pas que chaque
itération impaire descend.

Sources : [OddDynamics](../lean/CollatzMontmory/OddDynamics.lean) et
`oddStep_is_first_odd` dans [Rebounds](../lean/CollatzMontmory/Rebounds.lean).

## Borne 89 : certificat fini et transfert exact

Le noyau Lean vérifie directement les **89 départs de 1 à 89** : chacun atteint
1 en au plus **73 itérations de $T$**. Le départ 73 atteint 1 pour la première
fois à l'étape 73 ; ce majorant uniforme est donc atteint.

Pour un départ positif quelconque dont la première entrée sous 89 a lieu à
l'étape $k$, il existe une première entrée en 1 à une étape $t\le k+73$ :

```math
\tau_{89}(n)=k<\infty\quad\Longrightarrow\quad\tau_1(n)\le k+73.
```

La prémisse est indispensable : le certificat ne prouve pas que tous les
entiers entrent sous 89. Le nombre 73 compte les itérations de $T$, et non les
sauts de $U$ ni les étapes de la convention non accélérée $3n+1$.

Les vérifications finies utilisent `decide`, avec réduction contrôlée par le
noyau Lean. Elles ne s'appuient sur aucun fichier de résultats Python, aucune
simulation ou évaluation native non vérifiée. Le lemme `reachesWithin_iff`
relie le calcul booléen à l'existence mathématique d'une étape d'entrée.

Source : [BoundCertificates](../lean/CollatzMontmory/BoundCertificates.lean),
`below89_certificate`, `below89_firstHit`, `bound89_sharp`, `bound89_transfer`.

## Changement de borne et correction des scores

Un témoin `firstHit B n k` signifie que $T^k(n)\le B$ et que toutes les étapes
précédentes sont strictement au-dessus de $B$. Aucun temps fini n'est postulé
pour chaque entier. À partir d'une étape d'entrée connue, Lean construit un
premier instant et en prouve l'unicité.

Pour $B_{1}\le B_{2}$, la décomposition exacte des témoins donne :

```math
\tau_{B_1}(n)=\tau_{B_2}(n)+\tau_{B_1}(E_{B_2}(n)),\qquad
1\le E_{B_2}(n)\le B_2.
```

Les énoncés formels demandent les témoins d'entrée nécessaires ; la propriété
de suffixe construit le témoin terminal à partir des deux premières entrées.
La concaténation est vérifiée avec la minimalité, pas seulement avec l'égalité
des états finaux.

Pour le score $K=L/t$, les identités sont :

```math
\frac{L}{t+\Delta}-\frac Lt
=-\frac{L\Delta}{t(t+\Delta)},\qquad
\frac{L}{t+\Delta}-\frac Lt+\frac{L\Delta}{t^2}
=\frac{L\Delta^2}{t^2(t+\Delta)}.
```

Les identités imposent les dénominateurs non nuls. Sous $L\ge 0$, $t>0$, $\Delta \ge 0$,
Lean vérifie en outre la borne explicite :

```math
0\le \frac{L}{t+\Delta}-\frac Lt+\frac{L\Delta}{t^2}
\le\frac{L\Delta^2}{t^3}.
```

On peut substituer $L=\log_2 n$ lorsque les hypothèses correspondantes sont
satisfaites. Le score n'est pas interprété comme un quotient de temps pour
$t=0$. Pour un score de paire défini par un minimum, les corrections sont
encadrées par le minimum et le maximum des deux corrections individuelles.

Source : [BoundChange](../lean/CollatzMontmory/BoundChange.lean).

## Rebonds et familles de descente

Pour des entiers naturels satisfaisant $n+1=2^\ell u$, la formule suivante est
vérifiée pour chaque $0\le j\le \ell$ :

```math
T^j(n)+1=3^j2^{\ell-j}u.
```

Les étapes précédant $\ell$ sont impaires. Si $u$ est impair, l'état à l'étape $\ell$
est pair. Si $3^\ell u=2^d m+1$, la composition avec les divisions par deux donne :

```math
T^{\ell+d}(n)=m,\qquad
2^{\ell+d}m+2^\ell=3^\ell(n+1).
```

Pour décrire une montée puis une descente **maximales**, on choisit $\ell ,d\ge 1$
et $u,m$ impairs. L'identité formelle de blocs reste valable sous les seules
égalités indiquées dans son type, même sans exiger la maximalité.

Le critère exact de descente est :

```math
m<n\quad\Longleftrightarrow\quad
3^\ell(n+1)<2^{\ell+d}n+2^\ell.
```

Deux familles universelles sont également vérifiées :

```math
n>1,\ n\equiv1\pmod4\Rightarrow T^2(n)<n,\qquad
n\equiv3\pmod{16}\Rightarrow T^4(n)<n.
```

Ces classes ne couvrent pas tous les impairs. Elles ne sont pas un test de
primalité ou de nombres premiers jumeaux.

Source : [Rebounds](../lean/CollatzMontmory/Rebounds.lean).

## Mémoire affine et bornes sur un échec de descente

Le nombre $s_{k}$ de branches impaires et la mémoire entière $Q_{k}$ sont calculés le
long de la **trajectoire effective**, avec $\varepsilon_k=T^k(n)\bmod2$ :

```math
s_0=Q_0=0,\qquad s_{k+1}=s_k+\varepsilon_k,\qquad
Q_{k+1}=3^{\varepsilon_k}Q_k+\varepsilon_k2^k.
```

Lean prouve par récurrence :

```math
2^kT^k(n)=3^{s_k}n+Q_k.
```

Cela fournit la congruence modulo $2^k$, la condition nécessaire
$T^k(n)<n\Longrightarrow3^{s_k}<2^k$, et le majorant exact suivant :

```math
3^{s_k}<2^k,\quad T^k(n)\ge n
\quad\Longrightarrow\quad
n\le\left\lfloor\frac{Q_k}{2^k-3^{s_k}}\right\rfloor.
```

Cette borne dépend de la mémoire de la trajectoire considérée. Elle ne démontre
pas que tous les candidats ainsi bornés sont impossibles, ni qu'un passage du
coefficient sous 1 doit toujours se produire.

Source : [ArithmeticMemory](../lean/CollatzMontmory/ArithmeticMemory.lean).

## Ce qui est vérifié pour la normalisation de C_Montmory

Pour une population finie, le nombre de jumeaux filtrés est compris entre zéro
et le nombre total de jumeaux. Pour des suites réelles $N,P,A$, Lean démontre :

```math
\frac{N(x)}{P(x)}\longrightarrow\rho,\quad
\frac{P(x)}{A(x)}\longrightarrow H,\quad P(x)\ne0\text{ à partir d'un rang}
\quad\Longrightarrow\quad
\frac{N(x)}{A(x)}\longrightarrow\rho H.
```

La lecture $H=2C_2$, $A(x)=x/(\log x)^2$ reste conditionnelle aux deux limites.
Le théorème ne fournit pas ces limites. Si $0\le N\le P$ et $P>0$ à partir d'un rang,
la limite relative vérifiée satisfait $0\le \rho \le 1$. L'identité algébrique du facteur
local de Hardy–Littlewood et la réduction d'un produit fini de biais uniformes
sont aussi formalisées.

**Le coefficient filtré $C_{\mathrm{Montmory}}$ est distinct de la série $M$ sur les
premiers jumeaux, étudiée dans le dossier Montmory/Riemann.** Aucune égalité entre
ces objets n'est introduite.

Source : [FilteredNormalization](../lean/CollatzMontmory/FilteredNormalization.lean).

## Limites de publication

| Affirmation des travaux antérieurs | Statut dans cette archive |
| --- | --- |
| Valeur numérique proposée de $C_{\mathrm{Montmory}}$, existence de sa limite | Non démontrée ; aucune preuve de cette valeur n'est publiée. |
| 89 serait une borne fondamentale unique, ou un centre de résonance des jumeaux | Non démontré. Le certificat fini ne justifie pas cette interprétation. |
| Lois limites des points d'entrée et des scores, décorrélation avec la primalité | Non formalisées ; elles ne sont pas déduites des identités finies. |
| Convergence de Collatz pour tous les départs | Non démontrée. |
| Transfert d'une grande borne de temps à partir d'un résultat externe et d'encadrements logarithmiques | Seul le noyau entier de Farey était déjà publié en Lean. Les nouveaux modules ne certifient pas le transfert complet ni les calculs externes. |
| Tous les développements géométriques, modulaires ou asymptotiques des notes privées | Aucune validation globale revendiquée ; seuls les énoncés du catalogue sont couverts. |

Voir les [cinq énoncés Farey déjà publiés](montmory-riemann.md#collatzfarey) et
les [transferts sur les jumeaux filtrés](filtered-twin-primes.md). Les mots
« vérifié » dans les anciennes notes pouvaient désigner une preuve écrite ou
un calcul fini ; ils ne sont pas assimilés automatiquement à une preuve Lean.

## Sources classiques et reproduction

Les transformations et les identités de parité appartiennent à l'arithmétique
classique de Collatz. Voir Bernstein et Lagarias,
[*The 3x+1 Conjugacy Map*](https://websites.umich.edu/lagarias/doc/bernstein.pdf),
notamment la convention de $T$ et le codage des parités. Le contexte des
coefficients et temps d'arrêt est également étudié par Rozier et Terracol,
[*Paradoxical behavior in Collatz sequences*, version 5](https://arxiv.org/abs/2502.00948v5).
Ces publications ne sont pas importées comme axiomes des nouvelles preuves.
Aucune priorité mathématique ni approbation par les auteurs cités n'est revendiquée.

Les preuves se reproduisent avec `python3 scripts/verify.py`, après installation
des dépendances épinglées. Le [reçu](../verification/latest.json) identifie les
sources et les axiomes contrôlés. Les anciennes pièces Securaw/OTS/Bitcoin ne
couvrent pas ces nouveaux modules.
