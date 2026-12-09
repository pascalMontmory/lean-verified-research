# Réduire l'erreur Monte Carlo en conservant le flux PRNG

[English](monte-carlo-controls.en.md) · [Catalogue Lean](prng-tacm.md) · [Reçu](../verification/latest.json)

Ces quatre modules ajoutent **33 théorèmes et lemmes**. Ils construisent un
candidat d'optimisation de l'estimateur : la loi des données brutes reste la même.
Les coefficients, moments et noyaux conditionnels utilisés par chaque preuve
sont explicitement décrits dans son type Lean.

L'objectif pratique est de calculer une espérance avec moins d'erreur à budget
donné. Une estimation de perte moyenne est un exemple de cible. Corriger cette
moyenne ne permet pas de remplacer les pertes brutes par des pertes corrigées
dans un calcul de quantile : ce serait une autre quantité.

```mermaid
flowchart LR
  A[PRNG existant] --> B[Trajectoire brute]
  B --> C[Valeurs du modèle]
  C --> D[Quantiles sur les valeurs brutes]
  C --> E[Estimateur de moyenne]
  B --> F[Contrôle centré]
  F --> G[Correction de la moyenne]
  E --> G
```

## Certificat de gain

Soit une loi finie explicite, un estimateur $F$, une cible $a$ et un contrôle
$Z$. On considère $F_b=F-bZ$, avec un coefficient réel fixé. Lean vérifie :

```math
\mathbb E[F_b]=\mathbb E[F]-b\mathbb E[Z],\qquad
\operatorname{MSE}(F_b,a)=\operatorname{MSE}(F,a)-2bC+b^2V,
```

où $C=\mathbb E[(F-a)Z]$ et $V=\mathbb E[Z^2]$. Si $\mathbb E[Z]=0$, l'espérance est préservée et
$C=\mathbb E[FZ]$ ne dépend pas de la cible inconnue. Cela préserve l'absence de biais
si l'estimateur initial est lui-même sans biais ; cela ne corrige pas un biais
initial du modèle ou du générateur.

Avec des **bornes valides** $0\le \ell \le C$, $V\le u$ et $u>0$, le choix conservateur est :

```math
b=\frac{\ell}{u},\qquad
\operatorname{MSE}(F_b,a)\le\operatorname{MSE}(F,a)-\frac{\ell^2}{u}.
```

Si le contrôle est centré, le même gain est vérifié pour la variance. Ce choix
minimise la majoration quadratique `-2bℓ+b²u`. Il n'est pas affirmé optimal pour
les moments exacts inconnus. La fonction `safeWeight` choisit zéro lorsque la
borne inférieure ou la borne supérieure n'est pas strictement positive ; sous
les bornes de moments requises, elle n'augmente pas la MSE.

Les bornes ne sont pas obtenues gratuitement à partir d'une covariance observée.
Leur construction, leur couverture statistique éventuelle et leur validité pour
la tâche de production restent des obligations séparées.

## Tolérance sur le coefficient et coût du calcul

Si le coefficient effectivement utilisé est un réel fixe $b\ge 0$ satisfaisant
`|b-ℓ/u|≤ε`, Lean prouve :

```math
\operatorname{MSE}(F_b,a)\le\operatorname{MSE}(F,a)-\frac{\ell^2}{u}+u\varepsilon^2.
```

Cela quantifie l'effet d'une erreur de coefficient. Cela ne vérifie pas
l'arithmétique flottante entière d'une implémentation Python.

Une réduction de variance doit aussi compenser le coût de la correction. Pour
un coût initial $c>0$, un surcoût $h\ge 0$, une variance initiale $A$, une variance
nouvelle `B≤A-G`, le certificat suivant est vérifié :

```math
Ah<G(c+h)\quad\Longrightarrow\quad B(c+h)<Ac.
```

Ce résultat compare les produits variance × coût. Il ne mesure aucun temps
d'exécution et n'établit pas à lui seul une loi de variance en $1/N$.

Source : [CertifiedControl](../lean/PRNG/CertifiedControl.lean).

## Coefficients déterminés avant les valeurs corrigées

Pour un noyau conditionnel exact $K(x,\cdot)$, on définit l'innovation :

```math
Z(x,y)=g(x,y)-\mathbb E_{Y\sim K(x,\cdot)}[g(x,Y)].
```

Sa moyenne conditionnelle est nulle. Un coefficient $b(x)$ peut donc dépendre
de l'état de conditionnement, qui peut contenir tout le passé. Lean vérifie
la préservation de l'espérance, sans hypothèse de stationnarité. Il vérifie
également le cas d'un coefficient obtenu à partir d'un échantillon pilote sous
une **loi produit explicitement indépendante**. Deux graines différentes ne
sont pas assimilées automatiquement à une preuve d'indépendance.

Pour une trajectoire finie dont les lois de transitions correspondent aux
noyaux fournis, la somme de ces corrections a moyenne nulle. La baisse de MSE
conditionnelle d'une transition est aussi formalisée. Une baisse de variance
pour chaque transition ne démontre pas une baisse pour la somme complète :
il faut appliquer le certificat de moments à la correction agrégée, en tenant
compte des covariances entre instants.

Le lemme `raw_trace_law_preserved` vérifie que l'interface qui conserve une
trajectoire brute et lui adjoint une estimation restitue exactement la même
loi de trajectoires. Il porte sur cette interface formelle, pas sur l'ensemble
d'une API externe. Aucun moteur PRNG de production n'est modifié ici.

Source : [PredictableControl](../lean/PRNG/PredictableControl.lean).

## Un noyau approché peut introduire du biais

Si la transition suit $K$ mais que le centrage utilise $L$, Lean vérifie :

```math
\mathbb E[F_{\mathrm{corr}}]-\mathbb E[F]
=\mathbb E_X\!\left[b(X)\bigl(\mathbb E_L g(X,Y)-\mathbb E_K g(X,Y)\bigr)\right].
```

Pour $l(x)\le g(x,y)\le r(x)$, le biais satisfait :

```math
\left|\mathbb E[F_{\mathrm{corr}}]-\mathbb E[F]\right|
\le\mathbb E_X\!\left[|b(X)|(r(X)-l(X))\operatorname{TV}(L(X),K(X))\right].
```

Une matrice Markov ajustée empiriquement n'est donc pas traitée comme un noyau
exact. La borne de variation totale doit elle aussi être justifiée.

Source : [KernelControlBias](../lean/PRNG/KernelControlBias.lean).

## Témoins exacts et contre-exemple

Sur les quatre graines équiprobables définissant deux signes indépendants
$U,V\in\{-1,1\}$, Lean vérifie les cas suivants :

| Cas | Résultat exact |
| --- | --- |
| Estimateur initial $F=3U+V$ | Espérance 0, variance 10. |
| Contrôle $Z=U$, coefficient fixe 3 | `F-3U=V`, espérance 0, variance 1. |
| Bornes conservatrices $\ell =2,u=2$, coefficient 1 | Variance au plus 8. |
| Estimateur initial $U$, coefficient dépendant de la valeur $b=U+1$ | `U-(U+1)U=-1` : variance nulle, mais espérance -1 au lieu de 0. |

Ces témoins ne sont pas des gains mesurés sur un générateur réel. Le dernier
montre pourquoi conserver les tirages ne suffit pas à garantir l'absence de
biais d'un estimateur adaptatif.

Source : [ControlExamples](../lean/PRNG/ControlExamples.lean).

## Portée et antériorité

Les variables de contrôle et les contrôles par martingales sont des méthodes
classiques : voir [l'analyse des variables de contrôle de PyApprox](https://sandialabs.github.io/pyapprox/control_variate_analysis.html)
et Henderson–Glynn, [*Approximating Martingales for Variance Reduction in Markov Process Simulation*](https://web.stanford.edu/~glynn/papers/2002/HendersonG02.html),
Mathematics of Operations Research 27(2), 253–271 (2002).

L'apport à ce projet est un ensemble de certificats formels, avec les conditions
de centrage, les bornes conservatrices, l'erreur de coefficient, le coût et
l'erreur de noyau. Aucune priorité mondiale, accélération universelle, sûreté
cryptographique ou validation de l'API entière n'est revendiquée.

Les quatre modules sont inclus dans la recompilation et l'audit d'axiomes du
dépôt. Les anciennes pièces Securaw/OTS/Bitcoin ne couvrent pas ces nouveaux
fichiers. Les expériences d'implémentation restent distinctes des preuves Lean.
