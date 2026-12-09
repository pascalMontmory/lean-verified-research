# Collatz–Montmory — catalogue Lean

[Accueil](../../README.fr.md) · [Portée détaillée](../../docs/collatz-montmory-scope.md) · [English](../../docs/collatz-montmory-scope.en.md) · [Vérification](../../verification/latest.json)

57 théorèmes et lemmes. Les domaines et hypothèses exacts sont ceux des types Lean. Aucune convergence globale de Collatz ni valeur numérique de C_Montmory n’est affirmée.

## Dynamique impaire, mémoire et bornes

La convention d'itération utilisée pour les temps est :

$$
T(n)=\begin{cases}n/2,&n\text{ pair},\\(3n+1)/2,&n\text{ impair}.
\end{cases}
$$

### Accélération jusqu'au prochain impair

Pour $n$ impair, le module définit $U(n)$ en retirant tous les facteurs $2$
de $3n+1$ et démontre :

$$
3n+1=2^aU(n),\qquad a\ge1,\qquad U(n)>0,\qquad U(n)\text{ impair}.
$$

La correspondance avec le premier impair suivant de l'orbite de $T$ est
également établie. [Lean : oddStep_power_factor](OddDynamics.md) ·
[Lean : oddStep_pos_odd](OddDynamics.md) ·
[Lean : oddStep_is_first_odd](Rebounds.md).

### Mémoire affine d'une trajectoire

Avec $\varepsilon_k=T^k(n)\bmod2$, $s_0=Q_0=0$,
$s_{k+1}=s_k+\varepsilon_k$ et
$Q_{k+1}=3^{\varepsilon_k}Q_k+\varepsilon_k2^k$ :

$$
2^kT^k(n)=3^{s_k}n+Q_k.
$$

Si $3^{s_k}<2^k$ et $T^k(n)\ge n$, alors :

$$
n\le\left\lfloor\frac{Q_k}{2^k-3^{s_k}}\right\rfloor.
$$

Le franchissement $3^{s_k}<2^k$ et les valeurs de $Q_k$ dépendent de la
trajectoire ; leur comportement universel n'est pas déduit de cette identité.
[Lean : trajectory_affine](ArithmeticMemory.md) ·
[Lean : non_descent_start_bound](ArithmeticMemory.md).

### Rebonds et classes de descente

Si $n+1=2^\ell u$ et $0\le j\le\ell$ :

$$
T^j(n)+1=3^j2^{\ell-j}u.
$$

Deux classes possèdent une descente vérifiée :

$$
n>1,\ n\equiv1\pmod4\Longrightarrow T^2(n)<n,
\qquad n\equiv3\pmod{16}\Longrightarrow T^4(n)<n.
$$

[Lean : rising_block](Rebounds.md) ·
[Lean : descent_mod_four](Rebounds.md) ·
[Lean : descent_mod_sixteen](Rebounds.md).

### Certificat fini jusqu'à 89

$$
1\le n\le89\quad\Longrightarrow\quad
\exists k\le73,\ T^k(n)=1.
$$

La borne est atteinte par $n=73$. Elle compte des itérations de $T$,
et non des sauts impairs $U$. L'entrée de toute orbite dans cet ensemble
reste non démontrée. [Lean : below89_firstHit](BoundCertificates.md) ·
[Lean : bound89_sharp](BoundCertificates.md).

Voir aussi [les équations détaillées et leur portée](../../docs/collatz-montmory-scope.md).

## Lecture complète sans ouvrir les fichiers Lean

**57 déclarations dans 6 modules.** Chaque lien Markdown contient les énoncés et les preuves intégrales, avec la même empreinte que la source contrôlée.

| Module | Déclarations | Lecture Markdown | Source compilée |
| --- | ---: | --- | --- |
| OddDynamics | 12 | [OddDynamics.md](OddDynamics.md) | [OddDynamics.lean](OddDynamics.lean) |
| BoundChange | 15 | [BoundChange.md](BoundChange.md) | [BoundChange.lean](BoundChange.lean) |
| Rebounds | 12 | [Rebounds.md](Rebounds.md) | [Rebounds.lean](Rebounds.lean) |
| BoundCertificates | 5 | [BoundCertificates.md](BoundCertificates.md) | [BoundCertificates.lean](BoundCertificates.lean) |
| ArithmeticMemory | 8 | [ArithmeticMemory.md](ArithmeticMemory.md) | [ArithmeticMemory.lean](ArithmeticMemory.lean) |
| FilteredNormalization | 5 | [FilteredNormalization.md](FilteredNormalization.md) | [FilteredNormalization.lean](FilteredNormalization.lean) |
