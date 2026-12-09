# Schwarzschild–Hilbert

[Accueil](../../README.fr.md) · [English overview](../../README.md) · [Vérification](../../verification/latest.json)

77 théorèmes. Les formules, domaines et hypothèses exacts figurent dans les déclarations Lean liées ci-dessous.

Les descriptions de portée sont des aides de lecture. Le contrôle Lean porte sur le type exact de chaque théorème. Les numéros d’équations renvoient à leur contexte scientifique, sans certifier intégralement les publications sources.

## Équations vérifiées et domaines

### Prolongement d'un coefficient radial

Pour $\rho\ne0$, le quotient
$q(\rho)=\tanh^2\rho/\log(\cosh\rho)$ possède un prolongement
$C^\infty$ avec $q(0)=2$. Le coefficient radial prolongé vérifie :

$$
A_R(\rho)=R^2\frac{1+\log(\cosh\rho)}{\log(\cosh\rho)}\tanh^2\rho
\quad(\rho\ne0),\qquad A_R(0)=2R^2.
$$

[Lean : radialQuotientExtension_zero](RadialRegularity.md) ·
[Lean : contDiff_radialQuotientExtension](RadialRegularity.md) ·
[Lean : radialCoefficientExtension_eq](RadialRegularity.md) ·
[Lean : radialCoefficientExtension_zero](RadialRegularity.md).

La régularité des coefficients ne suffit pas à rendre une métrique non
dégénérée. Pour le prolongement de la matrice de l'équation (16) étudiée :

$$
\det g_{\mathrm{ext}}(0,\theta)=0.
$$

[Lean : eq16_det_zero](TimePreserved.md).

### Changement de rayon extérieur

Pour $R>0$, le changement

$$
r(\rho)=R\bigl(1+\log(\cosh\rho)\bigr)
$$

vérifie $r(\rho)>R$ lorsque $\rho\ne0$ et :

$$
\frac{dr}{d\rho}=R\tanh\rho.
$$

Les deux branches $\rho>0$ et $\rho<0$ ont des inverses étudiés séparément.
Le point $\rho=0$ ne peut pas être traité comme une carte inversible par
simple continuité de la formule.
[Lean : exteriorRadius_hasDerivAt](ExteriorPullback.md) ·
[Lean : exteriorRadius_domain](ExteriorPullback.md).

### Facteur de Kruskal : distinguer intérieur et extérieur

Posons, pour $m>0$, $r>0$ et $r\ne2m$ :

$$
\xi=r+2m\log\left|\frac r{2m}-1\right|,\qquad
k_-=\frac{32m^3}{r}e^{-r/(2m)},\qquad
F_-=\frac{1-2m/r}{k_-}.
$$

Lean vérifie les deux branches :

$$
F_-=\begin{cases}
\displaystyle\frac{e^{\xi/(2m)}}{16m^2},&r>2m,\\[6pt]
\displaystyle-\frac{e^{\xi/(2m)}}{16m^2},&0<r<2m.
\end{cases}
$$

En particulier :

$$
F_-(m)=-\frac{e^{1/2}}{32m^2}<0.
$$

Ce résultat réfute l'emploi du signe positif sur la branche intérieure
considérée. Il ne valide ni ne réfute à lui seul l'ensemble de l'argument
historique ou physique du document.
[Lean : kruskalFMinus_exterior](KruskalBranches.md) ·
[Lean : kruskalFMinus_interior](KruskalBranches.md) ·
[Lean : kruskalFMinus_at_mass](KruskalBranches.md).

## Lecture complète sans ouvrir les fichiers Lean

**77 déclarations dans 8 modules.** Chaque lien Markdown contient les énoncés et les preuves intégrales, avec la même empreinte que la source contrôlée.

| Module | Déclarations | Lecture Markdown | Source compilée |
| --- | ---: | --- | --- |
| RadialRegularity | 8 | [RadialRegularity.md](RadialRegularity.md) | [RadialRegularity.lean](RadialRegularity.lean) |
| FirstIntegralNonconstant | 3 | [FirstIntegralNonconstant.md](FirstIntegralNonconstant.md) | [FirstIntegralNonconstant.lean](FirstIntegralNonconstant.lean) |
| DrosteRadialAcceleration | 6 | [DrosteRadialAcceleration.md](DrosteRadialAcceleration.md) | [DrosteRadialAcceleration.lean](DrosteRadialAcceleration.lean) |
| TimePreserved | 14 | [TimePreserved.md](TimePreserved.md) | [TimePreserved.lean](TimePreserved.lean) |
| ExteriorPullback | 16 | [ExteriorPullback.md](ExteriorPullback.md) | [ExteriorPullback.lean](ExteriorPullback.lean) |
| ExteriorInverseRegularity | 10 | [ExteriorInverseRegularity.md](ExteriorInverseRegularity.md) | [ExteriorInverseRegularity.lean](ExteriorInverseRegularity.lean) |
| ExteriorInverseDifferential | 5 | [ExteriorInverseDifferential.md](ExteriorInverseDifferential.md) | [ExteriorInverseDifferential.lean](ExteriorInverseDifferential.lean) |
| KruskalBranches | 15 | [KruskalBranches.md](KruskalBranches.md) | [KruskalBranches.lean](KruskalBranches.lean) |
