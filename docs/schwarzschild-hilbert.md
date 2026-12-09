# Schwarzschild–Hilbert

[Accueil](../README.fr.md) · [English overview](../README.md) · [Vérification](../verification/latest.json)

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

[Lean : radialQuotientExtension_zero](../lean/SchwarzschildHilbert/RadialRegularity.lean#L57) ·
[Lean : contDiff_radialQuotientExtension](../lean/SchwarzschildHilbert/RadialRegularity.lean#L60) ·
[Lean : radialCoefficientExtension_eq](../lean/SchwarzschildHilbert/RadialRegularity.lean#L86) ·
[Lean : radialCoefficientExtension_zero](../lean/SchwarzschildHilbert/RadialRegularity.lean#L82).

La régularité des coefficients ne suffit pas à rendre une métrique non
dégénérée. Pour le prolongement de la matrice de l'équation (16) étudiée :

$$
\det g_{\mathrm{ext}}(0,\theta)=0.
$$

[Lean : eq16_det_zero](../lean/SchwarzschildHilbert/TimePreserved.lean#L51).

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
[Lean : exteriorRadius_hasDerivAt](../lean/SchwarzschildHilbert/ExteriorPullback.lean#L24) ·
[Lean : exteriorRadius_domain](../lean/SchwarzschildHilbert/ExteriorPullback.lean#L31).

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
[Lean : kruskalFMinus_exterior](../lean/SchwarzschildHilbert/KruskalBranches.lean#L73) ·
[Lean : kruskalFMinus_interior](../lean/SchwarzschildHilbert/KruskalBranches.lean#L87) ·
[Lean : kruskalFMinus_at_mass](../lean/SchwarzschildHilbert/KruskalBranches.lean#L114).

## Catalogue exhaustif des preuves

Les formules ci-dessus donnent une lecture mathématique des résultats principaux. Le catalogue conserve les **77 déclarations**, leurs hypothèses exactes, leurs références et leurs limites. Il comprend aussi les lemmes intermédiaires et les contre-exemples. La notation de cette page ne remplace pas le type Lean.

<details>
<summary>Ouvrir les 77 déclarations et leurs sources Lean</summary>

## Couverture du document de Petit sur Hilbert

Le PDF de 71 pages [*Quand le mathématicien David Hilbert tente en 1916 de construire la première Théorie du Tout*](https://www.jp-petit.org/papers/cosmo/2021-Hilbert-fr.pdf)
est identifié par l’empreinte SHA-256
`eef42fe9adf89308209a94dfacf953ece8085fd12a1767ebf37c0f3749c1b151`.
Le nom du fichier contient « 2021 » ; il ne suffit pas à établir sa date de publication.
**L’extraction de toutes ses formules, notamment celles en images, et sa vérification intégrale restent incomplètes.**

Les 15 théorèmes de [KruskalBranches](../lean/SchwarzschildHilbert/KruskalBranches.lean)
traitent certains calculs du bloc (82)–(96), pages 53–56, après transcription
visuelle des pages. Ils ne constituent pas une validation des 15 équations
imprimées : plusieurs sont des définitions, d’autres demandent des hypothèses
de domaine, et une application intérieure est réfutée.

En particulier, `kruskalFMinus_exterior` établit la relation positive de (92)
sur r > 2m avec le facteur de Kruskal à exposant négatif.
`kruskalFMinus_interior` donne son opposé sur 0 < r < 2m, et
`petit92_interior_counterexample` démontre que la relation positive échoue
au point r = m. Cela invalide cette utilisation intérieure de (92) dans
l’argument examiné ; aucune erreur générale de Schwarzschild ou de Hilbert
n’en est déduite. Le logarithme complexe, la géométrie globale et les autres
objections du document ne sont pas certifiés par ce module.

Le total de 77 théorèmes ci-dessous couvre plusieurs textes et problèmes,
dont l’article Petit–D’Agostini de 2015. Il ne mesure pas la couverture de ce
seul PDF.

## RadialRegularity

[Source intégrale](../lean/SchwarzschildHilbert/RadialRegularity.lean)

- [`SchwarzschildHilbert.contDiff_exp_dslope_zero`](../lean/SchwarzschildHilbert/RadialRegularity.lean#L41)

Generic real smoothness of dslope exp 0, proved using its analytic power series at zero and the difference quotient elsewhere; no source formula assumed. No determinant, 4D nondegeneracy, curvature, causal or empirical validation.

- [`SchwarzschildHilbert.contDiff_radialCoefficientExtension`](../lean/SchwarzschildHilbert/RadialRegularity.lean#L93)

For each real constant R, Aext is C-infinity on the real line, hence locally at zero. Pure scalar result, with no metric or field equation hypotheses. No determinant, 4D nondegeneracy, curvature, causal or empirical validation.

- [`SchwarzschildHilbert.contDiff_radialQuotientExtension`](../lean/SchwarzschildHilbert/RadialRegularity.lean#L60)

C-infinity regularity on all real rho of Qext=2*dslope exp 0 (-2*log(cosh rho)); cosh positivity derived from Mathlib, no regularity hypothesis. No determinant, 4D nondegeneracy, curvature, causal or empirical validation.

- [`SchwarzschildHilbert.radialCoefficientExtension_eq`](../lean/SchwarzschildHilbert/RadialRegularity.lean#L86)

For every real constant R and rho!=0, Aext(R,rho) equals exactly R^2*((1+log(cosh rho))/log(cosh rho))*tanh(rho)^2 from (11). No derivation of the pullback from (9)-(10). No determinant, 4D nondegeneracy, curvature, causal or empirical validation.

- [`SchwarzschildHilbert.radialCoefficientExtension_eventually_pos`](../lean/SchwarzschildHilbert/RadialRegularity.lean#L100)

For real constant R>0, Aext is strictly positive on some neighbourhood of rho=0, by its proved smoothness and value 2*R^2. No explicit radius or global signature conclusion. No determinant, 4D nondegeneracy, curvature, causal or empirical validation.

- [`SchwarzschildHilbert.radialCoefficientExtension_zero`](../lean/SchwarzschildHilbert/RadialRegularity.lean#L82)

For every real constant R, the explicitly extended coefficient Aext(R,0)=2*R^2; the physical scope subsequently restricts R>0. No determinant, 4D nondegeneracy, curvature, causal or empirical validation.

- [`SchwarzschildHilbert.radialQuotientExtension_eq`](../lean/SchwarzschildHilbert/RadialRegularity.lean#L66)

For real rho!=0, Qext equals tanh(rho)^2/log(cosh rho). The logarithm is proved positive; no equality with Lean division-by-zero value asserted at zero. No determinant, 4D nondegeneracy, curvature, causal or empirical validation.

- [`SchwarzschildHilbert.radialQuotientExtension_zero`](../lean/SchwarzschildHilbert/RadialRegularity.lean#L57)

Value 2 at rho=0 of the explicitly defined regular expression Qext=2*dslope exp 0 (-2*log(cosh rho)); not the value of the printed undefined quotient. No determinant, 4D nondegeneracy, curvature, causal or empirical validation.

## FirstIntegralNonconstant

[Source intégrale](../lean/SchwarzschildHilbert/FirstIntegralNonconstant.lean)

- [`SchwarzschildHilbert.zero_of_continuousOn_locally_constant_ne_zero`](../lean/SchwarzschildHilbert/FirstIntegralNonconstant.lean#L39)

Internal topological helper on a preconnected real set I: continuous E with a zero witness and ambient local constancy near every nonzero point vanishes on I. The zero witness and local constancy are proved inside T2, not assumed in its contract.

- [`SchwarzschildHilbert.eqOn_of_deriv_eq_zero_on_convex`](../lean/SchwarzschildHilbert/FirstIntegralNonconstant.lean#L74)

Internal mean-value helper: on a convex real set S, pointwise differentiability and zero derivative imply equal function values for any two points of S. No global differentiability premise.

- [`SchwarzschildHilbert.second_order_of_first_integral_nonconstant`](../lean/SchwarzschildHilbert/FirstIntegralNonconstant.lean#L85)

Internal scalar T2, NOTE v2 section 3: I open connected, D open order-connected, F C1 on D, u C2 on I, u(I) subset D, two distinct values on I, and (u prime)^2=F(u) on I imply u second=F prime(u)/2 throughout I. Stationary interiors included; no density, global regularity, local residual constancy, zero witness, or second-order equation added as a premise. Excludes T3, geodesic equivalence, horizon, global geometry and empirical claims.

## DrosteRadialAcceleration

[Source intégrale](../lean/SchwarzschildHilbert/DrosteRadialAcceleration.lean)

- [`SchwarzschildHilbert.drosteF_pos`](../lean/SchwarzschildHilbert/DrosteRadialAcceleration.lean#L28)

For real alpha>0 and x>alpha, f(x)=1-alpha/x is strictly positive; no trajectory hypothesis.

- [`SchwarzschildHilbert.droste_energy_of_integrals`](../lean/SchwarzschildHilbert/DrosteRadialAcceleration.lean#L34)

Pointwise T1b: alpha>0, x>alpha and exactly (13)-(14) for real A,B,v,w imply v^2=F(x). No division by v or B; no differential or dynamical conclusion.

- [`SchwarzschildHilbert.drosteRadialEnergy_contDiffOn`](../lean/SchwarzschildHilbert/DrosteRadialAcceleration.lean#L53)

For fixed real alpha,A,B and alpha>0, F(x)=f(x)^2*(1-f(x)*(A+B^2/x^2)) is C1 on (alpha,infinity). No assumed derivative formula.

- [`SchwarzschildHilbert.drosteRadialEnergy_hasDerivAt`](../lean/SchwarzschildHilbert/DrosteRadialAcceleration.lean#L64)

For real alpha,A,B and x!=0, explicit ordinary derivative of F obtained by product and quotient rules. This auxiliary rational identity has a larger algebraic domain than the final physical-sector contract.

- [`SchwarzschildHilbert.drosteRadialEnergy_deriv_half`](../lean/SchwarzschildHilbert/DrosteRadialAcceleration.lean#L86)

T3c on alpha>0,x>alpha: F prime(x)/2=3*alpha*F(x)/(2*x^2*f(x))-alpha*f(x)/(2*x^2)+B^2*f(x)^3/x^3. Derived derivative identity, without assuming acceleration.

- [`SchwarzschildHilbert.droste_radial_acceleration_of_integrals`](../lean/SchwarzschildHilbert/DrosteRadialAcceleration.lean#L101)

Main radial implication only: alpha>0,A>0,B fixed reals; I open connected, r C2 on I with two distinct values, phi C1 on I, r>alpha, (13)-(14) everywhere on I imply (16) everywhere on I, including stationary points. Equatorial theta=pi/2 already reduced; derivatives are coordinate time. Reuses integrated scalar T2 with u=r,D=(alpha,infinity), proving F C1 and energy relation. No density or target acceleration premise; no division by radial velocity or B. A>0 and phi C1 retained explicitly although the radial algebra uses weaker assumptions. Excludes angular equation (15), full (11), T4, affine dynamics, constant radius, horizon, stability and empirical validity.

## TimePreserved

[Source intégrale](../lean/SchwarzschildHilbert/TimePreserved.lean)

- [`SchwarzschildHilbert.eq16_punctured_match`](../lean/SchwarzschildHilbert/TimePreserved.lean#L35)

R,c,rho,theta real; rho nonzero. Defined extended matrix equals the four printed coefficients of (16). No pullback from (1)/(10). No curvature, global extension, causal or empirical validation.

- [`SchwarzschildHilbert.eq16_zero`](../lean/SchwarzschildHilbert/TimePreserved.lean#L39)

R,c,theta real. At rho=0 the defined extension equals diag(0,-2R^2,-R^2,-R^2*sin(theta)^2); no evaluation of an ordinary quotient at zero. No curvature, global extension, causal or empirical validation.

- [`SchwarzschildHilbert.eq16_det_product`](../lean/SchwarzschildHilbert/TimePreserved.lean#L44)

All four parameters real. Determinant equals the exact product of the defined diagonal coefficients. No curvature, global extension, causal or empirical validation.

- [`SchwarzschildHilbert.eq16_det_zero`](../lean/SchwarzschildHilbert/TimePreserved.lean#L51)

R,c,theta real. Determinant of the defined extension at rho=0 is zero. No curvature, global extension, causal or empirical validation.

- [`SchwarzschildHilbert.eq16_det_punctured`](../lean/SchwarzschildHilbert/TimePreserved.lean#L55)

R,c,rho,theta real, rho nonzero. det = -c^2*R^6*(1+log(cosh rho))^4*tanh(rho)^2*sin(theta)^2. No curvature, global extension, causal or empirical validation.

- [`SchwarzschildHilbert.eq16_time_smooth`](../lean/SchwarzschildHilbert/TimePreserved.lean#L67)

For each constant real c, the temporal coefficient is C-infinity on the real line; positivity of its denominator is derived. No curvature, global extension, causal or empirical validation.

- [`SchwarzschildHilbert.eq16_angular_smooth`](../lean/SchwarzschildHilbert/TimePreserved.lean#L76)

For each constant real R, the angular coefficient is C-infinity on the real line. No curvature, global extension, causal or empirical validation.

- [`SchwarzschildHilbert.eq16_coefficients_smooth`](../lean/SchwarzschildHilbert/TimePreserved.lean#L81)

For real constants R,c and each pair of indices, the defined coefficients are jointly C-infinity in (rho,theta), including zero. No curvature, global extension, causal or empirical validation.

- [`SchwarzschildHilbert.eq16_kernel_zero`](../lean/SchwarzschildHilbert/TimePreserved.lean#L97)

R nonzero, sin(theta) nonzero, c real, v real four-vector. Kernel at rho=0 iff v1=v2=v3=0. Exact matrix action, not isotropic cone. No curvature, global extension, causal or empirical validation.

- [`SchwarzschildHilbert.eq16_symmetric`](../lean/SchwarzschildHilbert/TimePreserved.lean#L113)

All four parameters real. The defined matrix equals its transpose; no nondegeneracy assertion. No curvature, global extension, causal or empirical validation.

- [`SchwarzschildHilbert.eq16_det_all`](../lean/SchwarzschildHilbert/TimePreserved.lean#L118)

All four parameters real, including rho=0. det = -c^2*R^6*(1+log(cosh rho))^4*tanh(rho)^2*sin(theta)^2; zero treated separately. No curvature, global extension, causal or empirical validation.

- [`SchwarzschildHilbert.eq16_coefficients_smooth_four_coordinates`](../lean/SchwarzschildHilbert/TimePreserved.lean#L128)

Real constants R,c, each pair of indices; C-infinity coefficients in ((t,rho),(theta,phi)). No construction of a global manifold. No curvature, global extension, causal or empirical validation.

- [`SchwarzschildHilbert.eq16_kernel_zero_axis`](../lean/SchwarzschildHilbert/TimePreserved.lean#L146)

R>0, 0<theta<pi, c real. Kernel at rho=0 consists exactly of vectors (a,0,0,0). No Matrix.rank or finrank calculation. No curvature, global extension, causal or empirical validation.

- [`SchwarzschildHilbert.eq16_radial_probe`](../lean/SchwarzschildHilbert/TimePreserved.lean#L162)

Exact witness R=c=1,rho=0,theta=pi/2: extended matrix sends radial basis vector to -2 times itself; Lean totalized printed expression sends it to zero. The latter is not source-defined at zero. No curvature, global extension, causal or empirical validation.

## ExteriorPullback

[Source intégrale](../lean/SchwarzschildHilbert/ExteriorPullback.lean)

- [`SchwarzschildHilbert.exteriorRadius_hasDerivAt`](../lean/SchwarzschildHilbert/ExteriorPullback.lean#L24)

For all real R,rho, HasDerivAt F (R*tanh rho) rho. Archived radial argument integrated; no claim of novelty.

- [`SchwarzschildHilbert.exteriorRadius_domain`](../lean/SchwarzschildHilbert/ExteriorPullback.lean#L31)

R>0 and rho!=0 imply F(rho)>R and R*tanh rho!=0. Archived radial argument integrated.

- [`SchwarzschildHilbert.cosh_log_sqrt_inverse`](../lean/SchwarzschildHilbert/ExteriorPullback.lean#L42)

For q>1, a=log(q+sqrt(q^2-1))>0 and cosh(a)=q. Auxiliary real inverse identity, no physical content.

- [`SchwarzschildHilbert.exteriorInversePlus_domain_right`](../lean/SchwarzschildHilbert/ExteriorPullback.lean#L57)

R>0,r>R: explicit positive logarithmic inverse lies in (0,infinity), and F(inverse)=r.

- [`SchwarzschildHilbert.exteriorInversePlus_left`](../lean/SchwarzschildHilbert/ExteriorPullback.lean#L69)

R>0,rho>0: positive inverse composed with F equals rho.

- [`SchwarzschildHilbert.exteriorInverseMinus_domain_right`](../lean/SchwarzschildHilbert/ExteriorPullback.lean#L83)

R>0,r>R: negative logarithmic inverse lies in (-infinity,0), and F(inverse)=r.

- [`SchwarzschildHilbert.exteriorInverseMinus_left`](../lean/SchwarzschildHilbert/ExteriorPullback.lean#L90)

R>0,rho<0: negative inverse composed with F equals rho.

- [`SchwarzschildHilbert.exteriorPhi_hasFDerivAt`](../lean/SchwarzschildHilbert/ExteriorPullback.lean#L109)

Actual Frechet derivative of Phi on Fin 4 -> Real, ordered (t,rho,theta,phi), for all R and points. Continuous linear map defined by projections and radial factor R*tanh rho.

- [`SchwarzschildHilbert.exteriorPhiDerivative_matrix`](../lean/SchwarzschildHilbert/ExteriorPullback.lean#L119)

The proved Frechet derivative acts on every vector as J.mulVec with J=diag(1,R*tanh rho,1,1).

- [`SchwarzschildHilbert.exteriorChartDomain_isOpen`](../lean/SchwarzschildHilbert/ExteriorPullback.lean#L134)

Open time set T and radial set D give open coordinate domain T x D x (0,pi) x (phi0,phi0+2pi); nonemptiness is not assumed or asserted.

- [`SchwarzschildHilbert.exteriorPhi_maps_domain`](../lean/SchwarzschildHilbert/ExteriorPullback.lean#L141)

R>0; Phi maps the punctured radial chart with preserved time and angular cuts into the exterior chart r>R.

- [`SchwarzschildHilbert.exteriorPhi_right_inverse`](../lean/SchwarzschildHilbert/ExteriorPullback.lean#L154)

R>0,r>R; Phi(Psi(x))=x for either chosen sign of the radial inverse. Time and angles preserved.

- [`SchwarzschildHilbert.exteriorPhi_left_inverse`](../lean/SchwarzschildHilbert/ExteriorPullback.lean#L167)

R>0; Psi(Phi(x))=x on the strictly positive or strictly negative radial half-axis selected by a Boolean.

- [`SchwarzschildHilbert.exteriorPsi_maps_domain`](../lean/SchwarzschildHilbert/ExteriorPullback.lean#L178)

R>0; Psi maps the exterior chart r>R into the chosen positive/negative radial chart, preserving time and angular intervals.

- [`SchwarzschildHilbert.exterior_lapse`](../lean/SchwarzschildHilbert/ExteriorPullback.lean#L192)

For R>0, all real rho, 1-R/F(rho)=L/(1+L), L=log(cosh rho).

- [`SchwarzschildHilbert.exterior_pullback_eq16`](../lean/SchwarzschildHilbert/ExteriorPullback.lean#L202)

For R>0,rho!=0, all real c,theta, full matrix identity J^T G1(F(rho),theta) J=eq16Extended R c rho theta. Uses the proved derivative and the existing eq16_punctured_match; no equality premise. Physical chart further restricts c>0 and 0<theta<pi. No assertion at rho=0, curvature, vacuum equations, global extension or empirical validation.

## ExteriorInverseRegularity

[Source intégrale](../lean/SchwarzschildHilbert/ExteriorInverseRegularity.lean)

- [`SchwarzschildHilbert.exteriorInverse_domain_conditions`](../lean/SchwarzschildHilbert/ExteriorInverseRegularity.lean#L18)

R>0,r>R; for q=exp(r/R-1), s=sqrt(q^2-1), derive q>1, q^2-1>0, s>0 and q+s>0. Scalar exterior result only; no horizon, 4D inverse differential or physical validation.

- [`SchwarzschildHilbert.contDiffOn_exteriorInversePlus`](../lean/SchwarzschildHilbert/ExteriorInverseRegularity.lean#L31)

For fixed real R>0, ContDiffOn real infinity (exteriorInversePlus R) (Ioi R); no regularity premise. Scalar exterior result only; no horizon, 4D inverse differential or physical validation.

- [`SchwarzschildHilbert.contDiffOn_exteriorInverseMinus`](../lean/SchwarzschildHilbert/ExteriorInverseRegularity.lean#L40)

For fixed real R>0, ContDiffOn real infinity (exteriorInverseMinus R) (Ioi R); no regularity premise. Scalar exterior result only; no horizon, 4D inverse differential or physical validation.

- [`SchwarzschildHilbert.exteriorInversePlus_hasDerivAt`](../lean/SchwarzschildHilbert/ExteriorInverseRegularity.lean#L44)

R>0,r>R; HasDerivAt (exteriorInversePlus R) (q/(R*s)) r; q=exp(r/R-1), s=sqrt(q^2-1). Scalar exterior result only; no horizon, 4D inverse differential or physical validation.

- [`SchwarzschildHilbert.exteriorInverseMinus_hasDerivAt`](../lean/SchwarzschildHilbert/ExteriorInverseRegularity.lean#L58)

R>0,r>R; HasDerivAt (exteriorInverseMinus R) (-q/(R*s)) r; q=exp(r/R-1), s=sqrt(q^2-1). Scalar exterior result only; no horizon, 4D inverse differential or physical validation.

- [`SchwarzschildHilbert.exteriorInversePlus_tanh`](../lean/SchwarzschildHilbert/ExteriorInverseRegularity.lean#L64)

R>0,r>R; tanh(exteriorInversePlus R r)=s/q, derived from the established cosh logarithmic inverse and sinh positivity. Scalar exterior result only; no horizon, 4D inverse differential or physical validation.

- [`SchwarzschildHilbert.exteriorInverseMinus_tanh`](../lean/SchwarzschildHilbert/ExteriorInverseRegularity.lean#L79)

R>0,r>R; tanh(exteriorInverseMinus R r)=-s/q by the defined negative branch. Scalar exterior result only; no horizon, 4D inverse differential or physical validation.

- [`SchwarzschildHilbert.exteriorInversePlus_derivative_eq_reciprocal`](../lean/SchwarzschildHilbert/ExteriorInverseRegularity.lean#L84)

R>0,r>R; q/(R*s)=1/(R*tanh(exteriorInversePlus R r)). Scalar exterior result only; no horizon, 4D inverse differential or physical validation.

- [`SchwarzschildHilbert.exteriorInverseMinus_derivative_eq_reciprocal`](../lean/SchwarzschildHilbert/ExteriorInverseRegularity.lean#L91)

R>0,r>R; -q/(R*s)=1/(R*tanh(exteriorInverseMinus R r)). Scalar exterior result only; no horizon, 4D inverse differential or physical validation.

- [`SchwarzschildHilbert.exteriorInverse_derivative_signs`](../lean/SchwarzschildHilbert/ExteriorInverseRegularity.lean#L99)

R>0,r>R; q/(R*s)>0 and -q/(R*s)<0; R*s and R*tanh(Iplus(r)), R*tanh(Iminus(r)) are nonzero. Both derivative coefficients are explicitly proved nonzero from their strict signs. Scalar exterior result only; no horizon, 4D inverse differential or physical validation.

## ExteriorInverseDifferential

[Source intégrale](../lean/SchwarzschildHilbert/ExteriorInverseDifferential.lean)

- [`SchwarzschildHilbert.exteriorPsi_hasFDerivAt`](../lean/SchwarzschildHilbert/ExteriorInverseDifferential.lean#L34)

Contract A. For fixed Boolean branch b, R>0 and x:Fin 4 -> Real with R<x 1, HasFDerivAt (exteriorPsi b R) (exteriorPsiDerivative b R (x 1)) x. Scalar C1d and projection derivatives are proved dependencies, not hypotheses. C2d only; no horizon, C2e metric pullback or physical validation.

- [`SchwarzschildHilbert.exteriorPsiDerivative_matrix`](../lean/SchwarzschildHilbert/ExteriorInverseDifferential.lean#L51)

Contract B. For all b,R,r,v, exteriorPsiDerivative b R r v = (exteriorInverseJacobian b R r).mulVec v. Definitional linear action only; differentiability interpretation requires contract A. C2d only; no horizon, C2e metric pullback or physical validation.

- [`SchwarzschildHilbert.exteriorInverseSlope_reciprocal`](../lean/SchwarzschildHilbert/ExteriorInverseDifferential.lean#L57)

Auxiliary. For R>0,r>R, exteriorInverseSlope b R r = 1/(R*tanh(I_b(r))), with the existing positive or negative inverse selected by b. C2d only; no horizon, C2e metric pullback or physical validation.

- [`SchwarzschildHilbert.exteriorJacobian_inverse_right`](../lean/SchwarzschildHilbert/ExteriorInverseDifferential.lean#L67)

Contract C. For R>0,r>R, exteriorJacobian R (I_b(r)) * exteriorInverseJacobian b R r = identity. The forward matrix is evaluated at the selected inverse radius. C2d only; no horizon, C2e metric pullback or physical validation.

- [`SchwarzschildHilbert.exteriorJacobian_inverse_left`](../lean/SchwarzschildHilbert/ExteriorInverseDifferential.lean#L85)

Contract D. For R>0 and (if b then 0<rho else rho<0), exteriorInverseJacobian b R (exteriorRadius R rho) * exteriorJacobian R rho = identity. Branch and evaluation point are essential. C2d only; no horizon, C2e metric pullback or physical validation.

## KruskalBranches

[Source intégrale](../lean/SchwarzschildHilbert/KruskalBranches.lean)

- [`SchwarzschildHilbert.kruskal_log_argument_ne_zero`](../lean/SchwarzschildHilbert/KruskalBranches.lean#L36)

m>0, r≠2m. The argument r/(2m)-1 of the absolute logarithm is nonzero. Scalar mathematics only; no global or empirical validation.

- [`SchwarzschildHilbert.kruskalKMinus_pos`](../lean/SchwarzschildHilbert/KruskalBranches.lean#L44)

m>0,r>0. Primary negative-exponent factor kMinus is strictly positive. Scalar mathematics only; no global or empirical validation.

- [`SchwarzschildHilbert.kruskalKPlus_pos`](../lean/SchwarzschildHilbert/KruskalBranches.lean#L49)

m>0,r>0. Printed positive-exponent factor kPlus is strictly positive. Scalar mathematics only; no global or empirical validation.

- [`SchwarzschildHilbert.kruskal_nonzero`](../lean/SchwarzschildHilbert/KruskalBranches.lean#L55)

m>0,r>0,r≠2m. m,r,2m,16m², absolute logarithm argument and both k factors are nonzero. Scalar mathematics only; no global or empirical validation.

- [`SchwarzschildHilbert.kruskal_exp_xi`](../lean/SchwarzschildHilbert/KruskalBranches.lean#L62)

m>0,r≠2m. exp(xi/(2m))=exp(r/(2m))*abs(r/(2m)-1). Auxiliary real identity; r may be negative here. Scalar mathematics only; no global or empirical validation.

- [`SchwarzschildHilbert.kruskalFMinus_exterior`](../lean/SchwarzschildHilbert/KruskalBranches.lean#L73)

m>0,r>2m. FMinus=exp(xi/(2m))/(16m²); equality derived from definitions, not assumed. Scalar mathematics only; no global or empirical validation.

- [`SchwarzschildHilbert.kruskalFMinus_interior`](../lean/SchwarzschildHilbert/KruskalBranches.lean#L87)

m>0,0<r<2m. FMinus=-exp(xi/(2m))/(16m²); exact real branch correction, not the printed positive equality. Scalar mathematics only; no global or empirical validation.

- [`SchwarzschildHilbert.kruskalFMinus_interior_neg`](../lean/SchwarzschildHilbert/KruskalBranches.lean#L100)

m>0,0<r<2m. FMinus is strictly negative. Scalar mathematics only; no global or empirical validation.

- [`SchwarzschildHilbert.kruskalFPlus_interior_neg`](../lean/SchwarzschildHilbert/KruskalBranches.lean#L106)

m>0,0<r<2m. FPlus is strictly negative even with the printed positive exponent. Scalar mathematics only; no global or empirical validation.

- [`SchwarzschildHilbert.kruskalFMinus_at_mass`](../lean/SchwarzschildHilbert/KruskalBranches.lean#L114)

m>0,r=m. Exact value FMinus(m,m)=-exp(1/2)/(32m²). Scalar mathematics only; no global or empirical validation.

- [`SchwarzschildHilbert.petit92_interior_counterexample`](../lean/SchwarzschildHilbert/KruskalBranches.lean#L123)

m>0,r=m. FMinus differs from the positive right hand side of (92); no complex coordinates or metric assertion. Scalar mathematics only; no global or empirical validation.

- [`SchwarzschildHilbert.petit85_exterior_normalization`](../lean/SchwarzschildHilbert/KruskalBranches.lean#L130)

m>0,r>2m. The f² line of (85), eta=1/(4m), normalizes to kMinus, preserving the negative exponent. Scalar mathematics only; no global or empirical validation.

- [`SchwarzschildHilbert.petit85_exterior_amplitude`](../lean/SchwarzschildHilbert/KruskalBranches.lean#L142)

m>0,r>2m. Common u,v amplitude of (85), eta=1/(4m), equals sqrt(r/(2m)-1)*exp(r/(4m)). Scalar mathematics only; no global or empirical validation.

- [`SchwarzschildHilbert.petit85_exterior_coordinate`](../lean/SchwarzschildHilbert/KruskalBranches.lean#L150)

m>0,r>2m, x real, h arbitrary real function. Common amplitude times h(eta*x) normalizes to sqrt(r/(2m)-1)*exp(r/(4m))*h(x/(4m)). Instantiate h=cosh or sinh for u,v; no differential conclusion. Scalar mathematics only; no global or empirical validation.

- [`SchwarzschildHilbert.kruskalKMinus_lt_plus`](../lean/SchwarzschildHilbert/KruskalBranches.lean#L160)

m>0,r>0. kMinus<kPlus: exact separation of exponent variants; independent of the interior branch sign. Scalar mathematics only; no global or empirical validation.

</details>
