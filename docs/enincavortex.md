# EnincaVortex

[Accueil](../README.fr.md) · [English overview](../README.md) · [Vérification](../verification/latest.json)

245 théorèmes. Les formules, domaines et hypothèses exacts figurent dans les déclarations Lean liées ci-dessous.

Les descriptions de portée sont des aides de lecture. Le contrôle Lean porte sur le type exact de chaque théorème. Les numéros d’équations renvoient à leur contexte scientifique, sans certifier intégralement les publications sources.

[Supplément indépendant sur la circulation et la condensation](../supplements/enincavortex/README.md) · 143 énoncés supplémentaires avec leur propre audit et leurs limites scientifiques.

## Équations et portée des preuves

### Vitesse radiale : critère exact de comparaison

Pour deux états au même rayon $r>0$, avec $\rho_s,\rho_h>0$, $g_s>0$
et les bilans supposés $rg_s=\rho_sv_s^2$, $rg_h=\rho_hv_h^2$ :

$$
\frac{|v_h|}{|v_s|}=\sqrt{\frac{\rho_s}{\rho_h}\frac{g_h}{g_s}},
\qquad
|v_h|>|v_s|\ \Longleftrightarrow
\frac{g_h}{g_s}>\frac{\rho_h}{\rho_s}.
$$

Une densité plus faible ne suffit pas à démontrer une accélération : il faut
aussi contrôler le gradient de pression $g$. Les vitesses sont comparées en
valeur absolue. [Lean : radial_velocity_ratio](../lean/EnincaVortex/RadialComparison.lean#L24) ·
[Lean : radial_amplification_iff](../lean/EnincaVortex/RadialComparison.lean#L45).

### Géométrie barocline et moment angulaire

Pour des composantes méridionales, la production définie par le produit
vectoriel donne, lorsque $\rho\ne0$ :

$$
\frac{(a_r,0,a_z)\times(p_r,0,p_z)}{\rho^2}
=\left(0,\frac{a_zp_r-a_rp_z}{\rho^2},0\right).
$$

Elle est nulle si les deux vecteurs sont parallèles. Une production non nulle
n'implique pas une croissance universelle de la vitesse tangentielle.
Pour $R,V$ dérivables et $R\ne0$, l'hypothèse sans couple conduit à :

$$
V'+\frac{R'V}{R}=0
\quad\Longrightarrow\quad
\frac{d}{dt}(RV)=0.
$$

[Lean : meridional](../lean/EnincaVortex/BaroclinicGeometry.lean#L43) ·
[Lean : angular_momentum_derivative](../lean/EnincaVortex/BaroclinicGeometry.lean#L65) ·
[Lean : no_universal_growth](../lean/EnincaVortex/BaroclinicGeometry.lean#L84).

### Des bilans d'espèces aux fractions massiques

On note $D_t=\partial_t+\mathbf v\cdot\nabla$ et
$\mathcal C(f)=\partial_tf+\nabla\cdot(f\mathbf v)$.
Pour des champs différentiables et une vitesse commune :

$$
\mathcal C(\rho q)=q\,\mathcal C(\rho)+\rho D_tq.
$$

Avec $\rho>0$, $q_a+q_v+q_c=1$, et les bilans d'air, de vapeur et de liquide
$\mathcal C(\rho q_a)=0$, $\mathcal C(\rho q_v)=-m$,
$\mathcal C(\rho q_c)=m$, Lean déduit :

$$
\mathcal C(\rho)=0,\qquad D_tq_a=0,\qquad
D_t(q_v+q_c)=0,\qquad D_tq_c=\frac m\rho.
$$

Ces implications locales ne démontrent pas l'existence d'une solution globale
ni la préservation globale des bornes des fractions.
[Lean : conservative_product](../lean/EnincaVortex/SpeciesBalance.lean#L62) ·
[Lean : species_balances_imply_fraction_rates](../lean/EnincaVortex/SpeciesBalance.lean#L134).

### Enthalpie et chaleur latente

Posons $h=q_ah_a(T)+q_vh_v(T)+q_ch_l(T)$,
$c_p=q_ah_a'(T)+q_vh_v'(T)+q_ch_l'(T)$ et $L(T)=h_v(T)-h_l(T)$.
Sous les bilans précédents et les hypothèses de différentiabilité :

$$
\rho D_th=\rho c_pD_tT-L(T)m.
$$

[Lean : species_enthalpy_balance](../lean/EnincaVortex/EnthalpyTransport.lean#L72).

### De l'énergie totale à la température

Sous les bilans d'espèces, l'équation de quantité de mouvement, une contrainte
symétrique et les hypothèses de régularité des modules, le bilan d'énergie totale
est équivalent au bilan thermique :

$$
\rho c_pD_tT
=D_tp+\boldsymbol\tau:\nabla\mathbf v
-\nabla\cdot\mathbf j_Q+Q+L(T)m.
$$

Pour $\rho c_p\ne0$, cette équation détermine $D_tT$ par division par
$\rho c_p$. Le terme latent est compté une seule fois.
La définition de l'énergie interne du mélange est celle du module lié.
[Lean : total_iff_temperature](../lean/EnincaVortex/TemperatureEquivalence.lean#L59) ·
[Lean : temperature_iff_rate](../lean/EnincaVortex/TemperatureEquivalence.lean#L103).

### Obstruction dans une fermeture calorique

À température et fraction totale $q_t$ fixées, le modèle littéral est
$h_{\mathrm{lit}}(q)=[(1-q_t)c_{pa}+q_tc_{pv}-qL'(T)]T$.
Sa compatibilité avec la dérivée de phase attendue satisfait :

$$
\frac{\partial h_{\mathrm{lit}}}{\partial q}=-TL'(T),
\qquad
\frac{\partial h_{\mathrm{lit}}}{\partial q}=-L(T)
\ \Longleftrightarrow\ L(T)=TL'(T).
$$

C'est une condition vérifiée, et non une identité vraie pour toute chaleur
latente. Un contre-exemple à chaleur latente constante positive est conservé.
[Lean : phase_hasDerivAt](../lean/EnincaVortex/CaloricPhase.lean#L61) ·
[Lean : phase_compatibility_iff](../lean/EnincaVortex/CaloricPhase.lean#L79) ·
[Lean : constant_positive_witness](../lean/EnincaVortex/CaloricPhase.lean#L157).

### Température et changement de phase à volume constant

À fraction liquide $q$ fixée, si $L'$ est dérivable au point $T$, le modèle de
[capacité calorifique](../lean/EnincaVortex/CaloricTemperature.md) donne

$$
\partial_T e-C_v=-qT L''(T).
$$

Pour $q,T>0$, la compatibilité au point considéré équivaut donc à $L''(T)=0$.
Lorsque $q=0$ ou $T=0$, le résidu s’annule indépendamment de cette courbure.

Avec des coefficients constants, un taux de conversion prescrit $\sigma$ et
un décalage d’énergie nul, la cellule isochore admet la trajectoire

$$
q(t)=q_0+\sigma t,\qquad e(t)=e_0-\chi L\sigma t,\qquad
T(t)=\frac{e(t)+Lq(t)}{B+R_v q(t)}.
$$

La reconstruction physique de la température exige un dénominateur non nul.
Les [identités de mélange](../lean/EnincaVortex/IsochoricEquivalence.md)
et la [solution de référence](../lean/EnincaVortex/IsochoricOracle.md)
décrivent une cellule sans écoulement spatial.

### Admission sèche et circulation

Deux constructions délimitent les hypothèses utilisables. Le [champ linéaire](../lean/EnincaVortex/DryAdmission.md)
impose $a=b=0$ si les deux composantes horizontales s’annulent au mur en
$(r,0)$ avec $r>0$. Pour le [champ polynomial](../lean/EnincaVortex/DryPressureCompatibility.md)
qui s’annule déjà au sol, les gradients de pression imposés sur le carré
unité à $z=1$ sont incompatibles si $ab\rho\ne0$.

Sur un anneau hors de l’axe, en autorisant le glissement, un autre champ
résout les équations stationnaires d’Euler avec

$$
u_r=-\frac{c}{r},\qquad u_\theta=\frac{k}{r},\qquad
p=p_0-\frac{\rho(c^2+k^2)}{2r^2},\qquad \Gamma=2\pi k.
$$

La circulation est fournie à l’entrée. La [construction annulaire](../lean/EnincaVortex/AnnularAdmission.md)
ne décrit pas sa génération à partir du repos.

### Pourquoi le signe de la réponse mécanique peut changer

Dans le [modèle axial](../lean/EnincaVortex/LatentMechanical.md), la conversion
et la vitesse sont données par

$$
s(a)=\tfrac14+ba,\qquad u_\chi(t)=1-\tfrac12(1-\chi)bt^2.
$$

À $t=1$, la vitesse de référence avec $\chi=1$ vaut 1. Pour $\chi=0$, elle
vaut $15/16$ si $b=1/8$ et $17/16$ si $b=-1/8$. Pour $b=0$, les deux vitesses
coïncident. Le débit total de conversion sur $[-1,1]$ reste le même dans
les trois cas. Les vitesses comparées sont axiales. L’effet de la chaleur
latente sur la vitesse tangentielle d’un vortex réel reste ouvert.

### 17 décembre 2026

[LatentRotating](../lean/EnincaVortex/LatentRotating.md) · 11 énoncé(s)

[LatentIntegral](../lean/EnincaVortex/LatentIntegral.md) · 7 énoncé(s)

[CoreAdmission](../lean/EnincaVortex/CoreAdmission.md) · 16 énoncé(s)

[LatentFixed](../lean/EnincaVortex/LatentFixed.md) · 18 énoncé(s)

[CorePath](../lean/EnincaVortex/CorePath.md) · 25 énoncé(s)

### Vitesse tangentielle à étiquette matérielle fixée

Dans la [construction en rotation](../lean/EnincaVortex/LatentRotating.md),
les expériences D et C partagent les mêmes données initiales. D conserve
l’énergie totale avec travail de pression et C retire le taux de conversion.
Pour une étiquette $a>0$, les positions radiales et les vitesses vérifient

$$
r_D=\sqrt{a^2+t^3/3},\qquad r_C=a,\qquad
|v_D|=1/r_D < 1/r_C=|v_C| \quad (t>0).
$$

À $t=0$, les vitesses sont égales. Les dérivées des composantes de vitesse
à étiquette fixée sont distinctes des composantes de l’accélération physique,
qui comportent aussi les termes géométriques $-v^2/r$ et $uv/r$.

Les bornes thermodynamiques sont établies pour $1\le a\le 2$ et
$0\le t\le 1/32$. Le taux est prescrit à partir de D, la rotation est
initiale et les frontières mobiles diffèrent. Le bilan est local.
L’interprétation causale pour un vortex d’admission réel reste ouverte.

### Bilan sur l’anneau et comparaison à parois fixes

Sur le même intervalle temporel, le [bilan intégré](../lean/EnincaVortex/LatentIntegral.md)
pondère chaque énergie par la mesure matérielle $a\,da$. Par unité de hauteur et d’angle,

$$
\mathcal E_i(t)=\int_1^2 a E_i(t,a)\,da,\qquad
\mathcal E_D'=F_D(t,1)-F_D(t,2),\qquad
\mathcal E_C'=-\int_1^2 a s(t,a)\,da.
$$

Le travail des pressions aux deux frontières mobiles intervient dans cette comparaison.
Une seconde [construction à parois fixes avec glissement](../lean/EnincaVortex/LatentFixed.md)
pose $0\le k\le 1$, $q(0)=1/4$ et $q'=k(3/4-q)$. Pour $0\le t\le 1/32$,

$$
\mathcal E_D-\mathcal E_C=\tfrac32(q(t)-\tfrac14),\qquad
|v_D(t,a)|=|v_C(t,a)|\quad (1\le a\le 2).
$$

Pour $k>0$ et $t>0$, la pression et l’énergie totale sont plus élevées dans D.
L’égalité des vitesses tangentielles vaut pour les solutions de la classe définie
dans ce modèle. Elle explique pourquoi une différence de pression ne suffit
pas à déduire une accélération tangentielle dans cette configuration.

### Écoulement sec avec cœur et trajectoires

Le [modèle de cœur](../lean/EnincaVortex/CoreAdmission.md) vérifie les équations
d’Euler dans un cylindre avec glissement au sol. La rotation est fournie au départ
et à l’entrée. Pour une trajectoire dont le rayon au temps $t$ a pour carré $s$,
le [calcul matériel](../lean/EnincaVortex/CorePath.md) donne
$r^2(u)=s\exp(2a(t-u))$. Ces calculs concernent un écoulement sec.

## Catalogue exhaustif des preuves

Les formules ci-dessus donnent une lecture mathématique des résultats principaux. Le catalogue conserve les **245 déclarations**, leurs hypothèses exactes, leurs références et leurs limites. Il comprend aussi les lemmes intermédiaires et les contre-exemples. La notation de cette page ne remplace pas le type Lean.

<details>
<summary>Ouvrir les 245 déclarations et leurs sources Lean</summary>

## RadialComparison

[Source intégrale](../lean/EnincaVortex/RadialComparison.lean)

- [`EnincaVortex.radial_square`](../lean/EnincaVortex/RadialComparison.lean#L19)

rho>0; r*g=rho*v² ⇒ v²=r*g/rho. r need not be positive. Real scalar algebra only; no physical derivation or causal claim.

- [`EnincaVortex.radial_velocity_ratio`](../lean/EnincaVortex/RadialComparison.lean#L24)

H: common r>0, rs,rh,gs>0 and both balances ⇒ |vh|/|vs|=sqrt((rs/rh)*(gh/gs)); gh=0 included. Real scalar algebra only; no physical derivation or causal claim.

- [`EnincaVortex.radial_square_difference`](../lean/EnincaVortex/RadialComparison.lean#L37)

rs,rh,gs>0 and both balances ⇒ vh²-vs²=(r*gs/rh)*(gh/gs-rh/rs); no r>0 required. Real scalar algebra only; no physical derivation or causal claim.

- [`EnincaVortex.radial_amplification_iff`](../lean/EnincaVortex/RadialComparison.lean#L45)

Under H, |vs|<|vh| iff rh/rs<gh/gs. Real scalar algebra only; no physical derivation or causal claim.

- [`EnincaVortex.radial_attenuation_iff`](../lean/EnincaVortex/RadialComparison.lean#L53)

Under H, |vh|<|vs| iff gh/gs<rh/rs. Real scalar algebra only; no physical derivation or causal claim.

- [`EnincaVortex.radial_equality_iff`](../lean/EnincaVortex/RadialComparison.lean#L66)

Under H, |vh|=|vs| iff gh/gs=rh/rs; orientation unrestricted. Real scalar algebra only; no physical derivation or causal claim.

- [`EnincaVortex.lower_density_can_attenuate`](../lean/EnincaVortex/RadialComparison.lean#L82)

Exact existing EV-C001 witness; no new discovery or condensation simulation. Real scalar algebra only; no physical derivation or causal claim.

- [`EnincaVortex.radial_dry_admissibility`](../lean/EnincaVortex/RadialComparison.lean#L88)

r,gs>0 and dry balance imply rs>0 and vs≠0; rs>0 is redundant under these premises. Real scalar algebra only; no physical derivation or causal claim.

- [`EnincaVortex.radial_humid_gradient_nonneg`](../lean/EnincaVortex/RadialComparison.lean#L104)

r,rh>0 and wet balance imply gh≥0, not gh>0. Real scalar algebra only; no physical derivation or causal claim.

- [`EnincaVortex.radial_humid_zero_iff`](../lean/EnincaVortex/RadialComparison.lean#L111)

r,rh>0 and wet balance imply gh=0 iff vh=0. Real scalar algebra only; no physical derivation or causal claim.

- [`EnincaVortex.radial_zero_humid_ratio`](../lean/EnincaVortex/RadialComparison.lean#L124)

Under H and gh=0, vh=0, module ratio zero and strict attenuation. Real scalar algebra only; no physical derivation or causal claim.

- [`EnincaVortex.signed_velocity_counterexample`](../lean/EnincaVortex/RadialComparison.lean#L136)

Exact r=rs=rh=gs=gh=1, vs=1,vh=-1 witness: equal modules, unequal signed velocities and negative signed ratio. Real scalar algebra only; no physical derivation or causal claim.

- [`EnincaVortex.axis_counterexample`](../lean/EnincaVortex/RadialComparison.lean#L143)

Exact r=0,rs=rh=gs=1,gh=4,vs=vh=0 witness: balances true, ratio and amplification criterion false. Real scalar algebra only; no physical derivation or causal claim.

- [`EnincaVortex.dry_zero_counterexample`](../lean/EnincaVortex/RadialComparison.lean#L153)

Exact r=rs=rh=gh=vh=1,gs=vs=0 witness: attenuation criterion false; totalized ratio identity remains true but has no physical quotient meaning. Real scalar algebra only; no physical derivation or causal claim.

- [`EnincaVortex.zero_humid_density_counterexample`](../lean/EnincaVortex/RadialComparison.lean#L161)

Exact r=rs=gs=vs=1,rh=gh=0,vh=2 witness invalidates ratio without rh>0. Real scalar algebra only; no physical derivation or causal claim.

- [`EnincaVortex.negative_humid_density_counterexample`](../lean/EnincaVortex/RadialComparison.lean#L167)

Exact r=rs=gs=vs=1,rh=-1,gh=-4,vh=2 witness invalidates gradient nonnegativity and amplification criterion without rh>0. Real scalar algebra only; no physical derivation or causal claim.

- [`EnincaVortex.omitted_dry_balance_counterexample`](../lean/EnincaVortex/RadialComparison.lean#L174)

All inputs 1 except vs=2: wet balance true, dry balance false and claimed ratio false. Real scalar algebra only; no physical derivation or causal claim.

- [`EnincaVortex.omitted_humid_balance_counterexample`](../lean/EnincaVortex/RadialComparison.lean#L180)

All inputs 1 except vh=2: dry balance true, wet balance false and claimed ratio false. Real scalar algebra only; no physical derivation or causal claim.

- [`EnincaVortex.different_radii_counterexample`](../lean/EnincaVortex/RadialComparison.lean#L186)

Dry radius 1, wet radius 4, densities and gradients 1, velocities 1 and 2: separate balances hold but common-radius criterion fails. Real scalar algebra only; no physical derivation or causal claim.

## BaroclinicGeometry

[Source intégrale](../lean/EnincaVortex/BaroclinicGeometry.lean)

- [`EnincaVortex.Baroclinic.parallel_right`](../lean/EnincaVortex/BaroclinicGeometry.lean#L31)

For arbitrary real rho,c and a, B(rho,a,c*a)=0; algebra only at rho=0.

- [`EnincaVortex.Baroclinic.parallel_left`](../lean/EnincaVortex/BaroclinicGeometry.lean#L37)

For arbitrary real rho,c and a, B(rho,c*a,a)=0; includes zero-gradient cases.

- [`EnincaVortex.Baroclinic.meridional`](../lean/EnincaVortex/BaroclinicGeometry.lean#L43)

Coordinate identity for two meridional gradients.

- [`EnincaVortex.Baroclinic.radial_zero`](../lean/EnincaVortex/BaroclinicGeometry.lean#L48)

Purely radial gradients yield zero production.

- [`EnincaVortex.Baroclinic.meridional_zero_iff`](../lean/EnincaVortex/BaroclinicGeometry.lean#L52)

rho≠0: production zero iff az*pr=ar*pz.

- [`EnincaVortex.Baroclinic.torque_free_product`](../lean/EnincaVortex/BaroclinicGeometry.lean#L58)

r≠0 and a+u*v/r=0 imply u*v+r*a=0; algebraic Euler component.

- [`EnincaVortex.Baroclinic.angular_momentum_derivative`](../lean/EnincaVortex/BaroclinicGeometry.lean#L65)

HasDerivAt R u t, HasDerivAt V a t, R(t)≠0 and azimuthal Euler imply HasDerivAt (R*V) 0 t.

- [`EnincaVortex.Baroclinic.expansion_decreases`](../lean/EnincaVortex/BaroclinicGeometry.lean#L73)

r,u,v>0 and azimuthal Euler imply acceleration a<0.

- [`EnincaVortex.Baroclinic.exact_local_witness`](../lean/EnincaVortex/BaroclinicGeometry.lean#L79)

Exact rational point of W1: rho=2, gradients (2,0,0),(2,0,1), B_theta=-1/2, u=v=r=1,a=-1.

- [`EnincaVortex.Baroclinic.no_universal_growth`](../lean/EnincaVortex/BaroclinicGeometry.lean#L84)

Refutation of universal positive acceleration from nonzero B and scalar azimuthal Euler; PDE realization is analytic in S4.

- [`EnincaVortex.Baroclinic.radius_floor_bound`](../lean/EnincaVortex/BaroclinicGeometry.lean#L97)

rmin>0, rmin≤r, r*v=ell imply |v|≤|ell|/rmin.

- [`EnincaVortex.Baroclinic.particle_swirl_derivative`](../lean/EnincaVortex/BaroclinicGeometry.lean#L106)

1+t≠0 implies derivative of s/(1+t) is -s/(1+t)^2.

- [`EnincaVortex.Baroclinic.steady_local_witness`](../lean/EnincaVortex/BaroclinicGeometry.lean#L115)

Exact point of W5: rho=1, gradients (0,0,1),(1,0,0), B_theta=1, u=0,v=r=1,a=0. Full PDE verification remains analytic.

## SpeciesBalance

[Source intégrale](../lean/EnincaVortex/SpeciesBalance.lean)

- [`EnincaVortex.SpeciesBalance.partial_mul`](../lean/EnincaVortex/SpeciesBalance.lean#L37)

DifferentiableAt f,g at z: actual Cartesian partial derivative of a product.

- [`EnincaVortex.SpeciesBalance.partial_add`](../lean/EnincaVortex/SpeciesBalance.lean#L43)

DifferentiableAt f,g at z: actual Cartesian partial derivative of a sum.

- [`EnincaVortex.SpeciesBalance.material_add`](../lean/EnincaVortex/SpeciesBalance.lean#L48)

DifferentiableAt f,g at z: D_v(f+g)=D_v f+D_v g.

- [`EnincaVortex.SpeciesBalance.conservative_eq_material`](../lean/EnincaVortex/SpeciesBalance.lean#L54)

DifferentiableAt f and all velocity components: C_v f=D_v f+f div v.

- [`EnincaVortex.SpeciesBalance.conservative_product`](../lean/EnincaVortex/SpeciesBalance.lean#L62)

DifferentiableAt rho,q,v at z: C_v(rho*q)=q*C_v rho+rho*D_v q.

- [`EnincaVortex.SpeciesBalance.conservative_add`](../lean/EnincaVortex/SpeciesBalance.lean#L72)

DifferentiableAt f,g,v at z and shared velocity: C_v(f+g)=C_v f+C_v g.

- [`EnincaVortex.SpeciesBalance.total_mass_of_species`](../lean/EnincaVortex/SpeciesBalance.lean#L83)

DifferentiableAt rho,qa,qv,qc,v; global defining partition qa+qv+qc=1; D1 sources 0,-m,m imply total mass balance. No density positivity needed.

- [`EnincaVortex.SpeciesBalance.fraction_of_conservative`](../lean/EnincaVortex/SpeciesBalance.lean#L104)

Differentiability, rho(z)≠0, total mass balance and species source s imply D_v q=s/rho. No fraction bounds required.

- [`EnincaVortex.SpeciesBalance.water_and_liquid`](../lean/EnincaVortex/SpeciesBalance.lean#L116)

Differentiability, rho(z)>0, mass balance and vapour/liquid sources -m,m imply D_v(qv+qc)=0 and D_v qc=m/rho.

- [`EnincaVortex.SpeciesBalance.species_balances_imply_fraction_rates`](../lean/EnincaVortex/SpeciesBalance.lean#L134)

Differentiability, rho(z)>0, defining partition qa+qv+qc=1 and three D1 balances imply total mass balance, D_v qa=0, D_v(qv+qc)=0 and D_v qc=m/rho. No conclusions assumed.

- [`EnincaVortex.SpeciesBalance.vacuum_source_zero`](../lean/EnincaVortex/SpeciesBalance.lean#L152)

Under differentiability, rho(z)=0, mass balance and species balance, source s=0; does not determine fraction derivative.

- [`EnincaVortex.SpeciesBalance.rate_signs`](../lean/EnincaVortex/SpeciesBalance.lean#L162)

For rho>0, m/rho has exactly the sign and zero set of m; no fluid speed conclusion.

- [`EnincaVortex.SpeciesBalance.zero_velocity_affine`](../lean/EnincaVortex/SpeciesBalance.lean#L174)

Actual Frechet differentiation of q=c+m*t at zero velocity: conservative and material derivatives equal m.

- [`EnincaVortex.SpeciesBalance.affine_species_witness`](../lean/EnincaVortex/SpeciesBalance.lean#L181)

rho=1, v=0: affine qa=1-qt,qv=qt-c-m*t,qc=c+m*t satisfy D1 and normalization, without fraction positivity claims.

- [`EnincaVortex.SpeciesBalance.boundary_exit`](../lean/EnincaVortex/SpeciesBalance.lean#L193)

For t>0, qc=-t exits the lower face and qc=qt+t exits the upper face, with boundary initial values. Combined with affine_species_witness refutes invariance from initial bounds and D1 alone.

- [`EnincaVortex.SpeciesBalance.vacuum_arbitrary_rate`](../lean/EnincaVortex/SpeciesBalance.lean#L201)

rho=0,v=0,q=c+m*t: mass and species balances vanish while material derivative is arbitrary m; not physically defined vacuum fractions.

## EnthalpyTransport

[Source intégrale](../lean/EnincaVortex/EnthalpyTransport.lean)

- [`EnincaVortex.EnthalpyTransport.material_mul`](../lean/EnincaVortex/EnthalpyTransport.lean#L31)

Actual material derivative product rule for two fields differentiable at z; reuses SpeciesBalance.partial_mul. No balance or physical causality.

- [`EnincaVortex.EnthalpyTransport.material_comp`](../lean/EnincaVortex/EnthalpyTransport.lean#L39)

Actual material chain rule D_v(h composed with T)=deriv h(T(z))*D_v T, with DifferentiableAt T at z and h at T(z); no independent rate symbol or chain-rule premise.

- [`EnincaVortex.EnthalpyTransport.mixture_material_chain`](../lean/EnincaVortex/EnthalpyTransport.lean#L48)

Differentiable fractions, T and three temperature-only phase enthalpies: D_v h=cp_m D_v T+ha D_v qa+hv D_v qv+hl D_v qc. No D1 or energy equation assumed.

- [`EnincaVortex.EnthalpyTransport.species_enthalpy_balance`](../lean/EnincaVortex/EnthalpyTransport.lean#L72)

D1 with sources (0,-m,m), normalized fractions and differentiable rho, fractions, T, velocity and phase enthalpies implies rho D_v h=rho cp_m D_v T-L*m. Total mass is derived by EV-E008. No sign hypothesis on rho,m,L,cp_m; vacuum included algebraically. No derivation from D3, phase kinetics or velocity effect.

- [`EnincaVortex.EnthalpyTransport.species_enthalpy_divided`](../lean/EnincaVortex/EnthalpyTransport.lean#L105)

Same D1 and differentiability hypotheses plus rho(z)>0 imply D_v h=cp_m D_v T-L*(m/rho). No division by cp_m, no D3-to-D5 implication or physical speed conclusion.

## EnergyEnthalpy

[Source intégrale](../lean/EnincaVortex/EnergyEnthalpy.lean)

- [`EnincaVortex.EnergyEnthalpy.kinetic_differentiable`](../lean/EnincaVortex/EnergyEnthalpy.lean#L38)

Differentiability at z of half the Euclidean sum of velocity squares, from differentiability of all three components.

- [`EnincaVortex.EnergyEnthalpy.kinetic_material`](../lean/EnincaVortex/EnergyEnthalpy.lean#L44)

Actual material derivative of the kinetic energy equals v dot D_v v; differentiable velocity at z, no balance premise and no density restriction.

- [`EnincaVortex.EnergyEnthalpy.stress_power`](../lean/EnincaVortex/EnergyEnthalpy.lean#L61)

div(tau v)=v dot div(tau)+tau:grad(v) for differentiable velocity and stress components at z and fieldwise symmetric tau. Explicit Cartesian indices.

- [`EnincaVortex.EnergyEnthalpy.kinetic_of_momentum`](../lean/EnincaVortex/EnergyEnthalpy.lean#L88)

Derives rho D_v K=-v dot grad(p)+div(tau) dot v+rho f dot v from componentwise D2 and velocity differentiability. No kinetic balance assumed, no density division.

- [`EnincaVortex.EnergyEnthalpy.material_quotient`](../lean/EnincaVortex/EnergyEnthalpy.lean#L103)

Actual material derivative of p/rho for differentiable p,rho at z with rho(z) nonzero. No inference at vacuum or physical divergence.

- [`EnincaVortex.EnergyEnthalpy.enthalpy_material`](../lean/EnincaVortex/EnergyEnthalpy.lean#L117)

Under total mass balance, differentiable rho,e,p,v and rho(z) nonzero, rho D_v(e+p/rho)=rho D_v e+D_v p+p div(v). Mass is a premise only for this auxiliary.

- [`EnincaVortex.EnergyEnthalpy.total_flux_split`](../lean/EnincaVortex/EnergyEnthalpy.lean#L140)

Differential expansion of the complete conservative D3 flux (rho E+p)v for differentiable rho,E,p,v. No energy balance premise.

- [`EnincaVortex.EnergyEnthalpy.total_iff_enthalpy`](../lean/EnincaVortex/EnergyEnthalpy.lean#L165)

From D1 with normalized species, D2, differentiable rho,fractions,e,p,v,tau, symmetric stress and rho(z)>0: D3 iff rho D_v(e+p/rho)=D_v p+tau:grad(v)-div(j_Q)+Q. Total mass and kinetic balance derived; no internal or enthalpy balance premise. One residual EV-E010 obligation, not D5, PDE existence, phase closure or physical causality.

## TemperatureEquivalence

[Source intégrale](../lean/EnincaVortex/TemperatureEquivalence.lean)

- [`EnincaVortex.TemperatureEquivalence.mixture_differentiable`](../lean/EnincaVortex/TemperatureEquivalence.lean#L28)

Differentiability of mixture enthalpy from differentiable fractions and temperature at z and phase enthalpies at T(z); no balance premise.

- [`EnincaVortex.TemperatureEquivalence.internal_differentiable`](../lean/EnincaVortex/TemperatureEquivalence.lean#L38)

Differentiability of e=h_mix-p/rho derived from those field and phase hypotheses plus differentiable rho,p and rho(z) nonzero. No internal energy balance assumed.

- [`EnincaVortex.TemperatureEquivalence.enthalpy_internal`](../lean/EnincaVortex/TemperatureEquivalence.lean#L51)

Equality of fields (h_mix-p/rho)+p/rho=h_mix. Auxiliary allowing derivative rewriting, algebraic even at rho=0 under Lean totalized division; no physical vacuum statement.

- [`EnincaVortex.TemperatureEquivalence.total_iff_temperature`](../lean/EnincaVortex/TemperatureEquivalence.lean#L59)

D1 with normalized fractions and D2, differentiable rho,p,fractions,T,phase enthalpies,v,tau, symmetric stress and rho(z)>0 imply D3 iff rho cp_m D_v T=D_v p+tau:grad(v)-div(j_Q)+Q+L*m, with e defined as h_mix-p/rho. Reuses EnergyEnthalpy.total_iff_enthalpy and EnthalpyTransport.species_enthalpy_balance; no energy balance premise or physical speed conclusion.

- [`EnincaVortex.TemperatureEquivalence.temperature_iff_specific_source`](../lean/EnincaVortex/TemperatureEquivalence.lean#L89)

For rho(z) nonzero, the temperature equation with volumetric source L*m is equivalent to D5 with rho*L*(m/rho). No kinetics, physical vacuum extension or new balance is assumed.

- [`EnincaVortex.TemperatureEquivalence.temperature_iff_rate`](../lean/EnincaVortex/TemperatureEquivalence.lean#L103)

The temperature equation determines the displayed material rate by division when rho(z) and cp_m(z) are nonzero; no sign or physical realization is inferred. Algebraic reformulation only.

- [`EnincaVortex.TemperatureEquivalence.temperature_zero_capacity_iff`](../lean/EnincaVortex/TemperatureEquivalence.lean#L116)

At cp_m(z)=0 the temperature equation is equivalent to thermalPower+L*m=0. Compatibility only; this equality supplies no isolated material temperature rate.

- [`EnincaVortex.TemperatureEquivalence.temperature_no_latent_iff`](../lean/EnincaVortex/TemperatureEquivalence.lean#L125)

For m=0 or L(T(z))=0, the temperature equation reduces to rho cp_m D_v T=thermalPower. This removes one source term, not every moisture effect or velocity coupling.

## CaloricPhase

[Source intégrale](../lean/EnincaVortex/CaloricPhase.lean)

- [`EnincaVortex.CaloricPhase.literal_reduction`](../lean/EnincaVortex/CaloricPhase.lean#L37)

D6 derived from literal (5.1),(5.2) with one real dL coefficient: cp=A-q*dL, cv=B+q*(cpv-cvv-dL), R=(1-qt)*(cpa-cva)+(qt-q)*(cpv-cvv), h_lit=(A-q*dL)*T. All parameters real; L(T)-only is the stated physical sub-contract, not inferred from the source.

- [`EnincaVortex.CaloricPhase.enthalpy_from_state`](../lean/EnincaVortex/CaloricPhase.lean#L53)

For rho nonzero, e=cv*T and p=rho*R*T imply e+p/rho=h_lit. No inference at vacuum or physical singularity.

- [`EnincaVortex.CaloricPhase.phase_hasDerivAt`](../lean/EnincaVortex/CaloricPhase.lean#L61)

Actual HasDerivAt in the real liquid-fraction variable q: derivative of the literal h is -T*dL, with T,qt and capacities fixed. All real q; endpoint values are derivatives of the polynomial extension.

- [`EnincaVortex.CaloricPhase.phase_residual`](../lean/EnincaVortex/CaloricPhase.lean#L73)

With HasDerivAt L dL T, deriv_q h_lit+L(T)=L(T)-T*deriv L(T). Genuine derivative premise on L only; phase derivative derived, not assumed. No C2 hypothesis or temperature-derivative test.

- [`EnincaVortex.CaloricPhase.phase_compatibility_iff`](../lean/EnincaVortex/CaloricPhase.lean#L79)

Under HasDerivAt L dL T, the phase requirement deriv_q h_lit=-L(T) holds iff L(T)=T*deriv L(T). Pointwise criterion, not a classification of all temperature laws.

- [`EnincaVortex.CaloricPhase.mixture_hasDerivAt`](../lean/EnincaVortex/CaloricPhase.lean#L85)

For the actual weighted phase enthalpies ha=cpa*T+ba, hv=cpv*T+bv, hl=hv-L, HasDerivAt h_mix (-L) q. T,qt and phase references fixed; independent of pressure/composition by the explicit sub-contract.

- [`EnincaVortex.CaloricPhase.reference_gap`](../lean/EnincaVortex/CaloricPhase.lean#L97)

Exact D7 gap h_lit-h_mix=q*(L-T*dL)-((1-qt)*ba+qt*bv), arbitrary real coefficients and fixed phase references. The symbol L here is its value at fixed T.

- [`EnincaVortex.CaloricPhase.gap_increment`](../lean/EnincaVortex/CaloricPhase.lean#L104)

Signed finite-increment gap equals delta*(L-T*dL), including delta=0 and negative delta. Physical use additionally requires both fractions in [0,qt]; no adiabatic path or dynamical evolution is proved.

- [`EnincaVortex.CaloricPhase.two_state_reference_obstruction`](../lean/EnincaVortex/CaloricPhase.lean#L112)

If q1!=q2 and L-T*dL!=0, one fixed pair of phase references cannot make h_lit=h_mix at both fractions. No equality is assumed as the desired conclusion; its conjunction is refuted.

- [`EnincaVortex.CaloricPhase.constant_capacities_positive`](../lean/EnincaVortex/CaloricPhase.lean#L126)

For ca>Ra>0,c>Rv>0 and 0<=q<=qt<1, dL=0 gives positive mixture cp,cv,R. Includes q=0 and q=qt; qt=1 and general variable-L positivity are outside this result.

- [`EnincaVortex.CaloricPhase.constant_positive_witness`](../lean/EnincaVortex/CaloricPhase.lean#L157)

Constant L0>0 family with ca>Ra>0,c>Rv>0,rho,T>0,0<=q<=qt<1: HasDerivAt constant L 0 T, cp>0,cv>0,p>0, deriv_q h_lit=0, deriv_q h_mix=-L0, residual=L0 and derivative inequality. Abstract parameters, no calibrated water or solver claim.

- [`EnincaVortex.CaloricPhase.zero_temperature_residual`](../lean/EnincaVortex/CaloricPhase.lean#L182)

At T=0 the algebraic phase residual equals L, without division by T. This regular polynomial extension is outside the physical T>0 domain; no thermodynamic zero-temperature claim.

- [`EnincaVortex.CaloricPhase.constant_interior_witness`](../lean/EnincaVortex/CaloricPhase.lean#L188)

Explicit interior witness qt=1/2,q=1/4,ca=c=2,cva=cvv=1,T=1,L=1: positive cp,cv,R and phase derivatives 0 and -1. Rational abstract witness, not experimental data.

## CaloricTemperature

[Source intégrale](../lean/EnincaVortex/CaloricTemperature.lean) · [Lecture Markdown](../lean/EnincaVortex/CaloricTemperature.md)

- [`EnincaVortex.CaloricTemperature.capacity_reduction`](../lean/EnincaVortex/CaloricTemperature.lean#L25)

Reuses literal_reduction to express C(T)=B+q*(cpv-cvv-deriv L T), B=(1-qt)*cva+qt*cvv; C defined by cvLiteral, never by deriv energy. Real parameters; no regularity needed for this expression identity.

- [`EnincaVortex.CaloricTemperature.capacity_hasDerivAt`](../lean/EnincaVortex/CaloricTemperature.lean#L30)

Given HasDerivAt (deriv L) ddL T, computes HasDerivAt C (-q*ddL) T. Constant capacities, q,qt. This local lemma alone does not establish differentiability of L; C2 wrapper supplies it for physical interpretation.

- [`EnincaVortex.CaloricTemperature.energy_hasDerivAt`](../lean/EnincaVortex/CaloricTemperature.lean#L42)

Given HasDerivAt (deriv L) ddL T, product rule proves HasDerivAt (C(T)*T) (C(T)-q*T*ddL) T. No compatibility hypothesis, no division, all real parameters.

- [`EnincaVortex.CaloricTemperature.temperature_residual`](../lean/EnincaVortex/CaloricTemperature.lean#L52)

Given HasDerivAt (deriv L) ddL T, actual deriv energy T minus C(T) is -q*T*deriv(deriv L) T. C2 wrapper supplies the actual L derivative. Fixed composition and volume sub-contract; no energy evolution.

- [`EnincaVortex.CaloricTemperature.compatibility_iff`](../lean/EnincaVortex/CaloricTemperature.lean#L59)

With the same actual second-derivative hypothesis, deriv energy=C iff q=0 or T=0 or deriv(deriv L) T=0. All real parameters, including vanishing capacities and boundary fractions.

- [`EnincaVortex.CaloricTemperature.compatibility_iff_of_pos`](../lean/EnincaVortex/CaloricTemperature.lean#L66)

With q>0,T>0 and HasDerivAt (deriv L) ddL T, compatibility iff Lsecond(T)=0. No classification of all laws on an interval, no physical causality.

- [`EnincaVortex.CaloricTemperature.c2_interval_test`](../lean/EnincaVortex/CaloricTemperature.lean#L74)

ContDiffOn R 2 L (Ioo a b), T in Ioo a b: derives HasDerivAt L (deriv L T) T, actual HasDerivAt energy (C-q*T*Lsecond) T, and residual -q*T*Lsecond. No assumed compatibility; constant capacities and composition.

- [`EnincaVortex.CaloricTemperature.c2_interval_compatibility`](../lean/EnincaVortex/CaloricTemperature.lean#L90)

Under C2 on an open interval containing T and q>0,T>0, deriv energy=C iff deriv(deriv L) T=0. Specific volume fixed in the stated temperature-only constitutive contract.

- [`EnincaVortex.CaloricTemperature.zero_liquid_compatibility`](../lean/EnincaVortex/CaloricTemperature.lean#L100)

q=0 gives HasDerivAt energy C without any regularity of L because the coefficient no longer depends on L. qt may be zero (dry) or positive (vapour); no vortex existence claim.

- [`EnincaVortex.CaloricTemperature.zero_temperature_compatibility`](../lean/EnincaVortex/CaloricTemperature.lean#L111)

At T=0 and HasDerivAt (deriv L) ddL 0, actual derivative equals C. Regular real extension outside adopted physical T>0, no thermodynamic zero-temperature inference.

- [`EnincaVortex.CaloricTemperature.all_liquid_capacity`](../lean/EnincaVortex/CaloricTemperature.lean#L117)

At q=qt, C=(1-qt)cva+qt*(cpv-Lprime). All water liquid; dry gas remains if qt<1. General residual specializes to -qt*T*Lsecond; boundary is not automatic compatibility.

- [`EnincaVortex.CaloricTemperature.all_water_capacity`](../lean/EnincaVortex/CaloricTemperature.lean#L122)

At qt=1, C=(1-q)cvv+q*(cpv-Lprime). No dry air. q=1 is an algebraic extension outside the nonzero-gas-volume approximation. General residual still applies.

- [`EnincaVortex.CaloricTemperature.zero_capacities`](../lean/EnincaVortex/CaloricTemperature.lean#L127)

If cva=cvv=cpv=0, C=-q*deriv L and energy=-q*deriv L*T. No positivity or division by C; general derivative and nullity criterion still apply under regularity.

- [`EnincaVortex.CaloricTemperature.zero_capacity_derivative`](../lean/EnincaVortex/CaloricTemperature.lean#L132)

Under HasDerivAt (deriv L) ddL T and pointwise C(T)=0, HasDerivAt energy (-q*T*ddL) T. A zero effective capacity alone does not give a zero derivative; no inversion to obtain temperature evolution.

- [`EnincaVortex.CaloricTemperature.quadratic_smooth`](../lean/EnincaVortex/CaloricTemperature.lean#L139)

L(T)=1+T*T is ContDiff R 2 on all R, hence meets the open-interval regularity contract. Abstract polynomial witness, not calibrated latent heat.

- [`EnincaVortex.CaloricTemperature.quadratic_deriv`](../lean/EnincaVortex/CaloricTemperature.lean#L142)

Computes HasDerivAt quadraticLatent (2*T) T for all real T by scalar product rule; auxiliary audited separately.

- [`EnincaVortex.CaloricTemperature.quadratic_second`](../lean/EnincaVortex/CaloricTemperature.lean#L148)

Computes HasDerivAt (deriv quadraticLatent) 2 T for all real T, using the proved first derivative; auxiliary audited separately.

- [`EnincaVortex.CaloricTemperature.quadratic_nonaffine`](../lean/EnincaVortex/CaloricTemperature.lean#L155)

No real a,b represent quadraticLatent(T)=a+b*T for every real T, proved by values 0,1,-1. Non-affine synthetic witness, not a physical law identification.

- [`EnincaVortex.CaloricTemperature.quadratic_positive_witness`](../lean/EnincaVortex/CaloricTemperature.lean#L165)

For 1/2<T<3/2, L=1+T^2, qt=1/2,q=1/4,cpa=3,cpv=4,cva=cvv=2: L,cp,C,cpv-Lprime,R all positive, actual residual=-T/2, compatibility fails. Gas capacities are fixed positive constants. No empirical or solver claim.

- [`EnincaVortex.CaloricTemperature.affine_derivatives`](../lean/EnincaVortex/CaloricTemperature.lean#L193)

For L=L0+ell*T, actual first derivative ell and actual derivative of deriv L equal to zero; all real parameters. Auxiliary for comparing two caloric tests.

- [`EnincaVortex.CaloricTemperature.affine_test_separation`](../lean/EnincaVortex/CaloricTemperature.lean#L206)

For affine L with L0!=0, actual HasDerivAt energy C proves temperature compatibility; reuses CaloricPhase.phase_residual to prove phase residual L0 and failure of phase compatibility. A passing temperature test alone is insufficient.

## IsochoricEquivalence

[Source intégrale](../lean/EnincaVortex/IsochoricEquivalence.lean) · [Lecture Markdown](../lean/EnincaVortex/IsochoricEquivalence.md)

- [`EnincaVortex.IsochoricEquivalence.energy_from_mixture`](../lean/EnincaVortex/IsochoricEquivalence.lean#L24)

Exact identification of fixed-reference energy with hMixture-R*T. Constant weighted reference b=(1-qt)*ba+qt*bv; no assumption about the published solver.

- [`EnincaVortex.IsochoricEquivalence.physical_coefficients_positive`](../lean/EnincaVortex/IsochoricEquivalence.lean#L32)

For ca>Ra>0,c>Rv>0,0<=q<=qt<1, both C and R are positive; reuses CaloricPhase.constant_capacities_positive at constant L. No invariant-domain dynamics.

- [`EnincaVortex.IsochoricEquivalence.energy_hasDerivAt`](../lean/EnincaVortex/IsochoricEquivalence.lean#L50)

Actual temporal derivative of e(q(t),T(t)) for differentiable real q,T, all coefficients and b constant. C*theta+(Rv*T-L)*sigma; no balance assumed.

- [`EnincaVortex.IsochoricEquivalence.energy_temperature_iff`](../lean/EnincaVortex/IsochoricEquivalence.lean#L60)

Equivalence of HasDerivAt energy (-chi*L*sigma) with I2 given actual q and T derivatives. Valid without C!=0; no energy or temperature equation presumed in deriving the equivalence.

- [`EnincaVortex.IsochoricEquivalence.pressure_hasDerivAt`](../lean/EnincaVortex/IsochoricEquivalence.lean#L73)

Actual pressure derivative from p=rho*(R0-Rv*q)*T, with constant density and differentiable q,T. No constant-pressure constraint.

- [`EnincaVortex.IsochoricEquivalence.pressure_rate_from_energy`](../lean/EnincaVortex/IsochoricEquivalence.lean#L82)

Energy balance implies undivided C*pprime=rho*(R*(1-chi)*L-Rv*T*(B+R0))*sigma. All real coefficients, no inversion and no spatial gradient.

- [`EnincaVortex.IsochoricEquivalence.rates_from_energy`](../lean/EnincaVortex/IsochoricEquivalence.lean#L98)

Explicit temperature and pressure rates from energy balance only under C!=0. No claim about totalized inverse at zero or fluid existence.

- [`EnincaVortex.IsochoricEquivalence.zero_capacity_compatibility`](../lean/EnincaVortex/IsochoricEquivalence.lean#L133)

At C=0, energy balance is equivalent to ((1-chi)*L-Rv*T)*sigma=0; no division, unique temperature rate or divergence is inferred.

- [`EnincaVortex.IsochoricEquivalence.no_conversion_rates`](../lean/EnincaVortex/IsochoricEquivalence.lean#L142)

With sigma=0, zero energy derivative and C!=0, temperature and pressure derivatives vanish. Applies to dry/vapour-only cell, not to existence of an ingestion vortex.

- [`EnincaVortex.IsochoricEquivalence.compensated_rates_negative`](../lean/EnincaVortex/IsochoricEquivalence.lean#L152)

For compensated chi=1 and rho,Rv,T,sigma,C,R>0, temperature and pressure derivatives are negative at the point. Artificial heat extraction, no empirical or velocity claim.

- [`EnincaVortex.IsochoricEquivalence.heating_pressure_decrease_witness`](../lean/EnincaVortex/IsochoricEquivalence.lean#L170)

Exact affine tangent paths at one admissible synthetic state: qprime=1/8,Tprime=72/169,eprime=0,pprime=-32/169. Energy balance at one point only, not an interval solution; no numerical simulation.

- [`EnincaVortex.IsochoricEquivalence.positive_rates_iff`](../lean/EnincaVortex/IsochoricEquivalence.lean#L116)

For actual q,T derivatives and the fixed-reference energy balance, C>0,rho>0,sigma>0 give distinct necessary and sufficient criteria for positive temperature and pressure rates. No interval solution, density response, spatial pressure gradient or velocity conclusion.

## IsochoricOracle

[Source intégrale](../lean/EnincaVortex/IsochoricOracle.lean) · [Lecture Markdown](../lean/EnincaVortex/IsochoricOracle.md)

- [`EnincaVortex.IsochoricOracle.phase_hasDerivAt`](../lean/EnincaVortex/IsochoricOracle.lean#L26)

qstar has actual real derivative sigma; constant real q0 and sigma.

- [`EnincaVortex.IsochoricOracle.integratedEnergy_hasDerivAt`](../lean/EnincaVortex/IsochoricOracle.lean#L30)

estar has actual real derivative -chi*L*sigma; constant real coefficients.

- [`EnincaVortex.IsochoricOracle.energy_reconstruction`](../lean/EnincaVortex/IsochoricOracle.lean#L35)

Reconstructed fixed-reference energy equals estar when C(qstar)!=0; no physical validation.

- [`EnincaVortex.IsochoricOracle.temperature_initial`](../lean/EnincaVortex/IsochoricOracle.lean#L42)

Tstar(0)=T0 when e0=C(q0)*T0-L*q0 and C(q0)!=0; initial compatibility is explicit.

- [`EnincaVortex.IsochoricOracle.temperature_hasDerivAt`](../lean/EnincaVortex/IsochoricOracle.lean#L52)

Actual derivative of I3 equals (((1-chi)*L-Rv*Tstar)*sigma)/C(qstar) at C(qstar)!=0.

- [`EnincaVortex.IsochoricOracle.oracle_energy_balance`](../lean/EnincaVortex/IsochoricOracle.lean#L67)

Actual time derivative of the reconstructed energy is -chi*L*sigma at C(qstar)!=0, via the proved differential equivalence.

- [`EnincaVortex.IsochoricOracle.affine_of_constant_derivative`](../lean/EnincaVortex/IsochoricOracle.lean#L77)

Public mean-value auxiliary: real f with derivative v on a convex set containing 0,t satisfies f(t)=f(0)+v*t; derivative assumptions include endpoints.

- [`EnincaVortex.IsochoricOracle.solution_unique_on_interval`](../lean/EnincaVortex/IsochoricOracle.lean#L91)

On [0,H], H>=0, actual q and energy derivatives plus their initial data imply q=qstar,T=Tstar if C(qstar)!=0 throughout. No integrated formula assumed; full derivatives at endpoints required.

- [`EnincaVortex.IsochoricOracle.no_conversion`](../lean/EnincaVortex/IsochoricOracle.lean#L116)

When sigma=0 the quotient defining Tstar is constant, including Lean totalized zero-capacity values; physical reconstruction separately requires C!=0.

- [`EnincaVortex.IsochoricOracle.zero_capacity_reconstruction`](../lean/EnincaVortex/IsochoricOracle.lean#L121)

When C(q)=0 the algebraic energy relation is equivalent to e=-L*q, independent of T; no divergence or regular continuation proved.

- [`EnincaVortex.IsochoricOracle.synthetic_bounds`](../lean/EnincaVortex/IsochoricOracle.lean#L127)

Synthetic C/D only, chi=0 or 1 and t in [0,1]: 0<=qstar<=1/8, 3<=C<=13/4, 1<=R<=5/4, 1<=Tstar<=3.

- [`EnincaVortex.IsochoricOracle.synthetic_endpoints`](../lean/EnincaVortex/IsochoricOracle.lean#L147)

Synthetic C/D exact initial temperatures and terminal q,T,e,p from I3 and the diagnostic equation of state; no simulation.

- [`EnincaVortex.IsochoricOracle.synthetic_solution`](../lean/EnincaVortex/IsochoricOracle.lean#L162)

Synthetic C/D actual phase, temperature and reconstructed-energy derivatives throughout [0,1]; capacity nonvanishing derived from bounds, not assumed.

## DryAdmission

[Source intégrale](../lean/EnincaVortex/DryAdmission.lean) · [Lecture Markdown](../lean/EnincaVortex/DryAdmission.md)

- [`EnincaVortex.DryAdmission.transverse_acceleration`](../lean/EnincaVortex/DryAdmission.lean#L22)

Exact y component of convective acceleration of the Cartesian affine field; all real parameters; affine derivatives proved, no differential equation assumed.

- [`EnincaVortex.DryAdmission.stationary_swirl_obstruction`](../lean/EnincaVortex/DryAdmission.lean#L32)

Conditional algebraic obstruction b=0 under rho>0,a>0,r>0 and the stated scalar momentum cancellation; the latter is not derived from the full PDE.

- [`EnincaVortex.DryAdmission.no_slip_obstruction`](../lean/EnincaVortex/DryAdmission.lean#L39)

Pointwise affine no-slip trace obstruction: r>0 and the two zero tangential traces imply a=b=0. Positivity of a is not a theorem premise.

- [`EnincaVortex.DryAdmission.exact_rotating_failure`](../lean/EnincaVortex/DryAdmission.lean#L47)

Exact nonzero transverse acceleration -2 for the fixed affine test; with rho=1 it violates the proposed zero transverse balance.

- [`EnincaVortex.DryAdmission.zero_swirl_transverse_witness`](../lean/EnincaVortex/DryAdmission.lean#L51)

Zero-swirl witness of the scalar transverse cancellation only; no positivity assumptions, no full pressure or boundary certificate.

## DryPressureCompatibility

[Source intégrale](../lean/EnincaVortex/DryPressureCompatibility.lean) · [Lecture Markdown](../lean/EnincaVortex/DryPressureCompatibility.md)

- [`EnincaVortex.DryPressureCompatibility.ground_noSlip`](../lean/EnincaVortex/DryPressureCompatibility.lean#L29)

Ground trace only; no mass or momentum balance.

- [`EnincaVortex.DryPressureCompatibility.velocity_derivatives`](../lean/EnincaVortex/DryPressureCompatibility.lean#L33)

Seven actual coordinate derivative identities; not full Navier-Stokes.

- [`EnincaVortex.DryPressureCompatibility.mechanical_terms`](../lean/EnincaVortex/DryPressureCompatibility.lean#L54)

Divergence zero, two advective components, two Laplacians and axial vorticity only; no general density continuity, full momentum balance or integrated flux theorem.

- [`EnincaVortex.DryPressureCompatibility.affine_derivative_increment`](../lean/EnincaVortex/DryPressureCompatibility.lean#L81)

Mean-value argument on [0,1]; no fluid hypothesis or integral assumed.

- [`EnincaVortex.DryPressureCompatibility.rectangle_pressure_compatibility`](../lean/EnincaVortex/DryPressureCompatibility.lean#L100)

Necessary compatibility from four edge increments; no C2 or equality of mixed partials assumed; no sufficiency claim.

- [`EnincaVortex.DryPressureCompatibility.admission_pressure_obstruction`](../lean/EnincaVortex/DryPressureCompatibility.lean#L116)

Restricted polynomial family only; stationary constant-density constant-viscosity force-free horizontal mechanical specialization. No general EV-E001/002 certification or nonexistence of dry vortices.

- [`EnincaVortex.DryPressureCompatibility.kinematic_witness`](../lean/EnincaVortex/DryPressureCompatibility.lean#L141)

Pointwise trace, axial velocity and axial vorticity only; incompatible with force-free stationary pressure when rho != 0, not a solution.

- [`EnincaVortex.DryPressureCompatibility.boundary_flux_density`](../lean/EnincaVortex/DryPressureCompatibility.lean#L148)

Radial numerator and top axial velocity only. On r=2 the first quantity is twice the outward normal velocity; no surface integral or total flux balance proved.

- [`EnincaVortex.DryPressureCompatibility.vertical_terms`](../lean/EnincaVortex/DryPressureCompatibility.lean#L155)

Actual vertical advection and Laplacian; not a pressure equation by themselves.

- [`EnincaVortex.DryPressureCompatibility.noSwirl_pressure_solution`](../lean/EnincaVortex/DryPressureCompatibility.lean#L174)

Three stationary mechanical component identities. Does not itself prove continuity, fluxes, boundaries, constitutive stress divergence, global regularity, energy closure or dry swirling existence; b=0 changes the swirl boundary data.

## AnnularAdmission

[Source intégrale](../lean/EnincaVortex/AnnularAdmission.lean) · [Lecture Markdown](../lean/EnincaVortex/AnnularAdmission.md)

- [`EnincaVortex.AnnularAdmission.rational_derivatives`](../lean/EnincaVortex/AnnularAdmission.lean#L29)

HasDerivAt of the two coordinate slices of (A*x+B*y)/(x^2+y^2); denominator nonzero. No fluid conclusion.

- [`EnincaVortex.AnnularAdmission.pressure_derivatives`](../lean/EnincaVortex/AnnularAdmission.lean#L42)

Two actual coordinate derivatives of the explicit scalar pressure. No momentum equation by itself.

- [`EnincaVortex.AnnularAdmission.planar_euler`](../lean/EnincaVortex/AnnularAdmission.lean#L63)

Zero horizontal divergence, both stationary Euler momentum components, and zero local axial curl for the explicit field. Not general EV-E001/002.

- [`EnincaVortex.AnnularAdmission.radial_and_tangential_traces`](../lean/EnincaVortex/AnnularAdmission.lean#L78)

Pointwise radial and tangential numerators -c,k. Not integrated surface fluxes.

- [`EnincaVortex.AnnularAdmission.vertical_and_wall`](../lean/EnincaVortex/AnnularAdmission.lean#L84)

Zero z derivatives of p,ux,uy and scalar equality 0=-dz p. uz=0 is the model definition, not an exported vector wall-trace theorem.

- [`EnincaVortex.AnnularAdmission.circle_integrand`](../lean/EnincaVortex/AnnularAdmission.lean#L98)

Actual derivatives of r*cos(t),r*sin(t) give u(gamma).gamma prime=k.

- [`EnincaVortex.AnnularAdmission.circulation_eq`](../lean/EnincaVortex/AnnularAdmission.lean#L114)

Actual interval integral along the parametrized circle equals 2*pi*k.

- [`EnincaVortex.AnnularAdmission.circulation_nonzero`](../lean/EnincaVortex/AnnularAdmission.lean#L120)

Nonzero circulation for k!=0; no volume vorticity or generation from rest.

- [`EnincaVortex.AnnularAdmission.annular_witness`](../lean/EnincaVortex/AnnularAdmission.lean#L127)

Existence of one planar velocity-pressure triple satisfying local mass and two momentum equations, both cylindrical traces, and a nonzero circulation strictly inside a nonempty annulus. No joint C1, full 3D boundary problem or no-slip ground result.

- [`EnincaVortex.AnnularAdmission.fields_smooth`](../lean/EnincaVortex/AnnularAdmission.lean#L177)

Joint ContDiffAt real infinity of the two horizontal velocity components, zero vertical component and pressure at each Cartesian point off the axis.

- [`EnincaVortex.AnnularAdmission.spatial_euler`](../lean/EnincaVortex/AnnularAdmission.lean#L189)

Three-dimensional divergence and all three stationary force-free Euler momentum components, defined by actual coordinate derivatives, for the explicit fields.

- [`EnincaVortex.AnnularAdmission.cylindrical_certificate`](../lean/EnincaVortex/AnnularAdmission.lean#L197)

Same named fields satisfy joint smoothness and four local equations on the closed annular cylinder, both impermeable horizontal walls, both cylindrical traces, a nonzero circulation on an interior circle, and inward/outward suction signs.

## LatentMechanical

[Source intégrale](../lean/EnincaVortex/LatentMechanical.lean) · [Lecture Markdown](../lean/EnincaVortex/LatentMechanical.md)

- [`EnincaVortex.LatentMechanical.position_derivatives`](../lean/EnincaVortex/LatentMechanical.lean#L29)

X_t=u et X_a=1 pour les champs construits.

- [`EnincaVortex.LatentMechanical.velocity_derivative`](../lean/EnincaVortex/LatentMechanical.lean#L39)

Dérivée effective de u : -(1-chi)*b*t ; aucun signe supposé.

- [`EnincaVortex.LatentMechanical.thermodynamic_derivatives`](../lean/EnincaVortex/LatentMechanical.lean#L46)

q_t=s, T_t=(1-chi)*s et p_a=(1-chi)*b*t dérivés des champs.

- [`EnincaVortex.LatentMechanical.mechanical_energy_system`](../lean/EnincaVortex/LatentMechanical.lean#L60)

Même famille mobile : carte unitaire, gradient de vitesse nul, phase, quantité de mouvement et énergie avec puits explicite.

- [`EnincaVortex.LatentMechanical.common_initial_data`](../lean/EnincaVortex/LatentMechanical.lean#L82)

X=a, u=1, q=1/4, T=p=1 à t=0 pour tout chi,b.

- [`EnincaVortex.LatentMechanical.boundary_flux`](../lean/EnincaVortex/LatentMechanical.lean#L87)

Longueur 2 et flux net 2*(1-chi)*b*t*u ; traces dérivées, non imposées égales.

- [`EnincaVortex.LatentMechanical.admissible_bounds`](../lean/EnincaVortex/LatentMechanical.lean#L93)

Bornes de s,q,T,u sur le rectangle pour chi=0 ou 1 et -1/8<=b<=1/8.

- [`EnincaVortex.LatentMechanical.opposite_speed_responses`](../lean/EnincaVortex/LatentMechanical.lean#L122)

Modules C/D à t=1 : atténuation pour b=1/8, amplification pour b=-1/8. Ne prouve pas une comparaison tangentielle.

- [`EnincaVortex.LatentMechanical.uniform_conversion_no_speed_effect`](../lean/EnincaVortex/LatentMechanical.lean#L129)

Pour b=0, s=1/4 et u=1 ; témoin mobile, pas cellule immobile.

- [`EnincaVortex.LatentMechanical.affine_integral`](../lean/EnincaVortex/LatentMechanical.lean#L135)

Intégrale effective de A+B*a sur [-1,1] égale à 2*A ; auxiliaire de flux et énergie.

- [`EnincaVortex.LatentMechanical.total_phase_rate`](../lean/EnincaVortex/LatentMechanical.lean#L151)

Intégrale de s sur [-1,1] égale à 1/2 pour tout b.

- [`EnincaVortex.LatentMechanical.total_energy_formula`](../lean/EnincaVortex/LatentMechanical.lean#L159)

Intégrale de E égale à 3/2-chi*t/2+u².

- [`EnincaVortex.LatentMechanical.integrated_energy_balance`](../lean/EnincaVortex/LatentMechanical.lean#L170)

Dérivée de l’énergie intégrée égale au flux entrant moins le flux sortant et chi fois le taux total de conversion.

## LatentRotating

[Source intégrale](../lean/EnincaVortex/LatentRotating.lean) · [Lecture Markdown](../lean/EnincaVortex/LatentRotating.md)

- [`EnincaVortex.LatentRotating.radius_domain`](../lean/EnincaVortex/LatentRotating.lean#L32)

Positive radius and exact square on a>0,t>=0; no axis limit.

- [`EnincaVortex.LatentRotating.radius_derivatives`](../lean/EnincaVortex/LatentRotating.lean#L37)

Actual temporal and material radial derivatives, without assuming motion equations.

- [`EnincaVortex.LatentRotating.velocity_derivatives`](../lean/EnincaVortex/LatentRotating.lean#L47)

Dérivées temporelles matérielles des composantes radiale et azimutale de la vitesse à étiquette fixée

- [`EnincaVortex.LatentRotating.temperature_derivatives`](../lean/EnincaVortex/LatentRotating.lean#L64)

Actual temperature time derivative equals prescribed phase rate; material gradient is calculated.

- [`EnincaVortex.LatentRotating.coupled_D`](../lean/EnincaVortex/LatentRotating.lean#L84)

Same D witness satisfies radial motion, Jacobian, radial and azimuthal momentum, angular momentum, phase and local total energy with pressure flux.

- [`EnincaVortex.LatentRotating.coupled_C`](../lean/EnincaVortex/LatentRotating.lean#L122)

Constant radius and tangential speed have zero time derivative. Radial pressure balance and energy loss at the shared conversion rate hold for a>0, t>=0. Positivity of 1/a is separate.

- [`EnincaVortex.LatentRotating.common_initial_data`](../lean/EnincaVortex/LatentRotating.lean#L139)

C and D have common initial radius, radial/tangential velocity, temperature/pressure and phase.

- [`EnincaVortex.LatentRotating.strict_material_speed_comparison`](../lean/EnincaVortex/LatentRotating.lean#L145)

For a>0,t>0 the D radius is larger and its absolute tangential material speed is strictly smaller than C, without assuming that ordering.

- [`EnincaVortex.LatentRotating.material_rotation_and_species`](../lean/EnincaVortex/LatentRotating.lean#L157)

Actual zero derivative of angular momentum, vapour source opposite to condensate source, normalized species.

- [`EnincaVortex.LatentRotating.material_boundary_accounting`](../lean/EnincaVortex/LatentRotating.lean#L172)

Exact pressure flux, vanishing radial mass-flux derivative, constant material annular area and both boundary velocities.

- [`EnincaVortex.LatentRotating.bounded_thermodynamic_domain`](../lean/EnincaVortex/LatentRotating.lean#L195)

On 1<=a<=2,0<=t<=1/32: strictly positive conversion, 1/4<=q<=1/2, and both temperatures at least 3/2.

## LatentIntegral

[Source intégrale](../lean/EnincaVortex/LatentIntegral.lean) · [Lecture Markdown](../lean/EnincaVortex/LatentIntegral.md)

- [`EnincaVortex.LatentRotating.annular_transport`](../lean/EnincaVortex/LatentIntegral.lean#L20)

Transport sur [0,1/32] × [1,2] par Fubini et calcul intégral pour une densité continue en étiquette, de dérivée temporelle conjointement continue. Variation, dérivée relative et intégrabilité du taux intégré.

- [`EnincaVortex.LatentRotating.weighted_continuity`](../lean/EnincaVortex/LatentIntegral.lean#L83)

Continuité conjointe des deux taux pondérés et continuité en étiquette des deux densités énergétiques sur le rectangle de P2.

- [`EnincaVortex.LatentRotating.weighted_local`](../lean/EnincaVortex/LatentIntegral.lean#L130)

Dérivées temporelles de a E_D et a E_C et dérivée en étiquette de −F_D sur le rectangle de P2.

- [`EnincaVortex.LatentRotating.integrated_rates`](../lean/EnincaVortex/LatentIntegral.lean#L157)

Intégrales des taux pondérés en étiquette, orientation des flux de D et retrait de C. Intégrabilité des énergies et du retrait pondérés.

- [`EnincaVortex.LatentRotating.annular_measure`](../lean/EnincaVortex/LatentIntegral.lean#L190)

Jacobien radial des deux expériences, flux de pression nul de C et bornes thermodynamiques de P2 sur le rectangle.

- [`EnincaVortex.LatentRotating.initial_integral`](../lean/EnincaVortex/LatentIntegral.lean#L202)

Égalité des énergies intégrées et puissance nette de pression nulle pour D à t = 0.

- [`EnincaVortex.LatentRotating.annular_balance`](../lean/EnincaVortex/LatentIntegral.lean#L211)

Bilans pondérés de C et D par unité d’angle et de hauteur, dérivées relatives, intégrabilité temporelle et écart exact depuis l’état initial commun sur [0,1/32].

## CoreAdmission

[Source intégrale](../lean/EnincaVortex/CoreAdmission.lean) · [Lecture Markdown](../lean/EnincaVortex/CoreAdmission.md)

- [`EnincaVortex.CoreAdmission.den_pos`](../lean/EnincaVortex/CoreAdmission.lean#L35)

Dénominateur strictement positif. d₀>0, s≥0.

- [`EnincaVortex.CoreAdmission.smooth_fields`](../lean/EnincaVortex/CoreAdmission.lean#L42)

Régularité jointe de U,V,W,P au point (t,x,y,z), axe inclus. d₀>0.

- [`EnincaVortex.CoreAdmission.pressure_formula`](../lean/EnincaVortex/CoreAdmission.lean#L59)

Égalité entre la pression codée avec KB/2 et la forme de B1. Identité réelle avec inverse totalisé. Interprétation classique pour D≠0.

- [`EnincaVortex.CoreAdmission.width_deriv`](../lean/EnincaVortex/CoreAdmission.lean#L66)

Dérivée temporelle effective de d. a,d₀,t réels.

- [`EnincaVortex.CoreAdmission.profile_deriv`](../lean/EnincaVortex/CoreAdmission.lean#L71)

Dérivées effectives de B en t et s. d₀>0, s≥0.

- [`EnincaVortex.CoreAdmission.transport`](../lean/EnincaVortex/CoreAdmission.lean#L82)

Équation de transport de B exprimée avec deriv. d₀>0, s≥0.

- [`EnincaVortex.CoreAdmission.planar_deriv`](../lean/EnincaVortex/CoreAdmission.lean#L91)

Dérivées de B(t,x²+y²) en x et y. d₀>0.

- [`EnincaVortex.CoreAdmission.velocity_deriv`](../lean/EnincaVortex/CoreAdmission.lean#L101)

Douze dérivées des trois composantes de vitesse en t,x,y,z. d₀>0.

- [`EnincaVortex.CoreAdmission.pressure_deriv`](../lean/EnincaVortex/CoreAdmission.lean#L135)

Trois composantes du gradient spatial de P. d₀>0.

- [`EnincaVortex.CoreAdmission.euler`](../lean/EnincaVortex/CoreAdmission.lean#L164)

Divergence nulle et trois composantes de la quantité de mouvement instationnaire. d₀>0. Identités pour ρ constant réel, interprétation physique pour ρ>0.

- [`EnincaVortex.CoreAdmission.curl_formula`](../lean/EnincaVortex/CoreAdmission.lean#L177)

Composante axiale du rotationnel calculée par dérivation. d₀>0, K quelconque.

- [`EnincaVortex.CoreAdmission.axis_rotation`](../lean/EnincaVortex/CoreAdmission.lean#L186)

Sur l’axe, U=V=0 et vorticité axiale égale à 2K/d et non nulle. d₀>0, K≠0.

- [`EnincaVortex.CoreAdmission.side_trace`](../lean/EnincaVortex/CoreAdmission.lean#L203)

Composantes radiale et tangentielle au côté, sans conclusion de signe isolée. R>0, x²+y²=R². Quotients classiques pour D≠0.

- [`EnincaVortex.CoreAdmission.initial_data`](../lean/EnincaVortex/CoreAdmission.lean#L225)

Valeurs explicites de la vitesse et de la pression initiales. Identités totalisées à t=0, lecture classique pour s+d₀≠0.

- [`EnincaVortex.CoreAdmission.limits`](../lean/EnincaVortex/CoreAdmission.lean#L231)

K=0 supprime la rotation axiale, a=0 supprime les vitesses normales et d₀=0 annule D sur l’axe. d₀>0 dans les deux premiers tests. Le dernier évalue séparément d(a,0,t).

- [`EnincaVortex.CoreAdmission.cylinder_certificate`](../lean/EnincaVortex/CoreAdmission.lean#L246)

Même témoin sur le cylindre fermé, régularité, Euler, rotation, traces, signes des flux massiques surfaciques et initialisation. a,d₀,ρ,R,H,T>0, K≠0, p₀ réel. Fluide sec incompressible, viscosité et force nulles, sol glissant.

## LatentFixed

[Source intégrale](../lean/EnincaVortex/LatentFixed.lean) · [Lecture Markdown](../lean/EnincaVortex/LatentFixed.md)

- [`EnincaVortex.LatentFixed.kinetics`](../lean/EnincaVortex/LatentFixed.lean#L26)

Solution explicite de la cinétique et valeur initiale, κ et t réels.

- [`EnincaVortex.LatentFixed.fractions`](../lean/EnincaVortex/LatentFixed.lean#L36)

Bornes du liquide et de la vapeur, somme des fractions, signe du taux pour κ > 0 et écart à la valeur initiale pour κ,t > 0. κ,t ≥ 0.

- [`EnincaVortex.LatentFixed.initial`](../lean/EnincaVortex/LatentFixed.lean#L49)

Données initiales du témoin et égalités de température, pression et énergie pour tout κ,a.

- [`EnincaVortex.LatentFixed.thermal_domain`](../lean/EnincaVortex/LatentFixed.lean#L55)

Températures ≥ 3/2 et différence de pression pour κ ≥ 0 sur J × A.

- [`EnincaVortex.LatentFixed.walls`](../lean/EnincaVortex/LatentFixed.lean#L62)

Positions, vitesses normales et flux aux deux parois, différence de pression. Témoin pour tout κ,t.

- [`EnincaVortex.LatentFixed.profile`](../lean/EnincaVortex/LatentFixed.lean#L74)

Profil du témoin sur A pour tout t, dérivabilité, rayon positif, paroi intérieure, jacobien et moment.

- [`EnincaVortex.LatentFixed.motion`](../lean/EnincaVortex/LatentFixed.lean#L81)

Dérivées scalaires, conservation du moment, gradient de pression, accélérations cylindriques −a et 0, vorticité axiale 2. a > 0, b,κ,t réels.

- [`EnincaVortex.LatentFixed.square_offset`](../lean/EnincaVortex/LatentFixed.lean#L121)

R dérivable sur A et R R′ = a. La différence R² − a² est constante sur A, sans condition de bord.

- [`EnincaVortex.LatentFixed.rigid`](../lean/EnincaVortex/LatentFixed.lean#L138)

Un profil positif dérivable avec R R′ = a, R(1) = 1 et RV = a² donne R = V = a sur A.

- [`EnincaVortex.LatentFixed.pair_rigidity`](../lean/EnincaVortex/LatentFixed.lean#L149)

Deux profils satisfaisant Profile sur A ont les mêmes rayons et vitesses tangentielles absolues à étiquette commune.

- [`EnincaVortex.LatentFixed.local_balance`](../lean/EnincaVortex/LatentFixed.lean#L156)

Flux nul et dérivée spatiale nulle du témoin, dérivées temporelles de T et E, écart local. Identité algébrique pour paramètres réels, interprétation seulement sur A.

- [`EnincaVortex.LatentFixed.annular_weight`](../lean/EnincaVortex/LatentFixed.lean#L176)

Intégrale de a c sur [1,2] pour c réel constant.

- [`EnincaVortex.LatentFixed.transport`](../lean/EnincaVortex/LatentFixed.lean#L187)

Intégrabilité de a E, dérivée relative et variation de I_b pour b et κ réels, t dans J. Application de EV-L175.

- [`EnincaVortex.LatentFixed.balance`](../lean/EnincaVortex/LatentFixed.lean#L217)

État énergétique initial commun, dérivées relatives, variations et écart des intégrales du témoin. κ réel, t dans J.

- [`EnincaVortex.LatentFixed.degenerate`](../lean/EnincaVortex/LatentFixed.lean#L239)

À κ nul, conversion nulle, mêmes températures et intégrales énergétiques pour t dans J.

- [`EnincaVortex.LatentFixed.solution_profile`](../lean/EnincaVortex/LatentFixed.lean#L266)

Pour toute Solution de S2 avec données et parois P4, intégrer en temps la dérivée de RV pour retrouver Profile sur A à chaque t dans J.

- [`EnincaVortex.LatentFixed.witness`](../lean/EnincaVortex/LatentFixed.lean#L282)

Solution explicite pour b = 0 ou 1 et κ ≥ 0, avec données initiales, parois, équations du mouvement et bilan local sur J × A.

- [`EnincaVortex.LatentFixed.certificate`](../lean/EnincaVortex/LatentFixed.lean#L317)

κ dans [0,1]. Deux solutions explicites, cinétique, rotation, bilans et écarts stricts de pression et énergie si κ,t > 0 pour le témoin. Égalité des vitesses absolues pour toute paire de solutions sur J × A.

## CorePath

[Source intégrale](../lean/EnincaVortex/CorePath.lean) · [Lecture Markdown](../lean/EnincaVortex/CorePath.md)

- [`EnincaVortex.CorePath.terminal`](../lean/EnincaVortex/CorePath.lean#L31)

X(t)=x, Y(t)=y, Z(t)=H. Réels, égalité algébrique avec les opérations totales de Lean.

- [`EnincaVortex.CorePath.radius`](../lean/EnincaVortex/CorePath.lean#L35)

X²+Y²=s exp(2a(t−u)). Réels, égalité algébrique avec les opérations totales de Lean.

- [`EnincaVortex.CorePath.profile`](../lean/EnincaVortex/CorePath.lean#L49)

B(u,S(u))=B(t,s) exp(2a(u−t)). Réels, égalité algébrique avec les opérations totales de Lean.

- [`EnincaVortex.CorePath.angular_rate`](../lean/EnincaVortex/CorePath.lean#L59)

θ′(u)=B(u,S(u)). a>0, s réel. Lecture classique pour d₀>0 et s≥0.

- [`EnincaVortex.CorePath.motion`](../lean/EnincaVortex/CorePath.lean#L68)

Les trois dérivées cartésiennes vérifient Tracks au temps u. a>0. Lecture classique pour d₀>0.

- [`EnincaVortex.CorePath.zero_final`](../lean/EnincaVortex/CorePath.lean#L209)

F(u)=0 par facteur intégrant. u∈[v,t], F(t)=0, F′=cF sur [v,t], c réel constant.

- [`EnincaVortex.CorePath.norm_rate`](../lean/EnincaVortex/CorePath.lean#L223)

(f²+g²)′=−2a(f²+g²) au point u. Tracks au point u.

- [`EnincaVortex.CorePath.unique_track`](../lean/EnincaVortex/CorePath.lean#L231)

Égalité des trois coordonnées en u. u∈[v,t], deux triplets Tracks sur [v,t], égaux en t.

- [`EnincaVortex.CorePath.unique_from_top`](../lean/EnincaVortex/CorePath.lean#L362)

Identification avec X,Y,Z en u. a>0, u∈[v,t], Tracks sur [v,t], valeur terminale (x,y,H).

- [`EnincaVortex.CorePath.shrink`](../lean/EnincaVortex/CorePath.lean#L90)

S strictement décroissant sur ℝ. a>0, s>0.

- [`EnincaVortex.CorePath.segment`](../lean/EnincaVortex/CorePath.lean#L96)

Appartenance au cylindre, Z>0 et Z=H exp(−2a(t−u)). a,H>0, 0≤v≤u≤t≤T, S(v)≤R².

- [`EnincaVortex.CorePath.initial_iff`](../lean/EnincaVortex/CorePath.lean#L113)

Critère nécessaire et suffisant q≤R² pour le segment initial avec Z>0. a,H>0, 0≤t≤T.

- [`EnincaVortex.CorePath.corner`](../lean/EnincaVortex/CorePath.lean#L125)

τ=0 et S(u)=R² exactement pour u=0. a,R>0, q=R².

- [`EnincaVortex.CorePath.lateral`](../lean/EnincaVortex/CorePath.lean#L137)

q>R² équivaut à s>0, 0<τ≤t, contact unique en τ et S(u)≤R² exactement pour τ≤u. a,R>0 et s≤R².

- [`EnincaVortex.CorePath.rim`](../lean/EnincaVortex/CorePath.lean#L341)

q>R² et τ=t au bord supérieur. a,R,t>0, s=R².

- [`EnincaVortex.CorePath.before_top`](../lean/EnincaVortex/CorePath.lean#L372)

0<Z(u)<H. a,H>0 et u<t.

- [`EnincaVortex.CorePath.moment_formula`](../lean/EnincaVortex/CorePath.lean#L174)

xV−yU=s B(t,s). Réels, égalité algébrique avec les opérations totales de Lean.

- [`EnincaVortex.CorePath.conserved`](../lean/EnincaVortex/CorePath.lean#L179)

Moment cartésien de la courbe au temps u égal au moment terminal. Réels, égalité algébrique avec les opérations totales de Lean.

- [`EnincaVortex.CorePath.origin_value`](../lean/EnincaVortex/CorePath.lean#L189)

Moment terminal égal à qK/(q+d(u)). S(u)=q. Lecture classique pour d₀>0.

- [`EnincaVortex.CorePath.axis`](../lean/EnincaVortex/CorePath.lean#L193)

X=Y=0, moment nul et vorticité axiale non nulle. x=y=0, d₀>0, K≠0.

- [`EnincaVortex.CorePath.off_axis`](../lean/EnincaVortex/CorePath.lean#L200)

S(u)>0 et moment non nul. s>0, d₀>0, K≠0.

- [`EnincaVortex.CorePath.polar_transport`](../lean/EnincaVortex/CorePath.lean#L348)

r=√S>0 et r fois la composante tangentielle est le moment terminal. s>0. Lecture classique pour d₀>0.

- [`EnincaVortex.CorePath.zero_radius`](../lean/EnincaVortex/CorePath.lean#L378)

s=0 si et seulement si x=y=0. x,y réels.

- [`EnincaVortex.CorePath.passage`](../lean/EnincaVortex/CorePath.lean#L274)

Sur [v,t], cylindre, Z>0, Euler, vorticité non nulle, dérivées de trajectoire et conservation. a,d₀,ρ,R,H,T>0, K≠0, 0≤v, t≤T, S(v)≤R². Segment non vide si v≤t.

- [`EnincaVortex.CorePath.provenance`](../lean/EnincaVortex/CorePath.lean#L286)

Classification du disque, données initiales ou entrée latérale, moment à la source et Passage. a,d₀,ρ,R,H,T>0, K≠0, p₀ réel, 0≤t≤T, s=x²+y²≤R². Euler sec incompressible sans viscosité ni force, sol glissant.

</details>
