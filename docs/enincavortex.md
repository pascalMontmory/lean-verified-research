# EnincaVortex

[Accueil](../README.fr.md) · [English overview](../README.md) · [Vérification](../verification/latest.json)

82 théorèmes. Les formules, domaines et hypothèses exacts figurent dans les déclarations Lean liées ci-dessous.

Les descriptions de portée sont des aides de lecture. Le contrôle Lean porte sur le type exact de chaque théorème. Les numéros d’équations renvoient à leur contexte scientifique, sans certifier intégralement les publications sources.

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

## Catalogue exhaustif des preuves

Les formules ci-dessus donnent une lecture mathématique des résultats principaux. Le catalogue conserve les **82 déclarations**, leurs hypothèses exactes, leurs références et leurs limites. Il comprend aussi les lemmes intermédiaires et les contre-exemples. La notation de cette page ne remplace pas le type Lean.

<details>
<summary>Ouvrir les 82 déclarations et leurs sources Lean</summary>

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

</details>
