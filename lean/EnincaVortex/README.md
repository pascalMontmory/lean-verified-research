# EnincaVortex

[Accueil](../../README.fr.md) · [English overview](../../README.md) · [Vérification](../../verification/latest.json)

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
valeur absolue. [Lean : radial_velocity_ratio](RadialComparison.md) ·
[Lean : radial_amplification_iff](RadialComparison.md).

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

[Lean : meridional](BaroclinicGeometry.md) ·
[Lean : angular_momentum_derivative](BaroclinicGeometry.md) ·
[Lean : no_universal_growth](BaroclinicGeometry.md).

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
[Lean : conservative_product](SpeciesBalance.md) ·
[Lean : species_balances_imply_fraction_rates](SpeciesBalance.md).

### Enthalpie et chaleur latente

Posons $h=q_ah_a(T)+q_vh_v(T)+q_ch_l(T)$,
$c_p=q_ah_a'(T)+q_vh_v'(T)+q_ch_l'(T)$ et $L(T)=h_v(T)-h_l(T)$.
Sous les bilans précédents et les hypothèses de différentiabilité :

$$
\rho D_th=\rho c_pD_tT-L(T)m.
$$

[Lean : species_enthalpy_balance](EnthalpyTransport.md).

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
[Lean : total_iff_temperature](TemperatureEquivalence.md) ·
[Lean : temperature_iff_rate](TemperatureEquivalence.md).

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
[Lean : phase_hasDerivAt](CaloricPhase.md) ·
[Lean : phase_compatibility_iff](CaloricPhase.md) ·
[Lean : constant_positive_witness](CaloricPhase.md).

## Lecture complète sans ouvrir les fichiers Lean

**82 déclarations dans 7 modules.** Chaque lien Markdown contient les énoncés et les preuves intégrales, avec la même empreinte que la source contrôlée.

| Module | Déclarations | Lecture Markdown | Source compilée |
| --- | ---: | --- | --- |
| RadialComparison | 19 | [RadialComparison.md](RadialComparison.md) | [RadialComparison.lean](RadialComparison.lean) |
| BaroclinicGeometry | 13 | [BaroclinicGeometry.md](BaroclinicGeometry.md) | [BaroclinicGeometry.lean](BaroclinicGeometry.lean) |
| SpeciesBalance | 16 | [SpeciesBalance.md](SpeciesBalance.md) | [SpeciesBalance.lean](SpeciesBalance.lean) |
| EnthalpyTransport | 5 | [EnthalpyTransport.md](EnthalpyTransport.md) | [EnthalpyTransport.lean](EnthalpyTransport.lean) |
| EnergyEnthalpy | 8 | [EnergyEnthalpy.md](EnergyEnthalpy.md) | [EnergyEnthalpy.lean](EnergyEnthalpy.lean) |
| TemperatureEquivalence | 8 | [TemperatureEquivalence.md](TemperatureEquivalence.md) | [TemperatureEquivalence.lean](TemperatureEquivalence.lean) |
| CaloricPhase | 13 | [CaloricPhase.md](CaloricPhase.md) | [CaloricPhase.lean](CaloricPhase.lean) |
