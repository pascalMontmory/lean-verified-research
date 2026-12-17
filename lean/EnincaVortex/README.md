# EnincaVortex

[Accueil](../../README.fr.md) · [English overview](../../README.md) · [Vérification](../../verification/latest.json)

245 théorèmes. Les formules, domaines et hypothèses exacts figurent dans les déclarations Lean liées ci-dessous.

Les descriptions de portée sont des aides de lecture. Le contrôle Lean porte sur le type exact de chaque théorème. Les numéros d’équations renvoient à leur contexte scientifique, sans certifier intégralement les publications sources.

[Supplément indépendant sur la circulation et la condensation](../../supplements/enincavortex/README.md) · 143 énoncés supplémentaires avec leur propre audit et leurs limites scientifiques.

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

### Température et changement de phase à volume constant

À fraction liquide $q$ fixée, si $L'$ est dérivable au point $T$, le modèle de
[capacité calorifique](CaloricTemperature.md) donne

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
Les [identités de mélange](IsochoricEquivalence.md)
et la [solution de référence](IsochoricOracle.md)
décrivent une cellule sans écoulement spatial.

### Admission sèche et circulation

Deux constructions délimitent les hypothèses utilisables. Le [champ linéaire](DryAdmission.md)
impose $a=b=0$ si les deux composantes horizontales s’annulent au mur en
$(r,0)$ avec $r>0$. Pour le [champ polynomial](DryPressureCompatibility.md)
qui s’annule déjà au sol, les gradients de pression imposés sur le carré
unité à $z=1$ sont incompatibles si $ab\rho\ne0$.

Sur un anneau hors de l’axe, en autorisant le glissement, un autre champ
résout les équations stationnaires d’Euler avec

$$
u_r=-\frac{c}{r},\qquad u_\theta=\frac{k}{r},\qquad
p=p_0-\frac{\rho(c^2+k^2)}{2r^2},\qquad \Gamma=2\pi k.
$$

La circulation est fournie à l’entrée. La [construction annulaire](AnnularAdmission.md)
ne décrit pas sa génération à partir du repos.

### Pourquoi le signe de la réponse mécanique peut changer

Dans le [modèle axial](LatentMechanical.md), la conversion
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

[LatentRotating](LatentRotating.md) · 11 énoncé(s)

[LatentIntegral](LatentIntegral.md) · 7 énoncé(s)

[CoreAdmission](CoreAdmission.md) · 16 énoncé(s)

[LatentFixed](LatentFixed.md) · 18 énoncé(s)

[CorePath](CorePath.md) · 25 énoncé(s)

### Vitesse tangentielle à étiquette matérielle fixée

Dans la [construction en rotation](LatentRotating.md),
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

Sur le même intervalle temporel, le [bilan intégré](LatentIntegral.md)
pondère chaque énergie par la mesure matérielle $a\,da$. Par unité de hauteur et d’angle,

$$
\mathcal E_i(t)=\int_1^2 a E_i(t,a)\,da,\qquad
\mathcal E_D'=F_D(t,1)-F_D(t,2),\qquad
\mathcal E_C'=-\int_1^2 a s(t,a)\,da.
$$

Le travail des pressions aux deux frontières mobiles intervient dans cette comparaison.
Une seconde [construction à parois fixes avec glissement](LatentFixed.md)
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

Le [modèle de cœur](CoreAdmission.md) vérifie les équations
d’Euler dans un cylindre avec glissement au sol. La rotation est fournie au départ
et à l’entrée. Pour une trajectoire dont le rayon au temps $t$ a pour carré $s$,
le [calcul matériel](CorePath.md) donne
$r^2(u)=s\exp(2a(t-u))$. Ces calculs concernent un écoulement sec.

## Lecture complète sans ouvrir les fichiers Lean

**245 déclarations dans 19 modules.** Chaque lien Markdown contient les énoncés et les preuves intégrales, avec la même empreinte que la source contrôlée.

| Module | Déclarations | Lecture Markdown | Source compilée |
| --- | ---: | --- | --- |
| RadialComparison | 19 | [RadialComparison.md](RadialComparison.md) | [RadialComparison.lean](RadialComparison.lean) |
| BaroclinicGeometry | 13 | [BaroclinicGeometry.md](BaroclinicGeometry.md) | [BaroclinicGeometry.lean](BaroclinicGeometry.lean) |
| SpeciesBalance | 16 | [SpeciesBalance.md](SpeciesBalance.md) | [SpeciesBalance.lean](SpeciesBalance.lean) |
| EnthalpyTransport | 5 | [EnthalpyTransport.md](EnthalpyTransport.md) | [EnthalpyTransport.lean](EnthalpyTransport.lean) |
| EnergyEnthalpy | 8 | [EnergyEnthalpy.md](EnergyEnthalpy.md) | [EnergyEnthalpy.lean](EnergyEnthalpy.lean) |
| TemperatureEquivalence | 8 | [TemperatureEquivalence.md](TemperatureEquivalence.md) | [TemperatureEquivalence.lean](TemperatureEquivalence.lean) |
| CaloricPhase | 13 | [CaloricPhase.md](CaloricPhase.md) | [CaloricPhase.lean](CaloricPhase.lean) |
| CaloricTemperature | 21 | [CaloricTemperature.md](CaloricTemperature.md) | [CaloricTemperature.lean](CaloricTemperature.lean) |
| IsochoricEquivalence | 12 | [IsochoricEquivalence.md](IsochoricEquivalence.md) | [IsochoricEquivalence.lean](IsochoricEquivalence.lean) |
| IsochoricOracle | 13 | [IsochoricOracle.md](IsochoricOracle.md) | [IsochoricOracle.lean](IsochoricOracle.lean) |
| DryAdmission | 5 | [DryAdmission.md](DryAdmission.md) | [DryAdmission.lean](DryAdmission.lean) |
| DryPressureCompatibility | 10 | [DryPressureCompatibility.md](DryPressureCompatibility.md) | [DryPressureCompatibility.lean](DryPressureCompatibility.lean) |
| AnnularAdmission | 12 | [AnnularAdmission.md](AnnularAdmission.md) | [AnnularAdmission.lean](AnnularAdmission.lean) |
| LatentMechanical | 13 | [LatentMechanical.md](LatentMechanical.md) | [LatentMechanical.lean](LatentMechanical.lean) |
| LatentRotating | 11 | [LatentRotating.md](LatentRotating.md) | [LatentRotating.lean](LatentRotating.lean) |
| LatentIntegral | 7 | [LatentIntegral.md](LatentIntegral.md) | [LatentIntegral.lean](LatentIntegral.lean) |
| CoreAdmission | 16 | [CoreAdmission.md](CoreAdmission.md) | [CoreAdmission.lean](CoreAdmission.lean) |
| LatentFixed | 18 | [LatentFixed.md](LatentFixed.md) | [LatentFixed.lean](LatentFixed.lean) |
| CorePath | 25 | [CorePath.md](CorePath.md) | [CorePath.lean](CorePath.lean) |
