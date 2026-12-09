# EnincaMath

[Accueil](../README.fr.md) · [English overview](../README.md) · [Vérification](../verification/latest.json)

52 théorèmes. Les formules, domaines et hypothèses exacts figurent dans les déclarations Lean liées ci-dessous.

Les descriptions de portée sont des aides de lecture. Le contrôle Lean porte sur le type exact de chaque théorème. Les numéros d’équations renvoient à leur contexte scientifique, sans certifier intégralement les publications sources.

## Résultats en notation mathématique

### Contrôler un facteur positif

Soit $Q>0$, continue sur le segment entre $u$ et $v$, dérivable à l'intérieur.
Si $\beta\ge0$ et $|Q'/Q|\le\beta$ sur cet intérieur, alors :

$$
\left|\log\frac{Q(v)}{Q(u)}\right|\le\beta|v-u|,
\qquad
e^{-\beta|v-u|}\le\frac{Q(v)}{Q(u)}\le e^{\beta|v-u|}.
$$

La borne logarithmique est une hypothèse sur la dérivée ; les bornes
exponentielles sont les conclusions. Aucune dérivée aux extrémités n'est requise.
[Lean : positive_weight_multiplicative_control](../lean/EnincaMath/PositiveWeightControl.lean#L70).

### Écart relatif et écart absolu

Sous les mêmes hypothèses :

$$
\left|\frac{Q(v)}{Q(u)}-1\right|\le e^{\beta|v-u|}-1,
\qquad
|Q(v)-Q(u)|\le Q(u)\bigl(e^{\beta|v-u|}-1\bigr).
$$

Ces inégalités peuvent contrôler une approximation par un poids constant
une fois leurs hypothèses établies dans le programme utilisateur.
[Lean : positive_weight_deviation_control](../lean/EnincaMath/PositiveWeightDeviation.lean#L17).

### Une borne terminale strictement non atteinte

Soient $h,\eta>0$, $D(0)=0$ et $D$ une fonction $\eta$-lipschitzienne
sur $[0,h]$. Supposons $D$ dérivable en $h$ et $|D(t)|\le\eta h$
dans un voisinage ouvert de $h$. Alors :

$$
|D(h)|<\eta h.
$$

La borne dans un voisinage de l'extrémité est nécessaire à cet énoncé ;
une borne sur le seul segment n'a pas la même portée.
[Lean : g2_support_strict_terminal](../lean/EnincaMath/GlobalAmplitudeThreshold.lean#L58).

Les constructions de profils, d'atteinte et de supremum du catalogue ont leurs
propres hypothèses. Ces résultats d'analyse ne valident pas implicitement
une équation physique qui les réutilise.

## Catalogue exhaustif des preuves

Les formules ci-dessus donnent une lecture mathématique des résultats principaux. Le catalogue conserve les **52 déclarations**, leurs hypothèses exactes, leurs références et leurs limites. Il comprend aussi les lemmes intermédiaires et les contre-exemples. La notation de cette page ne remplace pas le type Lean.

<details>
<summary>Ouvrir les 52 déclarations et leurs sources Lean</summary>

## PrescribedKAttainment

[Source intégrale](../lean/EnincaMath/PrescribedKAttainment.lean)

- [`EnincaMath.attainmentF_hasDerivAt`](../lean/EnincaMath/PrescribedKAttainment.lean#L24)

B1 as used in K2b: derive HasDerivAt F (3*a_prime*R) from ContDiff real 2 a; actual first and second derivatives, fixed real k. No assumed differential identity or physical hypotheses.

- [`EnincaMath.attainment_interior_saturation`](../lean/EnincaMath/PrescribedKAttainment.lean#L36)

K2b only: C2 real a; M,epsilon,h>0; bounds |a_prime|<=M and |R|<=epsilon on [0,h]; endpoint F saturation gives an interior c with both factors saturated. Does not derive endpoint saturation from E or D.

- [`EnincaMath.attainment_criterion_of_interior_saturation`](../lean/EnincaMath/PrescribedKAttainment.lean#L72)

K2c only: C2 real a; c in (0,h); |a_prime|<=M on [0,h] and both absolute values saturated at c. Fermat with the actual derivative gives a_second(c)=0, then |M^2+k|=epsilon. No affinity assumption.

- [`EnincaMath.prescribed_k_necessary_of_F_saturation`](../lean/EnincaMath/PrescribedKAttainment.lean#L102)

Necessity K2b-K2c: for any C2 real a and fixed real k, M,epsilon,h>0 and segment bounds, |F(h)-F(0)|=3*M*epsilon*h implies |M^2+k|=epsilon. Excludes K2a, K3 and full K1; no physical or empirical conclusion.

## GlobalAmplitudeThreshold

[Source intégrale](../lean/EnincaMath/GlobalAmplitudeThreshold.lean)

- [`EnincaMath.g2_support_left_derivative`](../lean/EnincaMath/GlobalAmplitudeThreshold.lean#L16)

Conditional helper only: for real D anchored at 0, h>0, eta-Lipschitz control on [0,h], HasDerivAt D d h, and positive saturation D(h)=eta*h, derive d=eta. Affinity on the segment is derived. No terminal strictness is claimed by this helper.

- [`EnincaMath.g2_support_positive_impossible`](../lean/EnincaMath/GlobalAmplitudeThreshold.lean#L40)

Conditional helper only: h,eta>0, anchoring, segment Lipschitz control, actual derivative at h, ambient neighbourhood amplitude bound, and positive saturation imply False by Fermat. Saturation is absent from the principal theorem.

- [`EnincaMath.g2_support_strict_terminal`](../lean/EnincaMath/GlobalAmplitudeThreshold.lean#L58)

G2 only: for D : real -> real, h,eta>0, D(0)=0, eta-Lipschitz control on [0,h], HasDerivAt D d h and eventually abs(D(t))<=eta*h in the ambient neighbourhood of h, abs(D(h))<eta*h. Both signs covered; no assumed saturation, affinity, zero derivative or strict conclusion. Excludes G3-G5 and physical validation.

## StrictEnergyBound

[Source intégrale](../lean/EnincaMath/StrictEnergyBound.lean)

- [`EnincaMath.g3_strict_energy_bound`](../lean/EnincaMath/StrictEnergyBound.lean#L19)

G3 only under C_D: real a of class C2, E differentiable on all reals, M,epsilon>=0, eta,h>0, fixed real k and lambda!=0; |a prime|<=M and |R|<=epsilon on [0,h], actual D=F-lambda*E anchored at zero, |D|<=eta*h on all reals and |deriv D|<=eta on [0,h]. Derive |E(h)-E(0)|<(3*M*epsilon*h+eta*h)/|lambda|, reusing G2 and attainmentF_hasDerivAt; intermediate Lipschitz and F-increment bounds are proved, not premises. M=0 and epsilon=0 allowed; both signs of lambda. No uniform gap, nonemptiness witness, G4/G5, supremum, variable parameters, almost-everywhere substitute or physical conclusion.

## GlobalC1Profile

[Source intégrale](../lean/EnincaMath/GlobalC1Profile.lean)

- [`EnincaMath.g5_glue_hasDerivAt`](../lean/EnincaMath/GlobalC1Profile.lean#L32)

Generic real gluing helper: two globally effective derivative families with equal values and derivatives at c give the actual derivative of if t<=c then f t else g t, including the bilateral derivative at c. No physical assumption.

- [`EnincaMath.g5_profile_hasDerivAt`](../lean/EnincaMath/GlobalC1Profile.lean#L60)

G5-R1: for real eta,h,r with 0<r<h, the exact five-piece profile from source lines 145-149 has HasDerivAt at EVERY real t, with the five-piece slope from lines 162-163. All four joins included. Positivity of eta is not needed for this regularity result; h>0 follows. No amplitude, monotonicity, energy or supremum result.

- [`EnincaMath.g5_slope_continuous`](../lean/EnincaMath/GlobalC1Profile.lean#L107)

G5-R1: for real eta and 0<r<h the explicit five-piece slope is continuous on all reals, including -r,0,h-r,h. No energy/admissibility/supremum claim.

- [`EnincaMath.g5_profile_deriv`](../lean/EnincaMath/GlobalC1Profile.lean#L133)

G5-R1: the Mathlib actual derivative of the source five-piece profile equals the explicit source slope as functions on all reals, for real eta and 0<r<h.

- [`EnincaMath.g5_profile_contDiff`](../lean/EnincaMath/GlobalC1Profile.lean#L139)

G5-R1 only: ContDiff real 1 of the exact source profile on all reals, for real eta and 0<r<h. This covers eta,h>0 and 0<r<h as requested, without needing positivity of eta for regularity. No C2, amplitude, monotonicity, energy admissibility or supremum claim.

- [`EnincaMath.g5_profile_junctions`](../lean/EnincaMath/GlobalC1Profile.lean#L147)

G5-R1 junction table: profile values and explicit slopes at -r,0,h-r,h equal (-eta*r/2,0), (0,eta), (eta*(h-r),eta), (eta*h-eta*r/2,0), respectively, for real eta and 0<r<h.

- [`EnincaMath.g5_profile_junction_hasDerivAt`](../lean/EnincaMath/GlobalC1Profile.lean#L165)

G5-R1 effective bilateral HasDerivAt statements at all four joins -r,0,h-r,h, with respective derivatives 0,eta,eta,0, for real eta and 0<r<h.

## GlobalProfileBounds

[Source intégrale](../lean/EnincaMath/GlobalProfileBounds.lean)

- [`EnincaMath.g5_profile_deriv_bounds`](../lean/EnincaMath/GlobalProfileBounds.lean#L15)

Bp only: eta,h,r real, eta>0 and 0<r<h. For every real t, 0<=deriv(g5Profile eta h r)(t)<=eta, including all four junctions. Reuses g5_profile_deriv; slope bounds are derived branch by branch, not assumed.

- [`EnincaMath.g5_profile_bounds`](../lean/EnincaMath/GlobalProfileBounds.lean#L36)

Ba only: eta,h,r real, eta>0 and 0<r<h. For every real t, -eta*r/2<=g5Profile eta h r t<=eta*h-eta*r/2. Monotonicity follows from the proved nonnegative derivative and existing global differentiability; existing junction values and constant tails give the bounds.

- [`EnincaMath.g5_profile_abs_le`](../lean/EnincaMath/GlobalProfileBounds.lean#L59)

Ba consequence only: eta,h,r real, eta>0 and 0<r<h imply abs(g5Profile eta h r t)<=eta*h for every real t. Derived from the two-sided range bound and parameter inequalities. No effective energy defect, energy admissibility, G5a or supremum assertion.

## EffectiveProfile

[Source intégrale](../lean/EnincaMath/EffectiveProfile.lean)

- [`EnincaMath.g5_affine_hasDerivAt`](../lean/EnincaMath/EffectiveProfile.lean#L24)

A1: for all real M,t, HasDerivAt (g5Affine M) M t. Effective derivative of a(t)=1+Mt; no sign hypothesis.

- [`EnincaMath.g5_affine_deriv`](../lean/EnincaMath/EffectiveProfile.lean#L28)

A1: deriv (g5Affine M) is the constant function M for every real M.

- [`EnincaMath.g5_affine_second_deriv`](../lean/EnincaMath/EffectiveProfile.lean#L32)

A1: deriv (deriv (g5Affine M)) is zero for every real M.

- [`EnincaMath.g5_affine_contDiff`](../lean/EnincaMath/EffectiveProfile.lean#L37)

A1: g5Affine M is ContDiff R 2 on all R, without sign conditions.

- [`EnincaMath.g5_affine_FR`](../lean/EnincaMath/EffectiveProfile.lean#L41)

A1: for all M,epsilon,t and the encoded k=epsilon-M^2, attainmentF=3*epsilon*g5Affine M and attainmentR=epsilon. Derived from effective derivatives.

- [`EnincaMath.g5_effective_defect_eq`](../lean/EnincaMath/EffectiveProfile.lean#L48)

A2: lambda nonzero implies g5EffectiveDefect M epsilon eta h r lambda equals -g5Profile eta h r as functions on all R. No regularity or sign hypothesis needed for this identity.

- [`EnincaMath.g5_energy_hasDerivAt`](../lean/EnincaMath/EffectiveProfile.lean#L56)

A3: 0<r<h implies the bilateral derivative of g5Energy at every t equals (3*epsilon*M+g5Slope eta h r t)/lambda. No sign condition; lambda=0 allowed only by Lean total division, outside the scientific quotient contract.

- [`EnincaMath.g5_energy_contDiff`](../lean/EnincaMath/EffectiveProfile.lean#L63)

A3: 0<r<h implies g5Energy is ContDiff R 1 globally. Lambda=0 in the signature uses total division and is excluded by the effective-defect contract.

- [`EnincaMath.g5_effective_defect_hasDerivAt`](../lean/EnincaMath/EffectiveProfile.lean#L71)

A3: lambda nonzero and 0<r<h imply actual bilateral derivative of F-lambda*E is -g5Slope at every real point, by the global identity A2.

- [`EnincaMath.g5_effective_defect_bounds`](../lean/EnincaMath/EffectiveProfile.lean#L78)

P10-P12: lambda nonzero, eta>0 and 0<r<h imply D(0)=0 and, for all real t, abs(D(t))<=eta*h and abs(deriv D t)<=eta, for the actual D=F-lambda*E. M,epsilon arbitrary; all bounds derived from existing G5 results.

- [`EnincaMath.g5_effective_strict_energy_bound`](../lean/EnincaMath/EffectiveProfile.lean#L97)

G3 specialization: M,epsilon>=0, eta>0, 0<r<h and lambda nonzero imply abs(E(h)-E(0))<(3*M*epsilon*h+eta*h)/abs(lambda), for constructed E and k=epsilon-M^2. Discharges all twelve G3 premises; no terminal equality, supremum or physical validity claim.

## EffectiveProfileSignedBounds

[Source intégrale](../lean/EnincaMath/EffectiveProfileSignedBounds.lean)

- [`EnincaMath.g5_effective_defect_signed_bounds`](../lean/EnincaMath/EffectiveProfileSignedBounds.lean#L14)

For lambda nonzero, eta>0, 0<r<h, any real M,epsilon,t: -eta*h+eta*r/2 <= (F-lambda*E)(t) <= eta*r/2 and -eta <= deriv(F-lambda*E)(t) <= 0. Actual defect of the constructed affine witness; global real domain. No terminal equality, supremum or physical assertion.

## TerminalEnergyGap

[Source intégrale](../lean/EnincaMath/TerminalEnergyGap.lean)

- [`EnincaMath.g5_energy_terminal_delta`](../lean/EnincaMath/TerminalEnergyGap.lean#L16)

G5a signed terminal identity for the existing g5Energy; real constants, 0<r<h and lambda nonzero. No sign assumptions on M, epsilon or eta are needed for this algebraic identity. Uses g5_profile_junctions and g5Affine, retaining k=epsilon-M^2. No arbitrary prescribed k or supremum.

- [`EnincaMath.g5_terminal_numerator_pos`](../lean/EnincaMath/TerminalEnergyGap.lean#L28)

For real constants M,epsilon>=0, eta>0 and 0<r<h, derives strict positivity of 3*M*epsilon*h+eta*h-eta*r/2. Includes M=0 and epsilon=0; positivity is a conclusion, not an assumed replacement. No lambda is needed.

- [`EnincaMath.g5_energy_terminal_abs`](../lean/EnincaMath/TerminalEnergyGap.lean#L39)

G5a: for real constants M,epsilon>=0, eta>0, 0<r<h, lambda nonzero, abs(E(h)-E(0))=(3*M*epsilon*h+eta*h)/abs(lambda)-eta*r/(2*abs(lambda)), with E=g5Energy. Includes both signs of lambda and M=0 or epsilon=0. Numerator positivity is derived. k remains epsilon-M^2; no supremum, superthreshold or physical validity claim.

## TerminalSupremum

[Source intégrale](../lean/EnincaMath/TerminalSupremum.lean)

- [`EnincaMath.g5_sup_witness_admissible`](../lean/EnincaMath/TerminalSupremum.lean#L39)

For real M,epsilon>=0, eta>0, 0<r<h and lambda nonzero, g5Affine M and g5Energy M epsilon eta h r lambda satisfy all seven clauses of G5SupAdmissible. The actual defect is F-lambda*E and its amplitude bound is global; no terminal bound is assumed.

- [`EnincaMath.g5_sup_witness_mem`](../lean/EnincaMath/TerminalSupremum.lean#L55)

Under M,epsilon>=0, eta>0, 0<r<h and lambda nonzero, the terminal absolute increment of the existing g5Energy witness belongs to the complete g5SupSet, not merely to an affine image defined in place of that set.

- [`EnincaMath.g5_sup_radius_bounds`](../lean/EnincaMath/TerminalSupremum.lean#L64)

For eta,h,rho>0 and lambda nonzero, r=min(h/2,abs(lambda)*rho/eta) satisfies 0<r, r<=h/2, r<h and r<=abs(lambda)*rho/eta. No conditions on M or epsilon are required.

- [`EnincaMath.g5_sup_precision_certificate`](../lean/EnincaMath/TerminalSupremum.lean#L76)

For real M,epsilon>=0, eta,h,rho>0 and lambda nonzero, explicitly let r=min(h/2,abs(lambda)*rho/eta), a=g5Affine M, E=g5Energy M epsilon eta h r lambda, s=abs(E(h)-E(0)). Proves 0<r<h, admissibility, s in S, U-s=eta*r/(2*abs(lambda)), 0<U-s<=rho/2<rho. Here k=epsilon-M^2 remains fixed independently of rho.

- [`EnincaMath.g5_sup_set_nonempty`](../lean/EnincaMath/TerminalSupremum.lean#L113)

For M,epsilon>=0, eta,h>0 and lambda nonzero, the complete set g5SupSet is nonempty, witnessed by the existing effective profile at r=h/2 without any supremum premise.

- [`EnincaMath.g5_sup_member_lt`](../lean/EnincaMath/TerminalSupremum.lean#L120)

For M,epsilon>=0, eta,h>0 and lambda nonzero, every s in the complete g5SupSet satisfies s<g5SupBound=(3*M*epsilon*h+eta*h)/abs(lambda). Applies G3 to an arbitrary admissible pair with k=epsilon-M^2; not restricted to affine witnesses.

- [`EnincaMath.g5_sup_isLUB`](../lean/EnincaMath/TerminalSupremum.lean#L130)

For M,epsilon>=0, eta,h>0 and lambda nonzero, IsLUB (g5SupSet M epsilon eta h lambda) (g5SupBound M epsilon eta h lambda). Upper bound follows from G3 for every admissible pair; leastness follows from the explicit positive-precision certificate, not from a supremum assumption.

- [`EnincaMath.g5_sup_bound_not_mem`](../lean/EnincaMath/TerminalSupremum.lean#L146)

For M,epsilon>=0, eta,h>0 and lambda nonzero, g5SupBound does not belong to the complete g5SupSet. Includes M=0, epsilon=0 and negative lambda; excludes eta<=0, h<=0, lambda=0, arbitrary prescribed k and physical validation.

## PositiveWeightControl

[Source intégrale](../lean/EnincaMath/PositiveWeightControl.lean)

- [`EnincaMath.positive_weight_log_control`](../lean/EnincaMath/PositiveWeightControl.lean#L20)

For Q : real -> real, u,v real and beta>=0, J=[min(u,v),max(u,v)], assume Q>0 and ContinuousOn Q J, DifferentiableAt Q x only for x in the open interior, and abs(deriv Q x / Q x)<=beta there. Proves abs(log(Q(v)/Q(u)))<=beta*abs(v-u) by the two scalar Mathlib mean-value bounds. No endpoint derivative, normalization or physical hypothesis; includes u=v, beta=0 and both endpoint orders.

- [`EnincaMath.positive_weight_multiplicative_control`](../lean/EnincaMath/PositiveWeightControl.lean#L70)

For Q : real -> real, u,v real and beta>=0, J=[min(u,v),max(u,v)], assume Q>0 and ContinuousOn Q J, DifferentiableAt Q x only for x in the open interior, and abs(deriv Q x / Q x)<=beta there. Proves the logarithmic bound together with exp(-beta*abs(v-u))<=Q(v)/Q(u)<=exp(beta*abs(v-u)). Reuses positive_weight_log_control and the positive-argument log/exp equivalences. Same regularity and degenerate cases; excludes W1a, approximation by 1 and empirical validation.

## PositiveWeightDeviation

[Source intégrale](../lean/EnincaMath/PositiveWeightDeviation.lean)

- [`EnincaMath.positive_weight_deviation_control`](../lean/EnincaMath/PositiveWeightDeviation.lean#L17)

For Q : real -> real, real u,v,beta with beta>=0, J=[min(u,v),max(u,v)], Q>0 and ContinuousOn Q J, DifferentiableAt Q and abs(deriv Q / Q)<=beta only in the open interior: jointly proves abs(Q(v)/Q(u)-1)<=exp(beta*abs(v-u))-1 and abs(Q(v)-Q(u))<=Q(u)*(exp(beta*abs(v-u))-1). Direct reuse of W1 and C2. Includes u=v, beta=0 and both endpoint orders. No endpoint derivative, public exponential premise, normalization or physical validation.

## SuperthresholdAttainment

[Source intégrale](../lean/EnincaMath/SuperthresholdAttainment.lean)

- [`EnincaMath.superthreshold_parameters`](../lean/EnincaMath/SuperthresholdAttainment.lean#L26)

For eta,h>0 and delta>eta*h: 0<delta/eta-h<delta/eta, H-r=h and eta*H=delta. Does not require r<h.

- [`EnincaMath.superthreshold_profile_endpoints`](../lean/EnincaMath/SuperthresholdAttainment.lean#L35)

At H=delta/eta, r=H-h under eta,h>0 and delta>eta*h, the existing G5 profile is zero at 0 and equals eta*h at observation time h.

- [`EnincaMath.superthreshold_effective_defect`](../lean/EnincaMath/SuperthresholdAttainment.lean#L44)

For arbitrary real M,epsilon,eta,h,delta and nonzero lambda, the actual defect F-lambda*E of the specialized affine witness is globally minus g5Profile. No derivative or terminal conclusion assumed.

- [`EnincaMath.superthreshold_witness_admissible`](../lean/EnincaMath/SuperthresholdAttainment.lean#L51)

For M,epsilon>=0, eta,h>0, delta>eta*h and nonzero lambda: all seven SuperthresholdAdmissible clauses for a=g5Affine M and E=g5Energy M epsilon eta (delta/eta) (delta/eta-h) lambda, at k=epsilon-M^2. The defect amplitude bound is global; derivative, velocity and residual bounds hold on [0,h].

- [`EnincaMath.superthreshold_terminal_increment`](../lean/EnincaMath/SuperthresholdAttainment.lean#L72)

For eta,h>0 and delta>eta*h: E(h)-E(0)=((3*M*epsilon+eta)*h)/lambda for the explicit witness. Algebraic identity for every real lambda, including Lean totalized division at zero; admissibility at lambda=0 is not asserted.

- [`EnincaMath.superthreshold_terminal_abs`](../lean/EnincaMath/SuperthresholdAttainment.lean#L82)

For M,epsilon>=0, eta,h>0 and delta>eta*h: absolute terminal increment equals ((3*M*epsilon+eta)*h)/abs(lambda). Pure identity for every real lambda; the admissible witness theorem separately excludes lambda=0.

- [`EnincaMath.superthreshold_attainment`](../lean/EnincaMath/SuperthresholdAttainment.lean#L95)

For M,epsilon>=0, eta,h>0, delta>eta*h and lambda nonzero: exists a,E satisfying all seven admissibility clauses at chosen k=epsilon-M^2, with E globally C1 and exact terminal equality. No universal upper bound, IsGreatest, arbitrary prescribed k or physical validation.

## SuperthresholdBound

[Source intégrale](../lean/EnincaMath/SuperthresholdBound.lean)

- [`EnincaMath.superthreshold_energy_bound`](../lean/EnincaMath/SuperthresholdBound.lean#L17)

For every real k and every SuperthresholdAdmissible pair a,E, under M,epsilon>=0, eta,h>0, delta>eta*h and lambda nonzero: abs(E(h)-E(0)) <= ((3*M*epsilon+eta)*h)/abs(lambda). Includes M=0, epsilon=0 and lambda<0. No attainment premise or IsGreatest theorem. The unchanged class retains global amplitude; that clause and the strict delta condition are not needed by this upper-bound proof. No physical validation.

</details>
