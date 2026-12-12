# Janus

[Accueil](../README.fr.md) · [English overview](../README.md) · [Vérification](../verification/latest.json)

320 théorèmes. Les formules, domaines et hypothèses exacts figurent dans les déclarations Lean liées ci-dessous.

Les descriptions de portée sont des aides de lecture. Le contrôle Lean porte sur le type exact de chaque théorème. Les numéros d’équations renvoient à leur contexte scientifique, sans certifier intégralement les publications sources.

## Lire les résultats en notation mathématique

Les équations suivantes sont des reformulations lisibles de résultats déjà
formalisés. Chaque encadré précise ce qui est supposé et ce qui est démontré.
Le catalogue détaillé des 320 déclarations se trouve en bas de page.

### Symétries de Lorentz

Pour la métrique de Minkowski et les deux matrices indiquées :

$$
\eta=\operatorname{diag}(1,-1,-1,-1),\qquad
T=\operatorname{diag}(-1,1,1,1),\qquad S=-I_4,
$$

$$
T^{\mathsf T}\eta T=\eta,\qquad \det T=-1,
\qquad S^{\mathsf T}\eta S=\eta,\qquad \det S=1.
$$

Ce sont des calculs matriciels exacts. Ils mettent en évidence l'incompatibilité
avec les signes de déterminant imprimés pour ces représentants dans l'article
EPJC de 2024, p. 4 ; ils ne tranchent pas les équations de champ.
[Lean : timeReversal_det](../lean/JanusAudit/Lorentz.lean#L34) ·
[Lean : spacetimeReversal_det](../lean/JanusAudit/Lorentz.lean#L37) ·
[Lean : timeReversal_preserves](../lean/JanusAudit/Lorentz.lean#L40) ·
[Lean : spacetimeReversal_preserves](../lean/JanusAudit/Lorentz.lean#L47).

### Déterminant FLRW et rapport des volumes

Avec les coordonnées communes $(t,u,\theta,\varphi)$ et $s=\sin\theta$ :

$$
g(a)=\operatorname{diag}\!\left(1,-\frac{a^2}{1-ku^2},-a^2u^2,-a^2u^2s^2\right),
\qquad \det g(a)=-\frac{a^6u^4s^2}{1-ku^2}.
$$

Si $a,u,s$ et $1-ku^2$ sont non nuls, et si les deux métriques utilisent le
même $k$, alors :

$$
\frac{\det g(b)}{\det g(a)}=\left(\frac ba\right)^6,
\qquad
\sqrt{\frac{|\det g(b)|}{|\det g(a)|}}=\left|\frac ba\right|^3.
$$

Pour $a,b>0$, la dernière expression devient $(b/a)^3$. La valeur absolue
et les conditions de carte ne peuvent pas être supprimées en général.
[Lean : flrw_determinant](../lean/JanusAudit/FLRW.lean#L20) ·
[Lean : flrw_determinant_ratio](../lean/JanusAudit/FLRW.lean#L35) ·
[Lean : flrw_volume_factor_eq_abs_cube](../lean/JanusAudit/FLRWVolume.lean#L24).

### Courbure et tenseur d'Einstein FLRW

Pour $a\in C^2(I)$, sur une carte régulière avec $a\ne0$, les conventions
de courbure du module donnent :

$$
R=-6\frac{aa''+(a')^2+k}{a^2},\qquad
G^{\mu}{}_{\nu}=\operatorname{diag}(A,B,B,B),
$$

$$
A=3\frac{(a')^2+k}{a^2},\qquad
B=\frac{2aa''+(a')^2+k}{a^2}.
$$

Les contractions calculées depuis la métrique s'annulent :

$$
\nabla_{\mu}G^{\mu}{}_{\nu}=0.
$$

Ici $\nabla$ abrège les expressions de dérivation et de contraction en
coordonnées définies dans Lean. Le résultat concerne cette famille FLRW ;
il ne suppose pas ni ne démontre à lui seul l'identification des sources matérielles.
[Lean : flrw_scalar_from_metric_of_contDiffOn_Ioo](../lean/JanusAudit/FLRWEinstein.lean#L33) ·
[Lean : flrw_einstein_mixed_from_metric_of_contDiffOn_Ioo](../lean/JanusAudit/FLRWEinstein.lean#L47) ·
[Lean : flrw_einstein_divergence_from_metric_of_contDiffOn_Ioo](../lean/JanusAudit/FLRWEinsteinDivergence.lean#L155).

### Conservation d'un fluide isotrope

Pour $T^{\mu}{}_{\nu}=\operatorname{diag}(\varepsilon,-P,-P,-P)$,
avec $a$ et $\varepsilon$ dérivables et les mêmes conditions de carte :

$$
\nabla_{\mu}T^{\mu}{}_{0}
=\varepsilon'+3\frac{a'}a(\varepsilon+P),
\qquad
(a^3\varepsilon)'=a^3\nabla_{\mu}T^{\mu}{}_{0}-3a^2a'P.
$$

Pour une poussière, $P=0$, la divergence nulle équivaut donc à la constance
de $a^3\varepsilon$ sur l'intervalle. La conservation séparée des deux secteurs
Janus n'est pas une conséquence automatique de cette identité.
[Lean : flrw_isotropic_divergence_time_from_metric](../lean/JanusAudit/FLRWDivergence.lean#L56) ·
[Lean : flrw_isotropic_energy_balance](../lean/JanusAudit/FLRWDivergence.lean#L71) ·
[Lean : flrw_dust_divergence_iff_energy_constant_on_Ioo](../lean/JanusAudit/FLRWDivergence.lean#L100).

### Équation d'accélération et intégrale première

Pour $K$ constant et $a>0$ deux fois dérivable sur un intervalle :

$$
a^2a''=K
\quad\Longrightarrow\quad
(a')^2+\frac{2K}{a}=C.
$$

La réciproque est démontrée aux points où $a'\ne0$. Sans cette condition,
elle est fausse en général : $a=1$, $K=1$, $C=2$ vérifie l'intégrale première
mais pas l'équation d'accélération.
[Lean : dust_first_integral_on_Ioo](../lean/JanusAudit/FirstIntegral.lean#L59) ·
[Lean : dust_first_integral_converse_at](../lean/JanusAudit/FirstIntegral.lean#L101) ·
[Lean : dust_first_integral_constant_counterexample](../lean/JanusAudit/FirstIntegral.lean#L135).

Si l'on suppose les deux contraintes scalaires, avec $\lambda\ne0$,
$a\in C^2(I)$, $E\in C^1(I)$ et $a>0$ :

$$
\begin{aligned}
3a\bigl((a')^2+k\bigr)&=\lambda E,\\
2aa''+(a')^2+k&=0
\end{aligned}
\quad\Longrightarrow\quad
E=E_0,\qquad K=-\frac{\lambda E_0}{6},\qquad C=-k.
$$

La déduction est prouvée ; ces contraintes restent les hypothèses du théorème.
[Lean : dust_constraints_C3_on_Ioo](../lean/JanusAudit/DustConstraints.lean#L104).

### Changement de temps

Pour des fonctions deux fois dérivables, la composition satisfait :

$$
\frac{d^2}{dt^2}a(\chi(t))
=a''(\chi(t))\bigl(\chi'(t)\bigr)^2
+a'(\chi(t))\chi''(t).
$$

Le terme en $\chi''$ est essentiel pour un changement de temps non affine.
[Lean : time_change_second_deriv](../lean/JanusAudit/TimeChange.lean#L47).

### Masse et pression dans le calcul statique

Pour une densité constante $\rho$ et $c\ne0$, la masse géométrique définie
par l'intégrale vaut :

$$
m(r)=\frac{G\rho}{c^2}\int_0^r4\pi s^2\,ds
=\frac{4\pi G\rho r^3}{3c^2}.
$$

Sous l'équation hydrostatique indiquée dans le module, la continuité sur
$[0,R]$ et la condition supplémentaire $p(R)=0$ :

$$
p(r)=\frac{2\pi G\rho^2}{3}\left(R^2-r^2\right),\qquad 0\le r\le R.
$$

Le premier résultat est un calcul intégral ; le second est une résolution
conditionnelle de l'équation hydrostatique newtonienne. Le raccord entre masse
définie par la métrique et masse intégrée possède ses propres hypothèses,
notamment une borne au centre, détaillées dans `StaticMassCentral`.
[Lean : geometricMass_eq](../lean/JanusAudit/GeometricMass.lean#L44) ·
[Lean : pressure_eq_of_hydrostatic](../lean/JanusAudit/Hydrostatic.lean#L68) ·
[Lean : static_mass_eq_geometricMass](../lean/JanusAudit/StaticMassCentral.lean#L122).

### Conservation pondérée : un terme à conserver

Pour $Q\ne0$, $Q$ et $P$ dérivables, la divergence radiale isotrope
définie en coordonnées s'annule exactement lorsque :

$$
P'=-\frac{\nu'}2(E+P)-P\frac{Q'}Q.
$$

Le facteur volumique statique et sa dérivée logarithmique sont :

$$
Q=\exp\!\left(\frac{\nu+\lambda-\bar\nu-\bar\lambda}{2}\right),
\qquad
\frac{Q'}Q=\frac{\nu'+\lambda'-\bar\nu'-\bar\lambda'}2.
$$

Le rayon et le sinus angulaire sont non nuls pour l'interprétation métrique.
La stationnarité temporelle n'autorise pas à omettre la dérivée radiale de $Q$.
[Lean : weighted_isotropic_conservation_iff](../lean/JanusAudit/WeightedConservation.lean#L108) ·
[Lean : radial_volume_logDeriv](../lean/JanusAudit/WeightedConservation.lean#L39).

### Variation de volume

Pour une matrice réelle inversible $N$ et une direction $H$, poser
$V(N)=|\det N|^{-1/2}$. Alors :

$$
\left.\frac{d}{dt}V(N+tH)\right|_{t=0}
=-\frac{V(N)}2\operatorname{tr}(N^{-1}H).
$$

Ici $N$ représente les composantes inverses de la métrique : cette convention
explique le signe moins. Le calcul variationnel fini est vérifié ; toute
l'action bimétrique et ses équations de champ ne le sont pas encore.
[Lean : hilbert_volume_hasDerivAt](../lean/JanusAudit/HilbertVolume.lean#L148).

### Normalisation cinétique gaussienne

À position spatiale fixée, pour $t,P,Q>0$ :

$$
f(v)=f_0e^{-t(v_r^2+Pv_p^2+Qv_q^2)},\qquad
f_0=n\left(\frac t\pi\right)^{3/2}\sqrt P\sqrt Q,
\qquad
\int_{\mathbb R^3}f(v)\,dv=n.
$$

L'intégrabilité et l'intégrale sont établies pour la mesure de Lebesgue produit.
Cette normalisation seule ne prouve pas l'équation de transport complète,
la fermeture de Poisson ou la validité du modèle galactique.
[Lean : kinetic88_integrable](../lean/JanusAudit/KineticGaussian.lean#L17) ·
[Lean : kinetic88_normalized](../lean/JanusAudit/KineticGaussian.lean#L37).

### Mise à jour du 10 décembre : trois obligations supplémentaires

Les 39 déclarations ajoutées sont réparties entre variation matérielle croisée
(13), transport cylindrique (12) et échange radial scalaire (14). Les deux
constructions matérielles ci-dessous sont des modèles d'audit explicitement
définis, pas une identification de la matière publiée dans Janus.

#### Une variation croisée n'est pas déterminée par les premières données

Pour des matrices inverses de métriques $N,M$, un scalaire $\phi$ et un
paramètre réel $c$, posons $\mu(N)=\sqrt{|\det(N^{-1})|}$ et

$$
L_c(M,\phi)=\phi^2+c\phi(M_{00}-1),\qquad D_c(N,M,\phi)=\mu(N)L_c(M,\phi).
$$

La dérivée simultanée est calculée depuis ces fonctions, sous $\det N\ne0$ :

$$
\left.\frac{d}{dt}D_c(N+tH,M+tK,\phi+t\psi)\right|_{t=0}
=-\frac{\mu(N)}2\operatorname{tr}(N^{-1}H)L_c(M,\phi)
+\mu(N)\bigl(2\phi\psi+c[\psi(M_{00}-1)+\phi K_{00}]\bigr).
$$

Avec $\eta=\operatorname{diag}(1,-1,-1,-1)$, toutes les fonctions
$D_c(N,\eta,\phi)=\mu(N)\phi^2$ coïncident. Pourtant, sur le chemin
lorentzien à volume constant

$$
M(t)=\operatorname{diag}(1+t,-(1+t)^{-1},-1,-1),\quad t>-1,
\qquad \det M(t)=-1,
$$

$$
D_c(\eta,M(t),1)=1+ct,\qquad
\left.\frac{d}{dt}D_c(\eta,M(t),1)\right|_{t=0}=c.
$$

C'est un témoin exact de sous-détermination : la valeur, toutes les variations
selon la première métrique et les deux volumes ne suffisent pas à reconstruire
cette variation croisée. Le covecteur de coordonnée utilisé est fixé ; aucune
covariance générale, action intégrée ou équation de champ n'est établie ici.
[Dérivée](../lean/JanusAudit/MatterCrossVariation.md) ·
[Chemin et obstruction](../lean/JanusAudit/MatterCrossVariation.md).

#### Transport cylindrique dérivé des coordonnées cartésiennes

Hors de l'axe, pour $R=\sqrt{x^2+y^2}>0$, les vitesses absolues sont

$$
p=\frac{xu+yv}{R},\qquad q=\frac{-yu+xv}{R}.
$$

Pour des trajectoires différentiables avec $x'=u$, $y'=v$, $u'=g_x$,
$v'=g_y$, Lean calcule

$$
R'=p,\qquad p'=g_R+\frac{q^2}{R},\qquad
q'=g_\theta-\frac{pq}{R},
$$

où $g_R=(xg_x+yg_y)/R$ et $g_\theta=(-yg_x+xg_y)/R$.
Pour une fonction $F(R,z,p,q,w)$ différentiable au sens de Fréchet au point
considéré, l'opérateur cartésien de transport de son image réciproque vaut

$$
\mathcal T(F\circ C)
=p\,\partial_R F+w\,\partial_z F
+\left(g_R+\frac{q^2}{R}\right)\partial_pF
+\left(g_\theta-\frac{pq}{R}\right)\partial_qF+g_z\partial_wF,
$$

avec $C(x,y,z,u,v,w)=(R,z,p,q,w)$. Les dérivées partielles sont calculées,
pas posées comme hypothèses. Le témoin $F=q$, $(x,y,u,v)=(1,0,1,1)$,
$z=w=g_x=g_y=g_z=0$ donne $\mathcal T(F\circ C)=-1$.
La perte d'information à $R=0$ est également vérifiée. Le module ne prouve
ni solution de Vlasov, ni stationnarité, ni fermeture de Poisson, ni passage
aux vitesses résiduelles principales de l'article.
[Transport, témoin et limite sur l'axe](../lean/JanusAudit/KineticCylindrical.md).

#### Échange radial dans un modèle scalaire couplé

Sur une carte sphérique régulière, $r\ne0$ et $\sin\theta\ne0$, posons

$$
\mu=e^{(\nu+\lambda)/2}r^2,\qquad
\bar\mu=e^{(\bar\nu+\bar\lambda)/2}r^2,\qquad Q=\bar\mu/\mu>0.
$$

Le lagrangien propre est $L=-I(\phi')^2/2+m\phi^2/2$, évalué en
$I=-e^{-\lambda}$ ; le second lagrangien comprend le couplage
$\beta\phi\psi$. Pour les dérivées exigées dans le module et l'équation
matérielle réduite $E_\phi+F_\phi=0$, calculée depuis ces lagrangiens :

$$
\nabla_\mu T^\mu{}_r=-Q\beta\psi\phi',
\qquad
\nabla_\mu T^\mu{}_r=0
\ \Longleftrightarrow\
\beta=0\ \lor\ \psi=0\ \lor\ \phi'=0.
$$

Le tenseur mixte est celui défini dans le module, généralement anisotrope.
Le témoin $\nu=\lambda=\bar\nu=\bar\lambda=0$, $\phi=1/r$, $\psi=0$,
$m=n=\beta=0$ satisfait l'équation matérielle et la conservation radiale.
Cela ne résout pas les équations d'Einstein avec cette source. Seule la
composante radiale positive est traitée ; ni la conservation générale du
secteur négatif, ni l'identification à l'énergie (94), ni une variation
globale d'action en dimension quatre ne sont démontrées.
[Échange, critère et témoin](../lean/JanusAudit/ScalarRadialExchange.md).

### Temps de Jeans et contraste de densité

Pour $G>0$, $\rho>0$ et $\sigma=|\bar\rho|>0$, l’équation (107) donne

$$
\tau(G,\rho)=\frac{1}{\sqrt{4\pi G\rho}},\qquad
\frac{\tau(G,\sigma)}{\tau(G,\rho)}=\sqrt{\frac{\rho}{\sigma}}.
$$

Pour $\varepsilon\geq 0$, la condition exacte est

$$
\tau(G,\sigma)\leq \varepsilon\,\tau(G,\rho)
\quad\Longleftrightarrow\quad \rho\leq\varepsilon^2\sigma.
$$

Un temps dix fois plus court exige donc une densité au moins cent fois plus grande.
Avec $\rho=1$ et $\sigma=4$, le temps est seulement divisé par deux.
Les sept énoncés portent sur cette formule scalaire. Ils laissent ouverte la
question de la formation non linéaire de structures. La valeur nulle de
l’expression Lean pour $G\rho\leq 0$ dépend des conventions de calcul dans Lean.

[Énoncés et preuves du module JeansTimes](../lean/JanusAudit/JeansTimes.md)

## Catalogue exhaustif des preuves

Les formules ci-dessus donnent une lecture mathématique des résultats principaux. Le catalogue conserve les **320 déclarations**, leurs hypothèses exactes, leurs références et leurs limites. Il comprend aussi les lemmes intermédiaires et les contre-exemples. La notation de cette page ne remplace pas le type Lean.

<details>
<summary>Ouvrir les 320 déclarations et leurs sources Lean</summary>

## Lorentz

[Source intégrale](../lean/JanusAudit/Lorentz.lean)

- [`JanusAudit.timeReversal_det`](../lean/JanusAudit/Lorentz.lean#L34)
- [`JanusAudit.spacetimeReversal_det`](../lean/JanusAudit/Lorentz.lean#L37)
- [`JanusAudit.timeReversal_preserves`](../lean/JanusAudit/Lorentz.lean#L40)
- [`JanusAudit.spacetimeReversal_preserves`](../lean/JanusAudit/Lorentz.lean#L47)
- [`JanusAudit.timeReversal_not_printedLorT`](../lean/JanusAudit/Lorentz.lean#L54)
- [`JanusAudit.spacetimeReversal_not_printedLorST`](../lean/JanusAudit/Lorentz.lean#L60)
- [`JanusAudit.timeReversal_in_printedLorST`](../lean/JanusAudit/Lorentz.lean#L67)
- [`JanusAudit.spacetimeReversal_in_printedLorT`](../lean/JanusAudit/Lorentz.lean#L72)

Exact real 4x4 matrix calculations and incompatibility of representatives (16) with the printed determinant signs. No conclusion about field equations.

## FLRW

[Source intégrale](../lean/JanusAudit/FLRW.lean)

- [`JanusAudit.flrw_determinant`](../lean/JanusAudit/FLRW.lean#L20)
- [`JanusAudit.flrw_regular_counterexample`](../lean/JanusAudit/FLRW.lean#L26)
- [`JanusAudit.flrw_determinant_ratio`](../lean/JanusAudit/FLRW.lean#L35)

Coordinate determinant of (92a), regular counterexample to (93), and cancellation in a ratio when spatial coordinates and curvature coincide. The scalar s represents sin(theta). No ODE derivation or empirical assertion.

## Acceleration

[Source intégrale](../lean/JanusAudit/Acceleration.lean)

- [`JanusAudit.acceleration_sign`](../lean/JanusAudit/Acceleration.lean#L14)
- [`JanusAudit.acceleration_zero`](../lean/JanusAudit/Acceleration.lean#L34)

Conditional sign and vanishing consequences of (96a), assuming a>0,G>0,c>0 and the printed scalar equation. acc represents a second derivative value; the ODE itself and existence of its solutions are not derived.

## TOVComparison

[Source intégrale](../lean/JanusAudit/TOVComparison.lean)

- [`JanusAudit.tov_difference`](../lean/JanusAudit/TOVComparison.lean#L44)

EPJC 84:1226 (2024), publisher PDF p.20, (118),(125). Real rational right-hand sides of p'/c^2, with P=p/c^2 and A=4*pi*G*p*r^3/c^4; physical interpretation requires c!=0 and m=GM/c^2. Exact difference -2*epsilon*B/[r*(r-2*m*epsilon)*(r+2*m*epsilon)], B=r*(m*P+A*rho)+2*m^2*rho+2*m*A*P*epsilon^2. Assumes r!=0 and r-2*m*epsilon!=0 and r+2*m*epsilon!=0; P,A independent real variables. No field-equation derivation, control of the omitted volume-ratio terms in (124), stellar solution or empirical validation.

- [`JanusAudit.tov_compatibility_iff`](../lean/JanusAudit/TOVComparison.lean#L52)

EPJC 84:1226 (2024), publisher PDF p.20, (118),(125). Real rational right-hand sides of p'/c^2, with P=p/c^2 and A=4*pi*G*p*r^3/c^4; physical interpretation requires c!=0 and m=GM/c^2. Equality iff epsilon=0 or B=0, with B=r*(m*P+A*rho)+2*m^2*rho+2*m*A*P*epsilon^2. Assumes r!=0 and r-2*m*epsilon!=0 and r+2*m*epsilon!=0; retains exceptional B=0 branch without positivity assumptions. No field-equation derivation, control of the omitted volume-ratio terms in (124), stellar solution or empirical validation.

- [`JanusAudit.tov_strict_difference`](../lean/JanusAudit/TOVComparison.lean#L61)

EPJC 84:1226 (2024), publisher PDF p.20, (118),(125). Real rational right-hand sides of p'/c^2, with P=p/c^2 and A=4*pi*G*p*r^3/c^4; physical interpretation requires c!=0 and m=GM/c^2. Strict inequality tovPlus<tovMinus deduced from r,m,rho,epsilon>0, P,A>=0 and 2*m*epsilon<r. Positivity of B is proved from these hypotheses, not assumed. This regularity condition is not a weak-field smallness bound. No field-equation derivation, control of the omitted volume-ratio terms in (124), stellar solution or empirical validation.

- [`JanusAudit.tov_first_order_remainder`](../lean/JanusAudit/TOVComparison.lean#L81)

EPJC 84:1226 (2024), publisher PDF p.20, (118),(125). Real rational right-hand sides of p'/c^2, with P=p/c^2 and A=4*pi*G*p*r^3/c^4; physical interpretation requires c!=0 and m=GM/c^2. Exact rational identity after subtracting the linear term: difference+2*epsilon*B0/r^3=-4*m*epsilon^3*(A*P*r^2+2*m*B0)/(r^3*(r-2*m*epsilon)*(r+2*m*epsilon)), B0=r*(m*P+A*rho)+2*m^2*rho. Assumes r!=0 and r-2*m*epsilon!=0 and r+2*m*epsilon!=0. No formal limit or uniform error bound. No field-equation derivation, control of the omitted volume-ratio terms in (124), stellar solution or empirical validation.

- [`JanusAudit.tov_regular_exact_point`](../lean/JanusAudit/TOVComparison.lean#L91)

EPJC 84:1226 (2024), publisher PDF p.20, (118),(125). Real rational right-hand sides of p'/c^2, with P=p/c^2 and A=4*pi*G*p*r^3/c^4; physical interpretation requires c!=0 and m=GM/c^2. Closed exact rational point r=rho=1, m=1/10, P=epsilon=1/100, A=3/1000: positive internal denominator factors, reduced relation A=3*m*P/rho from (117), exact values and negative difference. No free hypotheses; constants substituted. Full (117) with G,pi,c and units is not formalized. No field-equation derivation, control of the omitted volume-ratio terms in (124), stellar solution or empirical validation.

## GeometricMass

[Source intégrale](../lean/JanusAudit/GeometricMass.lean)

- [`JanusAudit.sphere_shell_intervalIntegrable`](../lean/JanusAudit/GeometricMass.lean#L34)

EPJC 84:1226 (2024), publisher PDF p.20, second equality of (117). Dummy integration variable renamed s; rho is constant. Oriented interval integral over real Lebesgue volume. Physical radius r>=0; negative endpoints are mathematical only. No derivation of (116), identification with a metric-derived mass, proper-volume formula, field equations, Newtonian limit, stellar solution or empirical validation; units not formalized. All r: real. Proves integrability of s |-> 4*pi*s^2 between 0 and r using continuity; no integrability premise assumed.

- [`JanusAudit.sphere_shell_integral`](../lean/JanusAudit/GeometricMass.lean#L38)

EPJC 84:1226 (2024), publisher PDF p.20, second equality of (117). Dummy integration variable renamed s; rho is constant. Oriented interval integral over real Lebesgue volume. Physical radius r>=0; negative endpoints are mathematical only. No derivation of (116), identification with a metric-derived mass, proper-volume formula, field equations, Newtonian limit, stellar solution or empirical validation; units not formalized. All r: real. Computes integral from 0 to r of 4*pi*s^2 as 4*pi*r^3/3 using Mathlib integral_pow; no premise assumes its value.

- [`JanusAudit.geometricMass_eq`](../lean/JanusAudit/GeometricMass.lean#L44)

EPJC 84:1226 (2024), publisher PDF p.20, second equality of (117). Dummy integration variable renamed s; rho is constant. Oriented interval integral over real Lebesgue volume. Physical radius r>=0; negative endpoints are mathematical only. No derivation of (116), identification with a metric-derived mass, proper-volume formula, field equations, Newtonian limit, stellar solution or empirical validation; units not formalized. G,rho,c,r: real, c!=0. geometricMass is DEFINED by (G*rho/c^2) times the integral, not by the closed form. Proves geometricMass = 4*pi*G*rho*r^3/(3*c^2) using the computed integral. rho constant by scalar parameter; no sign assumptions are needed for this identity.

## Hydrostatic

[Source intégrale](../lean/JanusAudit/Hydrostatic.lean)

- [`JanusAudit.hydrostatic_mass_substitution`](../lean/JanusAudit/Hydrostatic.lean#L31)

EPJC 84:1226 (2024), publisher PDF p.20, (117),(119). rho is constant. Physical domain R>0, 0<=r<=R, G>0,rho>=0,c>0; theorems use weaker explicit conditions. p(R)=0 is an added boundary hypothesis, not quoted from this page. Conditional calculation only: no derivation from field equations, control of the Newtonian limit, proper volume, metric identification, unit formalization or empirical validation. For real G,rho,c,r with c!=0 and r!=0, replaces the integral-defined geometricMass using the proved (117) and establishes equality of the two printed right-hand sides of (119).

- [`JanusAudit.hydrostatic_gradient_eq`](../lean/JanusAudit/Hydrostatic.lean#L38)

EPJC 84:1226 (2024), publisher PDF p.20, (117),(119). rho is constant. Physical domain R>0, 0<=r<=R, G>0,rho>=0,c>0; theorems use weaker explicit conditions. p(R)=0 is an added boundary hypothesis, not quoted from this page. Conditional calculation only: no derivation from field equations, control of the Newtonian limit, proper volume, metric identification, unit formalization or empirical validation. For real G,rho,c,r with c!=0 and r!=0, simplifies the mass-based right-hand side of (119) to -(4*pi*G*rho^2/3)*r.

- [`JanusAudit.newtonianPressure_hasDerivAt`](../lean/JanusAudit/Hydrostatic.lean#L48)

EPJC 84:1226 (2024), publisher PDF p.20, (117),(119). rho is constant. Physical domain R>0, 0<=r<=R, G>0,rho>=0,c>0; theorems use weaker explicit conditions. p(R)=0 is an added boundary hypothesis, not quoted from this page. Conditional calculation only: no derivation from field equations, control of the Newtonian limit, proper volume, metric identification, unit formalization or empirical validation. For all real G,rho,R,r, differentiates the derived polynomial newtonianPressure=(2*pi*G*rho^2/3)*(R^2-r^2) and obtains -(4*pi*G*rho^2/3)*r. This polynomial is a derived result, not a quotation of (119).

- [`JanusAudit.newtonianPressure_surface`](../lean/JanusAudit/Hydrostatic.lean#L57)

EPJC 84:1226 (2024), publisher PDF p.20, (117),(119). rho is constant. Physical domain R>0, 0<=r<=R, G>0,rho>=0,c>0; theorems use weaker explicit conditions. p(R)=0 is an added boundary hypothesis, not quoted from this page. Conditional calculation only: no derivation from field equations, control of the Newtonian limit, proper volume, metric identification, unit formalization or empirical validation. For all real G,rho,R, checks the added boundary condition newtonianPressure(G,rho,R,R)=0.

- [`JanusAudit.hydrostatic_gradient_integral`](../lean/JanusAudit/Hydrostatic.lean#L61)

EPJC 84:1226 (2024), publisher PDF p.20, (117),(119). rho is constant. Physical domain R>0, 0<=r<=R, G>0,rho>=0,c>0; theorems use weaker explicit conditions. p(R)=0 is an added boundary hypothesis, not quoted from this page. Conditional calculation only: no derivation from field equations, control of the Newtonian limit, proper volume, metric identification, unit formalization or empirical validation. For all real G,rho,r,R, computes the oriented integral from r to R of -(4*pi*G*rho^2/3)*s as -newtonianPressure(G,rho,R,r).

- [`JanusAudit.pressure_eq_of_hydrostatic`](../lean/JanusAudit/Hydrostatic.lean#L68)

EPJC 84:1226 (2024), publisher PDF p.20, (117),(119). rho is constant. Physical domain R>0, 0<=r<=R, G>0,rho>=0,c>0; theorems use weaker explicit conditions. p(R)=0 is an added boundary hypothesis, not quoted from this page. Conditional calculation only: no derivation from field equations, control of the Newtonian limit, proper volume, metric identification, unit formalization or empirical validation. Assumes c!=0, p continuous on [0,R], the first equality of (119) as HasDerivAt on (0,R) with integral-defined geometricMass, p(R)=0, and r in [0,R]. Proves p(r)=(2*pi*G*rho^2/3)*(R^2-r^2) by the fundamental theorem of calculus. No derivative or singular quotient assumed at the center; continuity fixes p(0). Existence of admissible r implies R>=0; R=0 is trivial. Does not assume the integrated formula.

## StaticMetrics

[Source intégrale](../lean/JanusAudit/StaticMetrics.lean)

- [`JanusAudit.static_determinant`](../lean/JanusAudit/StaticMetrics.lean#L21)

EPJC 84:1226 (2024), p.19 (110a-b),(111); stationarity claim p.17 (101)-(104), coupling orientation p.20 (124). Déterminant de la matrice de (110), tous paramètres réels ; réutilisé pour les deux métriques. Common coordinates, s=sin(theta). Derived matrix result only; no field equations, Newtonian error control, unit typing or empirical validation.

- [`JanusAudit.static_determinant_neg`](../lean/JanusAudit/StaticMetrics.lean#L27)

EPJC 84:1226 (2024), p.19 (110a-b),(111); stationarity claim p.17 (101)-(104), coupling orientation p.20 (124). Déterminant strictement négatif si r≠0 et s≠0, donc non nul. Common coordinates, s=sin(theta). Derived matrix result only; no field equations, Newtonian error control, unit typing or empirical validation.

- [`JanusAudit.static_determinant_ratio`](../lean/JanusAudit/StaticMetrics.lean#L34)

EPJC 84:1226 (2024), p.19 (110a-b),(111); stationarity claim p.17 (101)-(104), coupling orientation p.20 (124). D/D̄=exp Δ, avec r≠0 et s≠0 communs. Common coordinates, s=sin(theta). Derived matrix result only; no field equations, Newtonian error control, unit typing or empirical validation.

- [`JanusAudit.static_abs_determinant_ratio`](../lean/JanusAudit/StaticMetrics.lean#L43)

EPJC 84:1226 (2024), p.19 (110a-b),(111); stationarity claim p.17 (101)-(104), coupling orientation p.20 (124). Même résultat pour les valeurs absolues, mêmes hypothèses. Common coordinates, s=sin(theta). Derived matrix result only; no field equations, Newtonian error control, unit typing or empirical validation.

- [`JanusAudit.static_volume_ratio`](../lean/JanusAudit/StaticMetrics.lean#L55)

EPJC 84:1226 (2024), p.19 (110a-b),(111); stationarity claim p.17 (101)-(104), coupling orientation p.20 (124). Q=exp(Δ/2), r≠0 et s≠0. Common coordinates, s=sin(theta). Derived matrix result only; no field equations, Newtonian error control, unit typing or empirical validation.

- [`JanusAudit.static_volume_ratio_reciprocal`](../lean/JanusAudit/StaticMetrics.lean#L65)

EPJC 84:1226 (2024), p.19 (110a-b),(111); stationarity claim p.17 (101)-(104), coupling orientation p.20 (124). Échanger les métriques donne Q⁻¹, mêmes hypothèses. Common coordinates, s=sin(theta). Derived matrix result only; no field equations, Newtonian error control, unit typing or empirical validation.

- [`JanusAudit.static_volume_ratio_eq_iff`](../lean/JanusAudit/StaticMetrics.lean#L75)

EPJC 84:1226 (2024), p.19 (110a-b),(111); stationarity claim p.17 (101)-(104), coupling orientation p.20 (124). Quatre fonctions radiales arbitraires, deux rayons non nuls, s≠0 commun : égalité des Q si et seulement si égalité des Δ. Aucune dérivabilité requise. Common coordinates, s=sin(theta). Derived matrix result only; no field equations, Newtonian error control, unit typing or empirical validation.

- [`JanusAudit.static_witness_time_independent`](../lean/JanusAudit/StaticMetrics.lean#L92)

EPJC 84:1226 (2024), p.19 (110a-b),(111); stationarity claim p.17 (101)-(104), coupling orientation p.20 (124). Pour tous L,t₁,t₂,r,s, la même famille de matrices a la même valeur aux deux temps. Common coordinates, s=sin(theta). Derived matrix result only; no field equations, Newtonian error control, unit typing or empirical validation.

- [`JanusAudit.static_witness_ratio`](../lean/JanusAudit/StaticMetrics.lean#L96)

EPJC 84:1226 (2024), p.19 (110a-b),(111); stationarity claim p.17 (101)-(104), coupling orientation p.20 (124). Q=1+(r/L)² pour ν=2 log(1+(r/L)²), λ=ν̄=λ̄=0, r≠0,s≠0. Lean autorise formellement L=0 par division totalisée ; l'interprétation physique et les deux lemmes suivants imposent L>0. Common coordinates, s=sin(theta). Derived matrix result only; no field equations, Newtonian error control, unit typing or empirical validation.

- [`JanusAudit.static_witness_values`](../lean/JanusAudit/StaticMetrics.lean#L105)

EPJC 84:1226 (2024), p.19 (110a-b),(111); stationarity claim p.17 (101)-(104), coupling orientation p.20 (124). L>0, s=1 : Q(L)=2 et Q(2L)=5 ; les rayons sont réguliers. Common coordinates, s=sin(theta). Derived matrix result only; no field equations, Newtonian error control, unit typing or empirical validation.

- [`JanusAudit.static_witness_not_constant`](../lean/JanusAudit/StaticMetrics.lean#L113)

EPJC 84:1226 (2024), p.19 (110a-b),(111); stationarity claim p.17 (101)-(104), coupling orientation p.20 (124). L>0 : il n'existe aucun C tel que Q(r)=C pour tout r>0 sur s=1. Common coordinates, s=sin(theta). Derived matrix result only; no field equations, Newtonian error control, unit typing or empirical validation.

## WeightedConservation

[Source intégrale](../lean/JanusAudit/WeightedConservation.lean)

- [`JanusAudit.radial_volume_factor_eq`](../lean/JanusAudit/WeightedConservation.lean#L21)

Derived obligation from EPJC 84:1226 (2024), p.17 (101)-(104), p.19 (110)-(114), p.20 (123)-(124). Equality with the already computed determinant ratio on r≠0, s≠0; Q orientation (114)/(124).

- [`JanusAudit.radial_volume_factor_pos`](../lean/JanusAudit/WeightedConservation.lean#L27)

Derived obligation from EPJC 84:1226 (2024), p.17 (101)-(104), p.19 (110)-(114), p.20 (123)-(124). Exponential Q is strictly positive for all real inputs; extension at r=0 is not a determinant quotient there.

- [`JanusAudit.radial_volume_factor_hasDerivAt`](../lean/JanusAudit/WeightedConservation.lean#L30)

Derived obligation from EPJC 84:1226 (2024), p.17 (101)-(104), p.19 (110)-(114), p.20 (123)-(124). Four HasDerivAt assumptions at r imply the derivative of exp(Delta/2); no conservation assumed.

- [`JanusAudit.radial_volume_logDeriv`](../lean/JanusAudit/WeightedConservation.lean#L39)

Derived obligation from EPJC 84:1226 (2024), p.17 (101)-(104), p.19 (110)-(114), p.20 (123)-(124). Four DifferentiableAt assumptions at r imply Q derivative divided by Q equals Delta derivative/2.

- [`JanusAudit.radial_connection_from_metric_jet`](../lean/JanusAudit/WeightedConservation.lean#L69)

Derived obligation from EPJC 84:1226 (2024), p.17 (101)-(104), p.19 (110)-(114), p.20 (123)-(124). Algebraic evaluation of diagonal metric first-jet quotients at r≠0,s≠0 gives Gamma vector (dn/2,dl/2,1/r,1/r). Geometric Levi-Civita interpretation and jet identification not formalized.

- [`JanusAudit.weighted_radial_divergence_eq`](../lean/JanusAudit/WeightedConservation.lean#L88)

Derived obligation from EPJC 84:1226 (2024), p.17 (101)-(104), p.19 (110)-(114), p.20 (123)-(124). HasDerivAt Q and Pr, Q(r)≠0: reduced coordinate expression equals -Q times anisotropic residual. E,Pt,dn,dl are point values. Formal equality also at totalized r=0; geometric scope only r>0 and sin(theta)≠0.

- [`JanusAudit.weighted_radial_conservation_iff`](../lean/JanusAudit/WeightedConservation.lean#L100)

Derived obligation from EPJC 84:1226 (2024), p.17 (101)-(104), p.19 (110)-(114), p.20 (123)-(124). Same hypotheses: vanishing reduced coordinate radial divergence iff anisotropic residual vanishes. No tensor bundle or field equation proof; geometry only on regular chart.

- [`JanusAudit.weighted_isotropic_conservation_iff`](../lean/JanusAudit/WeightedConservation.lean#L108)

Derived obligation from EPJC 84:1226 (2024), p.17 (101)-(104), p.19 (110)-(114), p.20 (123)-(124). Same hypotheses and Pt=P(r): reduced radial divergence vanishes iff dP=-dn(E+P)/2-P*dQ/Q. For (123), dn=barred nu derivative, P=-epsilon*p; separate conservation is not deduced.

- [`JanusAudit.static_volume_ratio_hasDerivAt`](../lean/JanusAudit/WeightedConservation.lean#L51)

EPJC 84:1226 (2024), p.19 (110)-(111), p.20 (124). Four HasDerivAt assumptions, r≠0 and fixed s≠0. Derivative of determinant-defined Q obtained by equality to exp(Delta/2) on a neighbourhood avoiding zero. No claim at centre, no conservation or field equations.

- [`JanusAudit.barred_interaction_conservation_iff`](../lean/JanusAudit/WeightedConservation.lean#L120)

Derived from EPJC 84:1226 (2024), p.19 (110),(114), p.20 (123)-(124). HasDerivAt Q,p and Q(r) nonzero. Substitute mixed P=-epsilon*p, E=rho*c^2 with barred metric derivative dnb. Reduced radial conservation iff epsilon*dp=dnb*(rho*c^2-epsilon*p)/2-epsilon*p*dQ/Q. No division by epsilon or c, including epsilon=0. Coordinate expression only; no field equation or matter derivation. Geometric interpretation only on regular spherical chart r>0, sin(theta) nonzero.

- [`JanusAudit.barred_pressure_scaled_of_conservation`](../lean/JanusAudit/WeightedConservation.lean#L132)

Derived from EPJC 84:1226 (2024), p.19 (110),(114), p.20 (123)-(124). Same derivative hypotheses and reduced barred radial conservation, plus epsilon nonzero and c nonzero: dp/c^2=dnb/(2*epsilon)*(rho-epsilon*p/c^2)-(p/c^2)*dQ/Q. Conditional identity; no derivation of (125), no epsilon limit or field solution. Geometric interpretation only on regular spherical chart r>0, sin(theta) nonzero.

## FirstIntegral

[Source intégrale](../lean/JanusAudit/FirstIntegral.lean)

- [`JanusAudit.dust_energy_hasDerivAt`](../lean/JanusAudit/FirstIntegral.lean#L25)

Derived obligation from EPJC 84:1226 (2024), p.16 (94),(96a). Pointwise consequence of a(x)^2*acc=K: HasDerivAt a v(x) and HasDerivAt v acc, a(x) nonzero imply derivative zero of v^2+2K/a. K is a constant real parameter; v may vanish. Derivatives in x^0. Conditional scalar analysis only; SI consistency, full cosmology, proper time, redshift and H(z) not established. Historical comparison only: ASS 363:139 (2018), Appendix A pp.5-6 (9)-(22); conventions not identified.

- [`JanusAudit.dust_energy_constant`](../lean/JanusAudit/FirstIntegral.lean#L39)

Derived obligation from EPJC 84:1226 (2024), p.16 (94),(96a). On any convex real set s, HasDerivAt a v and HasDerivAt v acc at each point, a nonzero and a^2*acc=K imply equality of v^2+2K/a at any two points of s. No division by v; no existence of ODE solutions. Derivatives in x^0. Conditional scalar analysis only; SI consistency, full cosmology, proper time, redshift and H(z) not established. Historical comparison only: ASS 363:139 (2018), Appendix A pp.5-6 (9)-(22); conventions not identified.

- [`JanusAudit.dust_first_integral_on_Ioo`](../lean/JanusAudit/FirstIntegral.lean#L59)

Derived obligation from EPJC 84:1226 (2024), p.16 (94),(96a). On a nonempty open interval (l,r), a>0, a and deriv a differentiable at every point, and a^2*deriv(deriv a)=K imply existence of C=(deriv a(x0))^2+2K/a(x0) with (deriv a)^2=C-2K/a everywhere. Includes turning points; no converse. Derivatives in x^0. Conditional scalar analysis only; SI consistency, full cosmology, proper time, redshift and H(z) not established. Historical comparison only: ASS 363:139 (2018), Appendix A pp.5-6 (9)-(22); conventions not identified.

- [`JanusAudit.dust_first_integral_product`](../lean/JanusAudit/FirstIntegral.lean#L78)

Derived converse audit of EPJC 84:1226 (2024), PDF p.16 (94),(96a), not a printed converse. Real coordinate x^0; K,C arbitrary constant reals. a is represented by an ambient real function with hypotheses only on the open interval I=(l,r); no endpoint or exterior condition. No ODE premise. Given a>0, differentiability of a and deriv a, and (deriv a)^2=C-2K/a throughout I, proves deriv a(x)*(a(x)^2*deriv(deriv a)(x)-K)=0 at each x in I. Such x implies l<r. Stationary points are retained; continuity of a second derivative and density are not needed. Conditional scalar mathematics only; no physical parameter identification, SI consistency, change of time, cosmological branch, redshift, H(z) or empirical validation.

- [`JanusAudit.dust_first_integral_converse_at`](../lean/JanusAudit/FirstIntegral.lean#L101)

Derived converse audit of EPJC 84:1226 (2024), PDF p.16 (94),(96a), not a printed converse. Real coordinate x^0; K,C arbitrary constant reals. a is represented by an ambient real function with hypotheses only on the open interval I=(l,r); no endpoint or exterior condition. No ODE premise. Under the same positivity, twice differentiability and first-integral premises on I, and deriv a(x)!=0 at x in I, proves a(x)^2*deriv(deriv a)(x)=K. The cancellation is confined to a nonstationary point. Conditional scalar mathematics only; no physical parameter identification, SI consistency, change of time, cosmological branch, redshift, H(z) or empirical validation.

- [`JanusAudit.dust_first_integral_converse_on_Ioo`](../lean/JanusAudit/FirstIntegral.lean#L114)

Derived converse audit of EPJC 84:1226 (2024), PDF p.16 (94),(96a), not a printed converse. Real coordinate x^0; K,C arbitrary constant reals. a is represented by an ambient real function with hypotheses only on the open interval I=(l,r); no endpoint or exterior condition. No ODE premise. For l<r, a>0 and a,deriv a differentiable on I, assumes the first integral, ContinuousOn (deriv (deriv a)) I and I subset closure {x in I | deriv a(x)!=0}. Proves a^2*deriv(deriv a)=K at every point of I, including stationary points, by continuity. The density is relative to I, not all real numbers. Conditional scalar mathematics only; no physical parameter identification, SI consistency, change of time, cosmological branch, redshift, H(z) or empirical validation.

- [`JanusAudit.dust_first_integral_constant_counterexample`](../lean/JanusAudit/FirstIntegral.lean#L135)

Derived converse audit of EPJC 84:1226 (2024), PDF p.16 (94),(96a), not a printed converse. Real coordinate x^0; K,C arbitrary constant reals. a is represented by an ambient real function with hypotheses only on the open interval I=(l,r); no endpoint or exterior condition. No ODE premise. For any l<r, the explicit a(x)=1, K=1, C=2 has positivity, twice differentiability, continuous second derivative and the first integral on I. The ODE fails at every point, and its universal assertion on I is false. The nonempty interval is used to refute that universal assertion. This counterexample fails the density hypothesis. Conditional scalar mathematics only; no physical parameter identification, SI consistency, change of time, cosmological branch, redshift, H(z) or empirical validation.

## TimeChange

[Source intégrale](../lean/JanusAudit/TimeChange.lean)

- [`JanusAudit.time_change_first_hasDerivAt`](../lean/JanusAudit/TimeChange.lean#L20)

Derived clock-change obligation motivated by EPJC 84:1226 (2024), PDF p.16 (92a),(94),(96a). H,q definitions compared with ASS 363:139 (2018), corrected June 2018 PDF p.5 (12), DOI 10.1007/s10509-018-3365-3; historical PDF SHA256 f68fece1b103e0ef7757cd0e4c509425562cf5055285fbfd7358a2b4561f26c9. Pointwise HasDerivAt a v at chi(t) and chi N at t imply derivative of a o chi is v*N; no inverse, positivity or ODE. Physical identification of K, units, conservation (94), redshift and H(z) remain open. Candidate pending independent reviews.

- [`JanusAudit.time_change_second_hasDerivAt`](../lean/JanusAudit/TimeChange.lean#L28)

Derived clock-change obligation motivated by EPJC 84:1226 (2024), PDF p.16 (92a),(94),(96a). H,q definitions compared with ASS 363:139 (2018), corrected June 2018 PDF p.5 (12), DOI 10.1007/s10509-018-3365-3; historical PDF SHA256 f68fece1b103e0ef7757cd0e4c509425562cf5055285fbfd7358a2b4561f26c9. For t in open (l,r), first derivative data for a at chi(s) and chi at s throughout (l,r), plus HasDerivAt v acc at chi(t) and N dN at t, prove HasDerivAt of the actual derivative of a o chi with value acc*N(t)^2+v(chi(t))*dN. Uses neighbourhood equality; no inverse or ODE. Physical identification of K, units, conservation (94), redshift and H(z) remain open. Candidate pending independent reviews.

- [`JanusAudit.time_change_hubble`](../lean/JanusAudit/TimeChange.lean#L63)

Derived clock-change obligation motivated by EPJC 84:1226 (2024), PDF p.16 (92a),(94),(96a). H,q definitions compared with ASS 363:139 (2018), corrected June 2018 PDF p.5 (12), DOI 10.1007/s10509-018-3365-3; historical PDF SHA256 f68fece1b103e0ef7757cd0e4c509425562cf5055285fbfd7358a2b4561f26c9. Pointwise first derivative data and a(chi(t)) nonzero give H_t=N*H_x. H is a defined quotient; time is not identified with observed proper time. Physical identification of K, units, conservation (94), redshift and H(z) remain open. Candidate pending independent reviews.

- [`JanusAudit.dust_time_change_acceleration`](../lean/JanusAudit/TimeChange.lean#L75)

Derived clock-change obligation motivated by EPJC 84:1226 (2024), PDF p.16 (92a),(94),(96a). H,q definitions compared with ASS 363:139 (2018), corrected June 2018 PDF p.5 (12), DOI 10.1007/s10509-018-3365-3; historical PDF SHA256 f68fece1b103e0ef7757cd0e4c509425562cf5055285fbfd7358a2b4561f26c9. Same interval and derivative data as second derivative theorem plus a(chi(t))^2*acc=K prove A^2*A_double_dot=K*N(t)^2+A^2*v(chi(t))*dN. K is an abstract real; no division or sign restriction. ODE is an explicit premise, not derived from field equations. Physical identification of K, units, conservation (94), redshift and H(z) remain open. Candidate pending independent reviews. acc denotes the derivative of auxiliary v; interpreting the premise as the original a ODE requires v=deriv a and differentiability of deriv a. Latest-support response: reports/research/20261125-time-change-32723f3/final-consolidation/response-to-supports.md.

- [`JanusAudit.time_change_deceleration`](../lean/JanusAudit/TimeChange.lean#L89)

Derived clock-change obligation motivated by EPJC 84:1226 (2024), PDF p.16 (92a),(94),(96a). H,q definitions compared with ASS 363:139 (2018), corrected June 2018 PDF p.5 (12), DOI 10.1007/s10509-018-3365-3; historical PDF SHA256 f68fece1b103e0ef7757cd0e4c509425562cf5055285fbfd7358a2b4561f26c9. Same interval and derivative data, v(chi(t)) and N(t) nonzero: actual composite q_t=-a*acc/v^2-a*dN/(v*N^2). Mathematical identity also permits a=0, while physical use requires a>0. Stationary and degenerate-clock points excluded. Physical identification of K, units, conservation (94), redshift and H(z) remain open. Candidate pending independent reviews.

- [`JanusAudit.time_change_q_invariant_iff`](../lean/JanusAudit/TimeChange.lean#L108)

Derived clock-change obligation motivated by EPJC 84:1226 (2024), PDF p.16 (92a),(94),(96a). H,q definitions compared with ASS 363:139 (2018), corrected June 2018 PDF p.5 (12), DOI 10.1007/s10509-018-3365-3; historical PDF SHA256 f68fece1b103e0ef7757cd0e4c509425562cf5055285fbfd7358a2b4561f26c9. Scalar corollary of the preceding differential formula: a,v,N nonzero imply q_x-a*dN/(v*N^2)=q_x iff dN=0. No derivative or global affine conclusion encoded in this algebraic statement. Physical identification of K, units, conservation (94), redshift and H(z) remain open. Candidate pending independent reviews.

- [`JanusAudit.time_change_nonlinear_counterexample`](../lean/JanusAudit/TimeChange.lean#L125)

Derived clock-change obligation motivated by EPJC 84:1226 (2024), PDF p.16 (92a),(94),(96a). H,q definitions compared with ASS 363:139 (2018), corrected June 2018 PDF p.5 (12), DOI 10.1007/s10509-018-3365-3; historical PDF SHA256 f68fece1b103e0ef7757cd0e4c509425562cf5055285fbfd7358a2b4561f26c9. Exact scalar witness a(x)=x, chi(t)=t^2 at t=1: first clock derivative 2, composite second derivative 2, q_t=-1/2 while q_x=0. No field solution or empirical counterexample claimed. Physical identification of K, units, conservation (94), redshift and H(z) remain open. Candidate pending independent reviews.

- [`JanusAudit.time_change_second_deriv`](../lean/JanusAudit/TimeChange.lean#L47)

Derived from EPJC 84:1226 (2024), PDF p.16 (92a),(96a); clock comparison with ASS 363:139 (2018), PDF p.5 (12). For t in (l,r), a differentiable at chi(s) and chi differentiable at s for all s in the interval, deriv a differentiable at chi(t), deriv chi differentiable at t: the actual second derivative of a o chi is a_second(chi(t))*chi_prime(t)^2+a_prime(chi(t))*chi_second(t). No inverse, positivity or ODE required. This specializes the auxiliary derivative fields to actual derivatives. No field-equation derivation, unit identification, conservation or empirical validation. Candidate pending independent reviews.

## DustConstraints

[Source intégrale](../lean/JanusAudit/DustConstraints.lean)

- [`JanusAudit.dust_constraints_energy_deriv_zero`](../lean/JanusAudit/DustConstraints.lean#L25)

Derived C3 audit, EPJC 84:1226 (2024), publisher PDF p.16 (90),(92a),(94)-(96a); analytical source reports/research/20261126-positive-dust-clock-441e244/consolidation/physical-bridge.md C3. E means E_eff, not the published energy identified in (94); Derivatives use real x; identifying x with x^0 is conditional on a physical dictionary, not proper time. k and lam are constant reals. On open I=(l,r), a, deriv a and E differentiable at each point; 3*a*((deriv a)^2+k)=lam*E and 2*a*deriv(deriv a)+(deriv a)^2+k=0 throughout I; lam!=0. Proves deriv E(x)=0 for x in I by differentiating the temporal constraint. Neither positivity, E!=0, velocity!=0 nor the target ODE is assumed. No tensor reduction, total-dust material closure, identification E_eff=E_published, coupling normalization, unit calibration, (94) proof or empirical validation. Candidate pending independent reviews and coordinator admission.

- [`JanusAudit.dust_constraints_energy_constant`](../lean/JanusAudit/DustConstraints.lean#L56)

Derived C3 audit, EPJC 84:1226 (2024), publisher PDF p.16 (90),(92a),(94)-(96a); analytical source reports/research/20261126-positive-dust-clock-441e244/consolidation/physical-bridge.md C3. E means E_eff, not the published energy identified in (94); Derivatives use real x; identifying x with x^0 is conditional on a physical dictionary, not proper time. k and lam are constant reals. Same two interval constraints, lam!=0 and pointwise differentiability of a, deriv a, E. Proves E(x)=E(x0) for arbitrary x,x0 in I via the convex mean value bound. No conservation premise, endpoint condition or division by velocity. No tensor reduction, total-dust material closure, identification E_eff=E_published, coupling normalization, unit calibration, (94) proof or empirical validation. Candidate pending independent reviews and coordinator admission.

- [`JanusAudit.dust_constraints_acceleration`](../lean/JanusAudit/DustConstraints.lean#L79)

Derived C3 audit, EPJC 84:1226 (2024), publisher PDF p.16 (90),(92a),(94)-(96a); analytical source reports/research/20261126-positive-dust-clock-441e244/consolidation/physical-bridge.md C3. E means E_eff, not the published energy identified in (94); Derivatives use real x; identifying x with x^0 is conditional on a physical dictionary, not proper time. k and lam are constant reals. Pure scalar elimination from 3*a*(v^2+k)=lam*E and 2*a*acc+v^2+k=0: a^2*acc=-(lam*E)/6. Arbitrary real a,v,acc,E,k,lam, including zeros. No differentiability needed in this helper; the main theorem substitutes actual derivatives. No tensor reduction, total-dust material closure, identification E_eff=E_published, coupling normalization, unit calibration, (94) proof or empirical validation. Candidate pending independent reviews and coordinator admission.

- [`JanusAudit.dust_constraints_first_integral`](../lean/JanusAudit/DustConstraints.lean#L87)

Derived C3 audit, EPJC 84:1226 (2024), publisher PDF p.16 (90),(92a),(94)-(96a); analytical source reports/research/20261126-positive-dust-clock-441e244/consolidation/physical-bridge.md C3. E means E_eff, not the published energy identified in (94); Derivatives use real x; identifying x with x^0 is conditional on a physical dictionary, not proper time. k and lam are constant reals. Pure scalar temporal constraint 3*a*(v^2+k)=lam*E and a!=0 give v^2=-k-2*(-lam*E/6)/a. No ODE, conservation, sign of E or nonzero velocity assumed. Global constant K is supplied only after the separate constancy proof. No tensor reduction, total-dust material closure, identification E_eff=E_published, coupling normalization, unit calibration, (94) proof or empirical validation. Candidate pending independent reviews and coordinator admission.

- [`JanusAudit.dust_constraints_constant_selection`](../lean/JanusAudit/DustConstraints.lean#L95)

Derived C3 audit, EPJC 84:1226 (2024), publisher PDF p.16 (90),(92a),(94)-(96a); analytical source reports/research/20261126-positive-dust-clock-441e244/consolidation/physical-bridge.md C3. E means E_eff, not the published energy identified in (94); Derivatives use real x; identifying x with x^0 is conditional on a physical dictionary, not proper time. k and lam are constant reals. Given a!=0, the temporal constraint and v^2=C-2*(-lam*E/6)/a at a single point, proves C=-k. The value of C is not a premise; the preceding theorem already constructs the first integral. No velocity cancellation. No tensor reduction, total-dust material closure, identification E_eff=E_published, coupling normalization, unit calibration, (94) proof or empirical validation. Candidate pending independent reviews and coordinator admission.

- [`JanusAudit.dust_constraints_C3_on_Ioo`](../lean/JanusAudit/DustConstraints.lean#L104)

Derived C3 audit, EPJC 84:1226 (2024), publisher PDF p.16 (90),(92a),(94)-(96a); analytical source reports/research/20261126-positive-dust-clock-441e244/consolidation/physical-bridge.md C3. E means E_eff, not the published energy identified in (94); Derivatives use real x; identifying x with x^0 is conditional on a physical dictionary, not proper time. k and lam are constant reals. Full requested theorem: l<r, a>0 on I=(l,r), ContDiffOn R 2 a I, ContDiffOn R 1 E I, constant k,lam with lam!=0, and both constraints on I. Proves deriv E=0 and existence of E0,K with K=-lam*E0/6, E=E0, a^2*deriv(deriv a)=K, (deriv a)^2=-k-2*K/a, and uniqueness C=-k for any first-integral constant on I. Derivatives are actual deriv values. No conservation or ODE premise; stationary and E=0 cases included; no endpoint/exterior conditions. No tensor reduction, total-dust material closure, identification E_eff=E_published, coupling normalization, unit calibration, (94) proof or empirical validation. Candidate pending independent reviews and coordinator admission.

## FLRWCurvature

[Source intégrale](../lean/JanusAudit/FLRWCurvature.lean)

- [`JanusAudit.flrw_inverse_mul`](../lean/JanusAudit/FLRWCurvature.lean#L43)

Derived coordinate calculation from EPJC 84:1226 (2024), p.16 (92a); convention R_mn=partial_i Gamma^i_mn-partial_n Gamma^i_mi+Gamma^i_ij Gamma^j_mn-Gamma^i_nj Gamma^j_mi. Inverse matrix times metric equals identity; a,u,s,1-k*u^2 nonzero. Algebraic identity. No tensor-bundle/covariance construction, complete Ricci or Einstein tensor, derivation of DustConstraints, matter closure, E_eff=E(94), units, clock identification or empirical validation. New independent reviews and admission pending.

- [`JanusAudit.flrw_christoffel_eq`](../lean/JanusAudit/FLRWCurvature.lean#L52)

Derived coordinate calculation from EPJC 84:1226 (2024), p.16 (92a); convention R_mn=partial_i Gamma^i_mn-partial_n Gamma^i_mi+Gamma^i_ij Gamma^j_mn-Gamma^i_nj Gamma^j_mi. All 64 coordinate Christoffel entries evaluated from the explicit metric first jet; a,u,s,1-k*u^2 nonzero. Actual-derivative identification supplied separately by flrw_metric_partial. No tensor-bundle/covariance construction, complete Ricci or Einstein tensor, derivation of DustConstraints, matter closure, E_eff=E(94), units, clock identification or empirical validation. New independent reviews and admission pending.

- [`JanusAudit.flrw_metric_time_hasDerivAt`](../lean/JanusAudit/FLRWCurvature.lean#L62)

Derived coordinate calculation from EPJC 84:1226 (2024), p.16 (92a); convention R_mn=partial_i Gamma^i_mn-partial_n Gamma^i_mi+Gamma^i_ij Gamma^j_mn-Gamma^i_nj Gamma^j_mi. Actual time derivative of each metric entry under HasDerivAt a v x. u,k,s fixed; no regularity assumption needed for the purely time-dependent totalized rational expression. No tensor-bundle/covariance construction, complete Ricci or Einstein tensor, derivation of DustConstraints, matter closure, E_eff=E(94), units, clock identification or empirical validation. New independent reviews and admission pending.

- [`JanusAudit.flrw_metric_radial_hasDerivAt`](../lean/JanusAudit/FLRWCurvature.lean#L74)

Derived coordinate calculation from EPJC 84:1226 (2024), p.16 (92a); convention R_mn=partial_i Gamma^i_mn-partial_n Gamma^i_mi+Gamma^i_ij Gamma^j_mn-Gamma^i_nj Gamma^j_mi. Actual radial derivative of each metric entry at 1-k*u^2 != 0, with a,k,s fixed. No tensor-bundle/covariance construction, complete Ricci or Einstein tensor, derivation of DustConstraints, matter closure, E_eff=E(94), units, clock identification or empirical validation. New independent reviews and admission pending.

- [`JanusAudit.flrw_metric_angular_hasDerivAt`](../lean/JanusAudit/FLRWCurvature.lean#L88)

Derived coordinate calculation from EPJC 84:1226 (2024), p.16 (92a); convention R_mn=partial_i Gamma^i_mn-partial_n Gamma^i_mi+Gamma^i_ij Gamma^j_mn-Gamma^i_nj Gamma^j_mi. Actual theta derivative of each metric entry with sin(theta) and cos(theta), a,u,k fixed. No tensor-bundle/covariance construction, complete Ricci or Einstein tensor, derivation of DustConstraints, matter closure, E_eff=E(94), units, clock identification or empirical validation. New independent reviews and admission pending.

- [`JanusAudit.flrw_metric_partial`](../lean/JanusAudit/FLRWCurvature.lean#L105)

Derived coordinate calculation from EPJC 84:1226 (2024), p.16 (92a); convention R_mn=partial_i Gamma^i_mn-partial_n Gamma^i_mi+Gamma^i_ij Gamma^j_mn-Gamma^i_nj Gamma^j_mi. All four coordinate partial derivatives equal the metric jet. DifferentiableAt a at x^0 and 1-k*u^2 != 0. Phi derivative is zero. No tensor-bundle/covariance construction, complete Ricci or Einstein tensor, derivation of DustConstraints, matter closure, E_eff=E(94), units, clock identification or empirical validation. New independent reviews and admission pending.

- [`JanusAudit.flrw_connection_from_metric`](../lean/JanusAudit/FLRWCurvature.lean#L131)

Derived coordinate calculation from EPJC 84:1226 (2024), p.16 (92a); convention R_mn=partial_i Gamma^i_mn-partial_n Gamma^i_mi+Gamma^i_ij Gamma^j_mn-Gamma^i_nj Gamma^j_mi. Full coordinate connection equals the computed table, using actual partial derivatives, verified inverse, DifferentiableAt a, and nonzero a,u,sin(theta),1-k*u^2. No tensor-bundle/covariance construction, complete Ricci or Einstein tensor, derivation of DustConstraints, matter closure, E_eff=E(94), units, clock identification or empirical validation. New independent reviews and admission pending.

- [`JanusAudit.flrw_ricci00`](../lean/JanusAudit/FLRWCurvature.lean#L162)

Derived coordinate calculation from EPJC 84:1226 (2024), p.16 (92a); convention R_mn=partial_i Gamma^i_mn-partial_n Gamma^i_mi+Gamma^i_ij Gamma^j_mn-Gamma^i_nj Gamma^j_mi. Coordinate Ricci contraction R00=-3*w/a from the computed connection field, with HasDerivAt a v, HasDerivAt (deriv a) w, a!=0. Actual coordinate derivatives, declared Ricci sign. Geometric interpretation restricted to the regular chart. No tensor-bundle/covariance construction, complete Ricci or Einstein tensor, derivation of DustConstraints, matter closure, E_eff=E(94), units, clock identification or empirical validation. New independent reviews and admission pending.

- [`JanusAudit.flrw_ricci11`](../lean/JanusAudit/FLRWCurvature.lean#L175)

Derived coordinate calculation from EPJC 84:1226 (2024), p.16 (92a); convention R_mn=partial_i Gamma^i_mn-partial_n Gamma^i_mi+Gamma^i_ij Gamma^j_mn-Gamma^i_nj Gamma^j_mi. Coordinate radial Ricci contraction R11=(a*w+2*v^2+2*k)/(1-k*u^2), with HasDerivAt a v, HasDerivAt (deriv a) w and nonzero a,u,1-k*u^2. Geometric interpretation also requires sin(theta)!=0. No tensor-bundle/covariance construction, complete Ricci or Einstein tensor, derivation of DustConstraints, matter closure, E_eff=E(94), units, clock identification or empirical validation. New independent reviews and admission pending.

## FLRWLocal

[Source intégrale](../lean/JanusAudit/FLRWLocal.lean)

- [`JanusAudit.flrw_partial_congr`](../lean/JanusAudit/FLRWLocal.lean#L11)

Derived from EPJC 84:1226 (2024), p.16 (92a). Coordinate partial derivatives preserve neighbourhood equality; proved using continuity of coordinate updates and EventuallyEq.deriv_eq. No geometric regularity required for this congruence lemma. Explicit C3 Ricci convention; +--- interpretation requires 1-k*u^2>0. No complete Ricci computation, Einstein, dust constraints derivation, matter closure, empirical validation or manifold/covariance proof.

- [`JanusAudit.flrw_ricci_from_metric_eq`](../lean/JanusAudit/FLRWLocal.lean#L36)

Derived from EPJC 84:1226 (2024), p.16 (92a). Ricci of the metric-derived connection equals Ricci of the explicit connection for every pair of indices. hreg assumes differentiability of a and nonzero a,u,sin(theta),1-k*u^2 on a neighbourhood. No connection or curvature identity is assumed. Explicit C3 Ricci convention; +--- interpretation requires 1-k*u^2>0. No complete Ricci computation, Einstein, dust constraints derivation, matter closure, empirical validation or manifold/covariance proof.

- [`JanusAudit.flrw_metric_ricci00`](../lean/JanusAudit/FLRWLocal.lean#L53)

Derived from EPJC 84:1226 (2024), p.16 (92a). R00=-3*w/a for the metric-derived connection. hreg assumes neighbourhood differentiability and regularity; HasDerivAt a v and HasDerivAt (deriv a) w at the point. No ODE or matter premise. Explicit C3 Ricci convention; +--- interpretation requires 1-k*u^2>0. No complete Ricci computation, Einstein, dust constraints derivation, matter closure, empirical validation or manifold/covariance proof.

- [`JanusAudit.flrw_metric_ricci11`](../lean/JanusAudit/FLRWLocal.lean#L62)

Derived from EPJC 84:1226 (2024), p.16 (92a). R11=(a*w+2*v^2+2*k)/(1-k*u^2) for the metric-derived connection under the same neighbourhood regularity and two actual derivative hypotheses. No ODE or matter premise. Explicit C3 Ricci convention; +--- interpretation requires 1-k*u^2>0. No complete Ricci computation, Einstein, dust constraints derivation, matter closure, empirical validation or manifold/covariance proof.

## FLRWRegularity

[Source intégrale](../lean/JanusAudit/FLRWRegularity.lean)

- [`JanusAudit.flrw_regular_nhds_of_differentiableOn_Ioo`](../lean/JanusAudit/FLRWRegularity.lean#L23)

Derived audit obligation from Petit, Margnat, Zejli, EPJC 84:1226 (2024), p.16 (92a), DOI 10.1140/epjc/s10052-024-13569-w. DifferentiableOn a on open I, p0 in I and four pointwise nonvanishing assumptions imply neighbourhood differentiability and the four nonvanishing conditions. This auxiliary theorem needs only differentiability, not C2. No connection or curvature equality is assumed. Local coordinate result; C2 is an audit assumption, not printed on p.16. No assumption outside I=(l,r), no division by a_prime. Pointwise a,u,sin(theta),D=1-k*u^2 are nonzero. Lorentzian +--- interpretation requires D>0 separately. No complete Ricci/Einstein, covariance, matter closure, E_eff=E(94), physical clock/units identification or empirical validation.

- [`JanusAudit.flrw_metric_ricci00_of_contDiffOn_Ioo`](../lean/JanusAudit/FLRWRegularity.lean#L47)

Derived audit obligation from Petit, Margnat, Zejli, EPJC 84:1226 (2024), p.16 (92a), DOI 10.1140/epjc/s10052-024-13569-w. ContDiffOn real 2 a on open I and p0 in I construct hreg and both HasDerivAt premises, then apply flrw_metric_ricci00. R00=-3*deriv(deriv a)(p0)/a(p0), for the metric-derived connection with the declared Ricci sign. No hreg, curvature identity, ODE or matter premise is assumed. Local coordinate result; C2 is an audit assumption, not printed on p.16. No assumption outside I=(l,r), no division by a_prime. Pointwise a,u,sin(theta),D=1-k*u^2 are nonzero. Lorentzian +--- interpretation requires D>0 separately. No complete Ricci/Einstein, covariance, matter closure, E_eff=E(94), physical clock/units identification or empirical validation.

- [`JanusAudit.flrw_metric_ricci11_of_contDiffOn_Ioo`](../lean/JanusAudit/FLRWRegularity.lean#L64)

Derived audit obligation from Petit, Margnat, Zejli, EPJC 84:1226 (2024), p.16 (92a), DOI 10.1140/epjc/s10052-024-13569-w. Same local C2 and nonvanishing assumptions construct hreg and both actual derivatives, then apply flrw_metric_ricci11. R11=(a(p0)*deriv(deriv a)(p0)+2*(deriv a(p0))^2+2*k)/D with the declared Ricci sign. No hreg, curvature identity, ODE or matter premise is assumed. Local coordinate result; C2 is an audit assumption, not printed on p.16. No assumption outside I=(l,r), no division by a_prime. Pointwise a,u,sin(theta),D=1-k*u^2 are nonzero. Lorentzian +--- interpretation requires D>0 separately. No complete Ricci/Einstein, covariance, matter closure, E_eff=E(94), physical clock/units identification or empirical validation.

## FLRWRicci22

[Source intégrale](../lean/JanusAudit/FLRWRicci22.lean)

- [`JanusAudit.flrw_ricci22_expansion_eq`](../lean/JanusAudit/FLRWRicci22.lean#L24)

Scalar rational identity for flrwRicci22Expansion, with independent real a,v,w,u,k,s,c and a,u,s,D=1-k*u^2 nonzero. No differentiation or curvature assertion in this lemma. Derived audit calculation from EPJC 84:1226 (2024), p.16 (92a), DOI 10.1140/epjc/s10052-024-13569-w; convention flrwCoordinateRicci. k is a constant real parameter. Stationary a_prime=0 allowed. D>0 separately required for +---. No complete Ricci/Einstein, covariance, matter closure, physical clock/units identification or empirical validation. Candidate pending independent reviews and coordinator admission.

- [`JanusAudit.flrw_ricci22_expansion_degenerate`](../lean/JanusAudit/FLRWRicci22.lean#L35)

Exact evaluation of the totalized scalar expression at a=u=k=s=1 and v=w=c=0: D=0 and value 3 instead of 2. Excludes dropping D!=0 in this scalar identity only; outside the metric chart, no physical counterexample. Derived audit calculation from EPJC 84:1226 (2024), p.16 (92a), DOI 10.1140/epjc/s10052-024-13569-w; convention flrwCoordinateRicci. k is a constant real parameter. Stationary a_prime=0 allowed. D>0 separately required for +---. No complete Ricci/Einstein, covariance, matter closure, physical clock/units identification or empirical validation. Candidate pending independent reviews and coordinator admission.

- [`JanusAudit.flrw_gamma022_hasDerivAt`](../lean/JanusAudit/FLRWRicci22.lean#L42)

Actual derivative of a(t)*deriv a(t)*u^2 at x under HasDerivAt a v x and HasDerivAt (deriv a) w x; no nonvanishing assumption. Derived audit calculation from EPJC 84:1226 (2024), p.16 (92a), DOI 10.1140/epjc/s10052-024-13569-w; convention flrwCoordinateRicci. k is a constant real parameter. Stationary a_prime=0 allowed. D>0 separately required for +---. No complete Ricci/Einstein, covariance, matter closure, physical clock/units identification or empirical validation. Candidate pending independent reviews and coordinator admission.

- [`JanusAudit.flrw_gamma122_hasDerivAt`](../lean/JanusAudit/FLRWRicci22.lean#L49)

Actual derivative of -u*(1-k*u^2) for any real k,u, including D=0 as polynomial algebra. Derived audit calculation from EPJC 84:1226 (2024), p.16 (92a), DOI 10.1140/epjc/s10052-024-13569-w; convention flrwCoordinateRicci. k is a constant real parameter. Stationary a_prime=0 allowed. D>0 separately required for +---. No complete Ricci/Einstein, covariance, matter closure, physical clock/units identification or empirical validation. Candidate pending independent reviews and coordinator admission.

- [`JanusAudit.flrw_gamma323_hasDerivAt`](../lean/JanusAudit/FLRWRicci22.lean#L57)

Actual derivative of cos(theta)/sin(theta) under sin(theta)!=0; sine and cosine are both differentiated. Derived audit calculation from EPJC 84:1226 (2024), p.16 (92a), DOI 10.1140/epjc/s10052-024-13569-w; convention flrwCoordinateRicci. k is a constant real parameter. Stationary a_prime=0 allowed. D>0 separately required for +---. No complete Ricci/Einstein, covariance, matter closure, physical clock/units identification or empirical validation. Candidate pending independent reviews and coordinator admission.

- [`JanusAudit.flrw_ricci22_derivative_sum`](../lean/JanusAudit/FLRWRicci22.lean#L64)

First derivative sum in coordinate R22, computed using the time and radial derivative lemmas under the two HasDerivAt assumptions. No nonvanishing premise needed for this sum. Derived audit calculation from EPJC 84:1226 (2024), p.16 (92a), DOI 10.1140/epjc/s10052-024-13569-w; convention flrwCoordinateRicci. k is a constant real parameter. Stationary a_prime=0 allowed. D>0 separately required for +---. No complete Ricci/Einstein, covariance, matter closure, physical clock/units identification or empirical validation. Candidate pending independent reviews and coordinator admission.

- [`JanusAudit.flrw_ricci22_trace_derivative`](../lean/JanusAudit/FLRWRicci22.lean#L75)

Second unsigned derivative sum in coordinate R22 equals the quotient derivative of cos/sin, requiring sin(theta)!=0; subtracted by the Ricci convention. Derived audit calculation from EPJC 84:1226 (2024), p.16 (92a), DOI 10.1140/epjc/s10052-024-13569-w; convention flrwCoordinateRicci. k is a constant real parameter. Stationary a_prime=0 allowed. D>0 separately required for +---. No complete Ricci/Einstein, covariance, matter closure, physical clock/units identification or empirical validation. Candidate pending independent reviews and coordinator admission.

- [`JanusAudit.flrw_ricci22_product_sum`](../lean/JanusAudit/FLRWRicci22.lean#L85)

First quadratic contraction equals its uncancelled rational expression for arbitrary a,k,p. Denominators are not cancelled here; cancellation using D!=0 occurs in flrw_ricci22_expansion_eq. Derived audit calculation from EPJC 84:1226 (2024), p.16 (92a), DOI 10.1140/epjc/s10052-024-13569-w; convention flrwCoordinateRicci. k is a constant real parameter. Stationary a_prime=0 allowed. D>0 separately required for +---. No complete Ricci/Einstein, covariance, matter closure, physical clock/units identification or empirical validation. Candidate pending independent reviews and coordinator admission.

- [`JanusAudit.flrw_ricci22_cross_sum`](../lean/JanusAudit/FLRWRicci22.lean#L94)

Second unsigned quadratic contraction equals its uncancelled rational expression for arbitrary a,k,p; subtracted by the Ricci convention. Derived audit calculation from EPJC 84:1226 (2024), p.16 (92a), DOI 10.1140/epjc/s10052-024-13569-w; convention flrwCoordinateRicci. k is a constant real parameter. Stationary a_prime=0 allowed. D>0 separately required for +---. No complete Ricci/Einstein, covariance, matter closure, physical clock/units identification or empirical validation. Candidate pending independent reviews and coordinator admission.

- [`JanusAudit.flrw_ricci22_eq_expansion`](../lean/JanusAudit/FLRWRicci22.lean#L104)

Actual coordinate Ricci22 equals flrwRicci22Expansion under two HasDerivAt assumptions and sin(theta)!=0, by the four sums. This bridge does not yet cancel a,u,D. Derived audit calculation from EPJC 84:1226 (2024), p.16 (92a), DOI 10.1140/epjc/s10052-024-13569-w; convention flrwCoordinateRicci. k is a constant real parameter. Stationary a_prime=0 allowed. D>0 separately required for +---. No complete Ricci/Einstein, covariance, matter closure, physical clock/units identification or empirical validation. Candidate pending independent reviews and coordinator admission.

- [`JanusAudit.flrw_ricci22`](../lean/JanusAudit/FLRWRicci22.lean#L118)

Coordinate R22=(a*w+2*v^2+2*k)*u^2 under HasDerivAt a v, HasDerivAt (deriv a) w and nonzero a,u,sin(theta),D. Computed contraction; no isotropy premise. Derived audit calculation from EPJC 84:1226 (2024), p.16 (92a), DOI 10.1140/epjc/s10052-024-13569-w; convention flrwCoordinateRicci. k is a constant real parameter. Stationary a_prime=0 allowed. D>0 separately required for +---. No complete Ricci/Einstein, covariance, matter closure, physical clock/units identification or empirical validation. Candidate pending independent reviews and coordinator admission.

- [`JanusAudit.flrw_metric_ricci22`](../lean/JanusAudit/FLRWRicci22.lean#L128)

Metric-derived R22=(a*w+2*v^2+2*k)*u^2 under neighbourhood differentiability and nonvanishing a,u,sin(theta),D, plus the two pointwise HasDerivAt premises. Reuses the proved neighbourhood transfer. Derived audit calculation from EPJC 84:1226 (2024), p.16 (92a), DOI 10.1140/epjc/s10052-024-13569-w; convention flrwCoordinateRicci. k is a constant real parameter. Stationary a_prime=0 allowed. D>0 separately required for +---. No complete Ricci/Einstein, covariance, matter closure, physical clock/units identification or empirical validation. Candidate pending independent reviews and coordinator admission.

- [`JanusAudit.flrw_metric_ricci22_of_contDiffOn_Ioo`](../lean/JanusAudit/FLRWRicci22.lean#L139)

Metric-derived R22=(a*a_second+2*a_prime^2+2*k)*u^2 under ContDiffOn real 2 a on Ioo l r, p0 in Ioo l r, and pointwise nonzero a,u,sin(theta),D. Constructs neighbourhood data and both actual derivatives; no regularity assumed outside I. Derived audit calculation from EPJC 84:1226 (2024), p.16 (92a), DOI 10.1140/epjc/s10052-024-13569-w; convention flrwCoordinateRicci. k is a constant real parameter. Stationary a_prime=0 allowed. D>0 separately required for +---. No complete Ricci/Einstein, covariance, matter closure, physical clock/units identification or empirical validation. Candidate pending independent reviews and coordinator admission.

## FLRWRicci22Witness

[Source intégrale](../lean/JanusAudit/FLRWRicci22Witness.lean)

- [`JanusAudit.support_ricci22_effective_degenerate`](../lean/JanusAudit/FLRWRicci22Witness.lean#L25)

Exact evaluation flrwCoordinateRicci (fun _ => 1) 1 ![0,1,pi/2,0] 2 2 = 3. Reception of the named archived support result, using the unsimplified Ricci22 bridge and explicit constant derivatives. Audit construction associated with EPJC 84:1226 (2024), p.16 (92a), DOI 10.1140/epjc/s10052-024-13569-w. Here D=0: totalized coordinate expression only, not regular metric curvature. The regular scalar RHS would be 2. Not a counterexample to the published k=-1 dust branch (95). No R33, complete Ricci/Einstein, material closure or empirical validation. Candidate pending fresh independent reviews and coordinator admission.

## FLRWVolume

[Source intégrale](../lean/JanusAudit/FLRWVolume.lean)

- [`JanusAudit.flrw_volume_factor_eq_abs_cube`](../lean/JanusAudit/FLRWVolume.lean#L24)

Contract A: sqrt(abs(det M_b)/abs(det M_a))=abs(b/a)^3 under a,u,s,D=1-k*u^2 nonzero, common coordinates and curvature. b may be zero. The factor is defined from determinants. Derived from determinant matrices of (92a-b), EPJC 84:1226 (2024), p.16; scalar factor only of (90), common curvature as in (95). s=sin(theta). D>0 is additionally required for +---. Printed discrepancy (93) preserved. No complete field equations, conservation, matter closure, clocks or empirical validation. Candidate pending final reviews and coordinator admission.

- [`JanusAudit.flrw_volume_factor_pos`](../lean/JanusAudit/FLRWVolume.lean#L33)

Contract B: under A and b nonzero, the factor is strictly positive. Derived from determinant matrices of (92a-b), EPJC 84:1226 (2024), p.16; scalar factor only of (90), common curvature as in (95). s=sin(theta). D>0 is additionally required for +---. Printed discrepancy (93) preserved. No complete field equations, conservation, matter closure, clocks or empirical validation. Candidate pending final reviews and coordinator admission.

- [`JanusAudit.flrw_volume_factor_eq_cube`](../lean/JanusAudit/FLRWVolume.lean#L41)

Contract C: under a,b positive and u,s,D nonzero, the factor equals (b/a)^3; positivity follows separately from B. Derived from determinant matrices of (92a-b), EPJC 84:1226 (2024), p.16; scalar factor only of (90), common curvature as in (95). s=sin(theta). D>0 is additionally required for +---. Printed discrepancy (93) preserved. No complete field equations, conservation, matter closure, clocks or empirical validation. Candidate pending final reviews and coordinator admission.

- [`JanusAudit.flrw_volume_opposite_sign_witness`](../lean/JanusAudit/FLRWVolume.lean#L49)

Exact regular witness a=1,b=-1,u=s=1,k=0: factor=1 but signed cube=-1. Algebraic sign extension, not positive-scale physical ansatz. Derived from determinant matrices of (92a-b), EPJC 84:1226 (2024), p.16; scalar factor only of (90), common curvature as in (95). s=sin(theta). D>0 is additionally required for +---. Printed discrepancy (93) preserved. No complete field equations, conservation, matter closure, clocks or empirical validation. Candidate pending final reviews and coordinator admission.

- [`JanusAudit.flrw_volume_zero_witnesses`](../lean/JanusAudit/FLRWVolume.lean#L56)

Exact witnesses: a=u=s=1,k=0,b=0 gives factor=0; a=b=s=1,k=0,u=0 gives factor=0 though scale cube=1. Zero scales or u are outside nondegenerate metric interpretation; totalized division only. Derived from determinant matrices of (92a-b), EPJC 84:1226 (2024), p.16; scalar factor only of (90), common curvature as in (95). s=sin(theta). D>0 is additionally required for +---. Printed discrepancy (93) preserved. No complete field equations, conservation, matter closure, clocks or empirical validation. Candidate pending final reviews and coordinator admission.

- [`JanusAudit.flrw_volume_distinct_curvature_witness`](../lean/JanusAudit/FLRWVolume.lean#L63)

Exact regular witness a=b=u=s=1,k=0,kbar=-1: absolute determinant quotient=1/2, unlike the sixth power 1. Shows common curvature cannot simply be dropped. Derived from determinant matrices of (92a-b), EPJC 84:1226 (2024), p.16; scalar factor only of (90), common curvature as in (95). s=sin(theta). D>0 is additionally required for +---. Printed discrepancy (93) preserved. No complete field equations, conservation, matter closure, clocks or empirical validation. Candidate pending final reviews and coordinator admission.

## FLRWNegativeVolume

[Source intégrale](../lean/JanusAudit/FLRWNegativeVolume.lean)

- [`JanusAudit.flrw_field_negative_volume_factor`](../lean/JanusAudit/FLRWNegativeVolume.lean#L26)

Direct specialization of existing M2 contracts A/B/C with old a=b and old b=a. qMinus is defined as sqrt(abs(det M_a)/abs(det M_b)), the scalar factor only of (91), EPJC 84:1226 (2024), publisher PDF p.16, DOI 10.1140/epjc/s10052-024-13569-w, matrices (92a-b), common curvature as in (95). Given real a,b,u,k,s with b,u,s,D=1-k*u^2 nonzero: qMinus=abs(a/b)^3; if also a!=0 then qMinus>0; if a,b>0 then qMinus=(a/b)^3. a is unbarred, b barred, s=sin(theta); common coordinate basis and unit time-time entries. a=0 retained only algebraically, not as a nondegenerate metric. D>0 additionally required for +---. No conclusion for distinct curvatures or variable lapse. Printed discrepancy (93) preserved and not used. No full field equation, tensor identification, coupling or kappa sign, conservation (94), material closure, clock calibration or empirical validation. One bundled adapter, not a new generalization. Candidate pending independent applicability reviews and coordinator admission.

## FLRWDivergence

[Source intégrale](../lean/JanusAudit/FLRWDivergence.lean)

- [`JanusAudit.flrw_isotropic_partial_time`](../lean/JanusAudit/FLRWDivergence.lean#L39)

Actual coordinate partial derivatives: sum_mu partial_mu S^mu_0 = eps_prime under HasDerivAt eps, with S mixed homogeneous diag(eps,-P,-P,-P). No P derivative or metric premise. Derived audit result from EPJC 84:1226 (2024), publisher PDF p.16 (92a); mixed isotropic source is an audit ansatz. D>0 additionally required for +---; a>0 for physical scale. No identification with matter or energy (94), no covariance formalization or empirical validation. Candidate pending two fresh independent reviews and explicit admission.

- [`JanusAudit.flrw_isotropic_gamma_time`](../lean/JanusAudit/FLRWDivergence.lean#L47)

Full double finite sum of the two connection terms equals 3*(v/a)*(eps+P). Algebraic helper using flrwGamma; totalized division at a=0 has no regular metric interpretation. Historical tested subcalculation reused, not a new discovery. Derived audit result from EPJC 84:1226 (2024), publisher PDF p.16 (92a); mixed isotropic source is an audit ansatz. D>0 additionally required for +---; a>0 for physical scale. No identification with matter or energy (94), no covariance formalization or empirical validation. Candidate pending two fresh independent reviews and explicit admission.

- [`JanusAudit.flrw_isotropic_divergence_time_from_metric`](../lean/JanusAudit/FLRWDivergence.lean#L56)

Full coordinate (1,1) divergence from flrwConnectionFromMetric and actual partial derivatives equals eps_prime+3*(a_prime/a)*(eps+P). HasDerivAt a and eps at p0 and nonzero a(p0),p1,sin(p2),D=1-k*(p1)^2. No conservation premise, Friedmann equations, P derivative or a second derivative. Derived audit result from EPJC 84:1226 (2024), publisher PDF p.16 (92a); mixed isotropic source is an audit ansatz. D>0 additionally required for +---; a>0 for physical scale. No identification with matter or energy (94), no covariance formalization or empirical validation. Candidate pending two fresh independent reviews and explicit admission.

- [`JanusAudit.flrw_isotropic_energy_balance`](../lean/JanusAudit/FLRWDivergence.lean#L71)

HasDerivAt of a^3*eps with derivative a^3*D0-3*a^2*a_prime*P from the full metric divergence. Same pointwise derivatives and regular chart as the bridge. No conservation assumed; pressure work retained. Derived audit result from EPJC 84:1226 (2024), publisher PDF p.16 (92a); mixed isotropic source is an audit ansatz. D>0 additionally required for +---; a>0 for physical scale. No identification with matter or energy (94), no covariance formalization or empirical validation. Candidate pending two fresh independent reviews and explicit admission.

- [`JanusAudit.flrw_dust_divergence_iff_energy_deriv_zero`](../lean/JanusAudit/FLRWDivergence.lean#L85)

For identically zero P, full temporal metric divergence vanishes iff deriv(a^3*eps)=0, under pointwise differentiability of a,eps and the regular chart. a_prime=0 allowed; does not infer P=0 from constancy. Derived audit result from EPJC 84:1226 (2024), publisher PDF p.16 (92a); mixed isotropic source is an audit ansatz. D>0 additionally required for +---; a>0 for physical scale. No identification with matter or energy (94), no covariance formalization or empirical validation. Candidate pending two fresh independent reviews and explicit admission.

- [`JanusAudit.flrw_dust_divergence_iff_energy_constant_on_Ioo`](../lean/JanusAudit/FLRWDivergence.lean#L100)

For identically zero P on a nonempty open interval Ioo(l,r) with basepoint x0, temporal metric divergence vanishes everywhere iff a^3*eps equals its value at x0 everywhere. Pointwise differentiability and nonzero a on I; fixed regular u,theta,k. Mean value theorem and local equality on the open interval; no endpoint or expansion nonvanishing assumptions. Derived audit result from EPJC 84:1226 (2024), publisher PDF p.16 (92a); mixed isotropic source is an audit ansatz. D>0 additionally required for +---; a>0 for physical scale. No identification with matter or energy (94), no covariance formalization or empirical validation. Candidate pending two fresh independent reviews and explicit admission.

- [`JanusAudit.flrw_radiation_pressure_witness`](../lean/JanusAudit/FLRWDivergence.lean#L135)

Exact functional witness a(t)=t, eps(t)=1/t^4, P(t)=eps(t)/3, k=0. At every p with p0,p1,sin(p2) nonzero: D0=0 and deriv(t^3/t^4)=-1/t^2 !=0. Physical scale interpretation restricted to t>0. Temporal component only; no field equation solution claimed. Derived audit result from EPJC 84:1226 (2024), publisher PDF p.16 (92a); mixed isotropic source is an audit ansatz. D>0 additionally required for +---; a>0 for physical scale. No identification with matter or energy (94), no covariance formalization or empirical validation. Candidate pending two fresh independent reviews and explicit admission.

- [`JanusAudit.flrw_static_pressure_witness`](../lean/JanusAudit/FLRWDivergence.lean#L159)

Exact static witness a=eps=P=1,k=0 on regular spatial chart: D0=0, deriv(a^3*eps)=0 and P=1!=0. Energy constancy with zero temporal divergence does not imply dust. No field equations imposed. Derived audit result from EPJC 84:1226 (2024), publisher PDF p.16 (92a); mixed isotropic source is an audit ansatz. D>0 additionally required for +---; a>0 for physical scale. No identification with matter or energy (94), no covariance formalization or empirical validation. Candidate pending two fresh independent reviews and explicit admission.

## StaticConnection

[Source intégrale](../lean/JanusAudit/StaticConnection.lean)

- [`JanusAudit.static_inverse_mul`](../lean/JanusAudit/StaticConnection.lean#L40)

Derived from EPJC 84:1226 (2024), p.19 (110a), p.20 (116)-(117); coordinates x0,r,theta,phi; +--- on regular chart. Ricci convention explicitly defined in staticRicciOf. Coordinate formulas, no manifold/covariance or physical validation. r!=0, s!=0; proves the displayed diagonal inverse times the unchanged metric equals identity.

- [`JanusAudit.static_christoffel_eq`](../lean/JanusAudit/StaticConnection.lean#L48)

Derived from EPJC 84:1226 (2024), p.19 (110a), p.20 (116)-(117); coordinates x0,r,theta,phi; +--- on regular chart. Ricci convention explicitly defined in staticRicciOf. Coordinate formulas, no manifold/covariance or physical validation. r!=0, s!=0; computes all 64 connection coefficients from inverse and first-jet table. Actual derivative identification is proved separately.

- [`JanusAudit.static_metric_radial_hasDerivAt`](../lean/JanusAudit/StaticConnection.lean#L56)

Derived from EPJC 84:1226 (2024), p.19 (110a), p.20 (116)-(117); coordinates x0,r,theta,phi; +--- on regular chart. Ricci convention explicitly defined in staticRicciOf. Coordinate formulas, no manifold/covariance or physical validation. HasDerivAt nu n r and lambda l r; proves every radial metric-entry derivative, without assuming jet values.

- [`JanusAudit.static_metric_angular_hasDerivAt`](../lean/JanusAudit/StaticConnection.lean#L68)

Derived from EPJC 84:1226 (2024), p.19 (110a), p.20 (116)-(117); coordinates x0,r,theta,phi; +--- on regular chart. Ricci convention explicitly defined in staticRicciOf. Coordinate formulas, no manifold/covariance or physical validation. All real nu,lambda,r,theta; proves every angular metric-entry derivative using actual sine derivatives.

- [`JanusAudit.static_metric_partial`](../lean/JanusAudit/StaticConnection.lean#L79)

Derived from EPJC 84:1226 (2024), p.19 (110a), p.20 (116)-(117); coordinates x0,r,theta,phi; +--- on regular chart. Ricci convention explicitly defined in staticRicciOf. Coordinate formulas, no manifold/covariance or physical validation. DifferentiableAt nu and lambda at r; all coordinate partials of the metric equal the first-jet table. Time and azimuth derivatives vanish.

- [`JanusAudit.static_connection_from_metric`](../lean/JanusAudit/StaticConnection.lean#L106)

Derived from EPJC 84:1226 (2024), p.19 (110a), p.20 (116)-(117); coordinates x0,r,theta,phi; +--- on regular chart. Ricci convention explicitly defined in staticRicciOf. Coordinate formulas, no manifold/covariance or physical validation. Differentiability at r, r!=0, sin(theta)!=0; all connection entries computed directly from actual metric partial derivatives equal the evaluated table.

## StaticEinstein

[Source intégrale](../lean/JanusAudit/StaticEinstein.lean)

- [`JanusAudit.static_geometric_mass_hasDerivAt`](../lean/JanusAudit/StaticEinstein.lean#L31)

Derived from EPJC 84:1226 (2024), p.19 (110a), p.20 (116)-(117); coordinates x0,r,theta,phi; +--- on regular chart. Ricci convention explicitly defined in staticRicciOf. Coordinate formulas, no manifold/covariance or physical validation. HasDerivAt lambda l r; derives m_geo prime=(1-exp(-lambda)+r*exp(-lambda)*l)/2 for m_geo=r*(1-exp(-lambda))/2. No identification with the integral geometricMass.

- [`JanusAudit.static_einstein_gamma`](../lean/JanusAudit/StaticEinstein.lean#L39)

Derived from EPJC 84:1226 (2024), p.19 (110a), p.20 (116)-(117); coordinates x0,r,theta,phi; +--- on regular chart. Ricci convention explicitly defined in staticRicciOf. Coordinate formulas, no manifold/covariance or physical validation. Actual derivatives nu prime=n, lambda prime=l, nu second=nn at r; r!=0, sin(theta)!=0. Contracts coordinate Ricci of computed Gamma into E00 mixed and derives (1-exp(-lambda))/r^2+exp(-lambda)*l/r. No curvature value is assumed.

- [`JanusAudit.static_ricci_from_metric_eq`](../lean/JanusAudit/StaticEinstein.lean#L61)

Derived from EPJC 84:1226 (2024), p.19 (110a), p.20 (116)-(117); coordinates x0,r,theta,phi; +--- on regular chart. Ricci convention explicitly defined in staticRicciOf. Coordinate formulas, no manifold/covariance or physical validation. Neighbourhood differentiability of nu,lambda and nonvanishing r,sin(theta); transfers the full coordinate Ricci formula from actual metric connection to computed Gamma using proved eventual equality, including differentiated terms.

- [`JanusAudit.static_einstein_from_metric`](../lean/JanusAudit/StaticEinstein.lean#L81)

Derived from EPJC 84:1226 (2024), p.19 (110a), p.20 (116)-(117); coordinates x0,r,theta,phi; +--- on regular chart. Ricci convention explicitly defined in staticRicciOf. Coordinate formulas, no manifold/covariance or physical validation. Open J, r in J, nu and lambda C2 on J, r>0 and 0<theta<pi. Builds regular neighbourhood and proves mixed temporal Einstein from the actual metric equals (1-exp(-lambda))/r^2+exp(-lambda)*lambda prime/r.

- [`JanusAudit.static_einstein_eq_mass_deriv`](../lean/JanusAudit/StaticEinstein.lean#L113)

Derived from EPJC 84:1226 (2024), p.19 (110a), p.20 (116)-(117); coordinates x0,r,theta,phi; +--- on regular chart. Ricci convention explicitly defined in staticRicciOf. Coordinate formulas, no manifold/covariance or physical validation. Open J, r in J, nu and lambda C2 on J, r>0 and 0<theta<pi. Actual metric Einstein equals 2*deriv staticGeometricMass/r^2. Neither Einstein nor its value is an assumption; central condition, coupling and identification with (117) remain open.

## StaticEinsteinWitness

[Source intégrale](../lean/JanusAudit/StaticEinsteinWitness.lean)

- [`JanusAudit.static_einstein_constant_witness`](../lean/JanusAudit/StaticEinsteinWitness.lean#L13)

Exact audit witness derived from EPJC 84:1226 (2024), p.19 (110a), p.20 (116), not printed in the article. Constants nu=log 4, lambda=log 2; r>0 and 0<theta<pi. Uses actual metric connection and the declared Ricci convention. Proves Ricci00=0, mixed Einstein00=1/(2*r^2), exp(nu)*mixed Einstein00=2/r^2 and m_geo=r/4. The third expression represents covariant temporal Einstein on this diagonal metric; no separate covariant tensor field is constructed. No matter equation, angular-freezing mutation, central regularity, identification with (117) or empirical claim.

## FLRWRicciCompletion

[Source intégrale](../lean/JanusAudit/FLRWRicciCompletion.lean)

- [`JanusAudit.flrw_ricci_offDiagonal`](../lean/JanusAudit/FLRWRicciCompletion.lean#L20)

All twelve off-diagonal entries of flrwCoordinateRicci vanish by expansion of the connection and actual coordinate partial derivatives. No differentiability hypothesis is required for the table identity with totalized derivatives/division; geometric interpretation only after the regular-neighbourhood metric bridge. Audit derivation from EPJC 84:1226 (2024), p.16 (92a), not printed as Ricci in the source. Necessary step towards p.17 (97); NOT a Bianchi proof or new formula coverage. Signature +--- additionally requires D>0. No Einstein contraction, divergence, matter equation, separate conservation, covariance or empirical validation. Candidate awaiting two independent reviews and coordinator admission.

- [`JanusAudit.flrw_ricci33`](../lean/JanusAudit/FLRWRicciCompletion.lean#L29)

R33=(a*w+2*v^2+2*k)*u^2*sin(theta)^2 derived from the coordinate connection, with HasDerivAt a v, HasDerivAt (deriv a) w at x0; a(x0), u, sin(theta), D=1-k*u^2 nonzero. Angular derivatives are included. No division by a prime. Audit derivation from EPJC 84:1226 (2024), p.16 (92a), not printed as Ricci in the source. Necessary step towards p.17 (97); NOT a Bianchi proof or new formula coverage. Signature +--- additionally requires D>0. No Einstein contraction, divergence, matter equation, separate conservation, covariance or empirical validation. Candidate awaiting two independent reviews and coordinator admission.

- [`JanusAudit.flrw_metric_ricci_matrix_of_contDiffOn_Ioo`](../lean/JanusAudit/FLRWRicciCompletion.lean#L51)

Full Ricci from the metric equals diag(-3*a_second/a, K/D, K*u^2, K*u^2*sin(theta)^2), K=a*a_second+2*a_prime^2+2*k. Requires a C2 on I=(l,r), x0 in I, and a(x0),u,sin(theta),D nonzero at the point. The regular neighbourhood is derived. Reuses existing 00/11/22 proofs and computes 33 and off-diagonal entries. Audit derivation from EPJC 84:1226 (2024), p.16 (92a), not printed as Ricci in the source. Necessary step towards p.17 (97); NOT a Bianchi proof or new formula coverage. Signature +--- additionally requires D>0. No Einstein contraction, divergence, matter equation, separate conservation, covariance or empirical validation. Candidate awaiting two independent reviews and coordinator admission.

## FLRWEinstein

[Source intégrale](../lean/JanusAudit/FLRWEinstein.lean)

- [`JanusAudit.flrw_scalar_from_metric_of_contDiffOn_Ioo`](../lean/JanusAudit/FLRWEinstein.lean#L33)

Actual double contraction of flrwRicciFromMetric with flrwInverse: R=-6*(a*a_second+a_prime^2+k)/a^2. No scalar curvature value is assumed. Derived prerequisite toward eq-2024-bianchi, EPJC 84:1226 (2024), p.16 (92a), p.17 (97); not a verification of (97). a C2 on I=(l,r), p0 in I, k constant real, a(p0),u,sin(theta),D=1-k*u^2 nonzero. Ricci convention flrwRicciFromMetric. No condition a_prime!=0, field equation, matter or conservation. Lorentzian +--- additionally requires D>0; physical a>0 is separate. No general covariance, barred-sector instantiation, separate conservation or empirical conclusion. Candidate and reuse applicability pending two fresh independent reviews.

- [`JanusAudit.flrw_einstein_mixed_from_metric_of_contDiffOn_Ioo`](../lean/JanusAudit/FLRWEinstein.lean#L47)

All sixteen mixed Einstein entries obtained by raising the first Ricci index and subtracting half the proved scalar times Kronecker delta: diag(e,s,s,s), e=3*(a_prime^2+k)/a^2, s=(2*a*a_second+a_prime^2+k)/a^2. Isotropy and the diagonal values are conclusions. Derived prerequisite toward eq-2024-bianchi, EPJC 84:1226 (2024), p.16 (92a), p.17 (97); not a verification of (97). a C2 on I=(l,r), p0 in I, k constant real, a(p0),u,sin(theta),D=1-k*u^2 nonzero. Ricci convention flrwRicciFromMetric. No condition a_prime!=0, field equation, matter or conservation. Lorentzian +--- additionally requires D>0; physical a>0 is separate. No general covariance, barred-sector instantiation, separate conservation or empirical conclusion. Candidate and reuse applicability pending two fresh independent reviews.

- [`JanusAudit.flrw_einstein_mixed_eventuallyEq_of_contDiffOn_Ioo`](../lean/JanusAudit/FLRWEinstein.lean#L67)

Neighbourhood equality of the metric-derived mixed Einstein field and its proved isotropic diagonal, using continuity and the open time interval. Provides a valid premise for later partial-derivative transfer; no Einstein derivative or divergence is proved. Derived prerequisite toward eq-2024-bianchi, EPJC 84:1226 (2024), p.16 (92a), p.17 (97); not a verification of (97). a C2 on I=(l,r), p0 in I, k constant real, a(p0),u,sin(theta),D=1-k*u^2 nonzero. Ricci convention flrwRicciFromMetric. No condition a_prime!=0, field equation, matter or conservation. Lorentzian +--- additionally requires D>0; physical a>0 is separate. No general covariance, barred-sector instantiation, separate conservation or empirical conclusion. Candidate and reuse applicability pending two fresh independent reviews.

## FLRWEinsteinDivergence

[Source intégrale](../lean/JanusAudit/FLRWEinsteinDivergence.lean)

- [`JanusAudit.flrw_einstein_divergence_time_from_metric_of_contDiffOn_Ioo`](../lean/JanusAudit/FLRWEinsteinDivergence.lean#L35)

Only `D0[G](p)`=0 for G=flrwEinsteinMixedFromMetric, with the full coordinate (1,1) divergence using flrwConnectionFromMetric from (92a), EPJC 84:1226 (2024) p.16, a local prerequisite for (97) p.17. Requires a C2 on Ioo(l,r), p0 inside, k constant real, a(p0),p1,sin(p2),1-k*(p1)^2 nonzero. Derives neighbourhood diagonal identification and transfers actual temporal-column partials; uses P=-s and derives the energy-entry derivative, without assuming isotropy, conservation or field equations. No a_prime nonvanishing or third derivative needed. D>0 additionally required for +---, a>0 for physical scale. Spatial components, general covariance and index reconciliation with printed (97), barred sector and separate matter conservation remain open. No empirical validation. Candidate awaiting two fresh independent reviews and coordinator admission.

- [`JanusAudit.flrw_einstein_divergence_space_from_metric_of_contDiffOn_Ioo`](../lean/JanusAudit/FLRWEinsteinDivergence.lean#L86)

All three spatial components D_i[G]=0 for i!=0: prove HasDerivAt with derivative zero for every contracted spatial-column restriction by neighbourhood equality and local constancy, then cancel the difference of both complete connection sums (neither sum is generally zero). Source: EPJC 84:1226 (2024), p.16 (92a), p.17 (97); metric-derived coordinate calculation. Requires a C2 on Ioo(l,r), p0 inside, k constant, a(p0),u,sin(theta),D=1-k*u^2 nonzero. No a_prime nonvanishing, C3, matter or field equation. D>0 additionally for +---; a>0 is a separate physical convention. No reconciliation with the printed all-lower indices, general covariance, barred sector, separate conservation or empirical validation. Candidate admission requires fresh full compilation and two independent reviews on identical sources and receipt. C2 supplies the contracted derivatives but does not assert that the full Einstein field is C1.

- [`JanusAudit.flrw_einstein_divergence_from_metric_of_contDiffOn_Ioo`](../lean/JanusAudit/FLRWEinsteinDivergence.lean#L155)

All four mixed coordinate divergence components vanish, combining the new spatial result with the unchanged integrated temporal theorem. Source: EPJC 84:1226 (2024), p.16 (92a), p.17 (97); metric-derived coordinate calculation. Requires a C2 on Ioo(l,r), p0 inside, k constant, a(p0),u,sin(theta),D=1-k*u^2 nonzero. No a_prime nonvanishing, C3, matter or field equation. D>0 additionally for +---; a>0 is a separate physical convention. No reconciliation with the printed all-lower indices, general covariance, barred sector, separate conservation or empirical validation. Candidate admission requires fresh full compilation and two independent reviews on identical sources and receipt. C2 supplies the contracted derivatives but does not assert that the full Einstein field is C1.

## FLRWIndexContraction

[Source intégrale](../lean/JanusAudit/FLRWIndexContraction.lean)

- [`JanusAudit.flrw_metric_coordinate_hasDerivAt`](../lean/JanusAudit/FLRWIndexContraction.lean#L37)

Actual metric coordinate HasDerivAt for every d,i,j; assumes DifferentiableAt a at p0 and D nonzero. Reuses existing time, radial and angular metric derivatives. Source: EPJC 84:1226 (2024), p.16 (92a), p.17 (97). Explicit normalization of ambiguous printed all-lower indices. Unless weaker assumptions are stated, a C2 on Ioo(l,r), p0 inside, k constant, a(p0),u,sin(theta),D nonzero. D>0 additionally for +---; physical a>0 separate. C2 ensures nonzero-weight derivatives only; full G C1 and tensor covariance are not asserted. No barred sector, separate matter conservation or empirical validation. Admission requires full fresh compilation and two independent reviews on identical sources and receipt.

- [`JanusAudit.flrw_covariant_contraction_lower_eq_mixed`](../lean/JanusAudit/FLRWIndexContraction.lean#L56)

For arbitrary mixed S, all sixteen own-row restrictions differentiable at the point, DifferentiableAt a at p0, and a(p0),u,sin(theta),D nonzero: contraction of the lowered field equals its mixed coordinate divergence. No C2 or interval hypothesis in this theorem. The product rule and the metric-derived connection prove the required contracted compatibility for arbitrary S; neither symmetry, conservation nor compatibility is assumed. Source: EPJC 84:1226 (2024), p.16 (92a), p.17 (97), DOI 10.1140/epjc/s10052-024-13569-w. Audit normalization of the printed lower indices, not a literal transcription. Coordinate contraction only; no full C1 Einstein tensor, general covariance, barred sector, separate matter conservation or empirical validation. Candidate awaiting two final independent reviews on fresh full receipt and identical sources.

- [`JanusAudit.flrw_einstein_lower_eq_ricci`](../lean/JanusAudit/FLRWIndexContraction.lean#L88)

Lowering the mixed metric-derived Einstein field equals R_mu_nu - (1/2) R g_mu_nu, under the four chart exclusions. Algebraic index identification, not a curvature computation. Source: EPJC 84:1226 (2024), p.16 (92a), p.17 (97). Explicit normalization of ambiguous printed all-lower indices. Unless weaker assumptions are stated, a C2 on Ioo(l,r), p0 inside, k constant, a(p0),u,sin(theta),D nonzero. D>0 additionally for +---; physical a>0 separate. C2 ensures nonzero-weight derivatives only; full G C1 and tensor covariance are not asserted. No barred sector, separate matter conservation or empirical validation. Admission requires full fresh compilation and two independent reviews on identical sources and receipt.

- [`JanusAudit.flrw_einstein_contracted_differentiable`](../lean/JanusAudit/FLRWIndexContraction.lean#L103)

C2 on Ioo(l,r) gives differentiability of all sixteen row-contracted Einstein restrictions, by neighbourhood identification; no temporal derivative of a spatial diagonal is required. Source: EPJC 84:1226 (2024), p.16 (92a), p.17 (97). Explicit normalization of ambiguous printed all-lower indices. Unless weaker assumptions are stated, a C2 on Ioo(l,r), p0 inside, k constant, a(p0),u,sin(theta),D nonzero. D>0 additionally for +---; physical a>0 separate. C2 ensures nonzero-weight derivatives only; full G C1 and tensor covariance are not asserted. No barred sector, separate matter conservation or empirical validation. Admission requires full fresh compilation and two independent reviews on identical sources and receipt.

- [`JanusAudit.flrw_einstein_covariant_contraction_eq_zero`](../lean/JanusAudit/FLRWIndexContraction.lean#L156)

For every nu, sum_mu,alpha g^(mu alpha) [partial_alpha G_mu_nu - sum_lam (Gamma^lam_alpha_mu G_lam_nu + Gamma^lam_alpha_nu G_mu_lam)] = 0, with G defined by first-index lowering and identified with Ricci-minus-half-scalar-metric. Uses the established mixed divergence; neither conservation nor field equations are premises. Source: EPJC 84:1226 (2024), p.16 (92a), p.17 (97). Explicit normalization of ambiguous printed all-lower indices. Unless weaker assumptions are stated, a C2 on Ioo(l,r), p0 inside, k constant, a(p0),u,sin(theta),D nonzero. D>0 additionally for +---; physical a>0 separate. C2 ensures nonzero-weight derivatives only; full G C1 and tensor covariance are not asserted. No barred sector, separate matter conservation or empirical validation. Admission requires full fresh compilation and two independent reviews on identical sources and receipt.

- [`JanusAudit.flrw_covariant_contraction_eq_diagonal`](../lean/JanusAudit/FLRWIndexContraction.lean#L191)

Algebraic equality of the totalized double-sum operator and its diagonal-support reduction, for arbitrary a,k,T,p,nu with no differentiability or nonvanishing hypotheses. Establishes support only, not existence of any missing derivative. Source: EPJC 84:1226 (2024), p.16 (92a), p.17 (97), DOI 10.1140/epjc/s10052-024-13569-w. Audit normalization of the printed lower indices, not a literal transcription. Coordinate contraction only; no full C1 Einstein tensor, general covariance, barred sector, separate matter conservation or empirical validation. Candidate awaiting two final independent reviews on fresh full receipt and identical sources.

- [`JanusAudit.flrw_einstein_covariant_eventuallyEq_lower`](../lean/JanusAudit/FLRWIndexContraction.lean#L201)

Einstein independently defined from Ricci minus half scalar times metric equals the lowered mixed field on a neighbourhood. Requires DifferentiableOn a on Ioo(l,r), p0 inside, k constant and a(p0),u,sin(theta),D nonzero; C2 is not required. Supplies the neighbourhood premise before differentiating the identification. Source: EPJC 84:1226 (2024), p.16 (92a), p.17 (97), DOI 10.1140/epjc/s10052-024-13569-w. Audit normalization of the printed lower indices, not a literal transcription. Coordinate contraction only; no full C1 Einstein tensor, general covariance, barred sector, separate matter conservation or empirical validation. Candidate awaiting two final independent reviews on fresh full receipt and identical sources.

- [`JanusAudit.flrw_einstein_covariant_contracted_hasDerivAt`](../lean/JanusAudit/FLRWIndexContraction.lean#L216)

HasDerivAt for every active coordinate restriction z -> Gcov(update p mu z)_mu_nu of the independent Ricci definition; derivative value is its coordinate partial. Proven by the metric product rule and neighbourhood transfer, not by totalization. Requires a C2 on Ioo(l,r), p0 inside, k constant, a(p0),u,sin(theta),D=1-k*u^2 nonzero. D>0 additionally for +---; a>0 a separate physical convention. No nonzero a_prime, field equation or conservation assumption. Source: EPJC 84:1226 (2024), p.16 (92a), p.17 (97), DOI 10.1140/epjc/s10052-024-13569-w. Audit normalization of the printed lower indices, not a literal transcription. Coordinate contraction only; no full C1 Einstein tensor, general covariance, barred sector, separate matter conservation or empirical validation. Candidate awaiting two final independent reviews on fresh full receipt and identical sources.

- [`JanusAudit.flrw_einstein_covariant_contraction_eq_mixed`](../lean/JanusAudit/FLRWIndexContraction.lean#L255)

The reduced covariant contraction of Einstein defined directly from Ricci equals the established full mixed coordinate divergence. Neighbourhood equality transfers only active partials. Compatibility is proved by the computed-connection bridge, not assumed. Requires a C2 on Ioo(l,r), p0 inside, k constant, a(p0),u,sin(theta),D=1-k*u^2 nonzero. D>0 additionally for +---; a>0 a separate physical convention. No nonzero a_prime, field equation or conservation assumption. Source: EPJC 84:1226 (2024), p.16 (92a), p.17 (97), DOI 10.1140/epjc/s10052-024-13569-w. Audit normalization of the printed lower indices, not a literal transcription. Coordinate contraction only; no full C1 Einstein tensor, general covariance, barred sector, separate matter conservation or empirical validation. Candidate awaiting two final independent reviews on fresh full receipt and identical sources.

- [`JanusAudit.flrw_einstein_from_ricci_contraction_eq_zero`](../lean/JanusAudit/FLRWIndexContraction.lean#L286)

Both the reduced covariant contraction and its totalized double-sum representation vanish for Einstein defined independently from Ricci. Reuses the existing mixed divergence; active derivatives exist by the separate HasDerivAt theorem. Requires a C2 on Ioo(l,r), p0 inside, k constant, a(p0),u,sin(theta),D=1-k*u^2 nonzero. D>0 additionally for +---; a>0 a separate physical convention. No nonzero a_prime, field equation or conservation assumption. Source: EPJC 84:1226 (2024), p.16 (92a), p.17 (97), DOI 10.1140/epjc/s10052-024-13569-w. Audit normalization of the printed lower indices, not a literal transcription. Coordinate contraction only; no full C1 Einstein tensor, general covariance, barred sector, separate matter conservation or empirical validation. Candidate awaiting two final independent reviews on fresh full receipt and identical sources.

## StaticMassCentral

[Source intégrale](../lean/JanusAudit/StaticMassCentral.lean)

- [`JanusAudit.static_mass_deriv_of_equation`](../lean/JanusAudit/StaticMassCentral.lean#L28)

Derives HasDerivAt m_geo (alpha*rho*c^2*r^2/2) on (0,R) from the explicit temporal Einstein equation, using the existing geometric contraction; nu,lambda C2 on (0,R). Source: Petit, Margnat and Zejli, EPJC 84:1226 (2024), p.19 (110a), p.20 (116)-(117), publisher PDF SHA256 40bb05a18a09b99901a64b885e298ae472a39aa4d59304402c3d5570024b71f2. Audit Ricci convention of StaticEinstein. Hypotheses are those listed in this individual scope; the material equation, central bound and calibration are not inferred from the source. Identification of alpha with published chi is open. The singular witness is constructed for this audit, not attributed to the publication. Candidate pending two independent post-compilation reviews; no physical validation.

- [`JanusAudit.static_mass_eq_constant_add`](../lean/JanusAudit/StaticMassCentral.lean#L50)

R>0, nu,lambda C2 on (0,R), explicit temporal equation imply existence of C with m_geo=C+alpha*rho*c^2*r^3/6. No central condition assumed. Source: Petit, Margnat and Zejli, EPJC 84:1226 (2024), p.19 (110a), p.20 (116)-(117), publisher PDF SHA256 40bb05a18a09b99901a64b885e298ae472a39aa4d59304402c3d5570024b71f2. Audit Ricci convention of StaticEinstein. Hypotheses are those listed in this individual scope; the material equation, central bound and calibration are not inferred from the source. Identification of alpha with published chi is open. The singular witness is constructed for this audit, not attributed to the publication. Candidate pending two independent post-compilation reviews; no physical validation.

- [`JanusAudit.static_mass_tendsto_zero_of_bound`](../lean/JanusAudit/StaticMassCentral.lean#L71)

A finite eventual upper bound B on exp(-lambda(r)) as r tends to 0 from the right implies m_geo tends to zero, by positivity and a squeeze argument. No field equation or continuity at zero assumed. Source: Petit, Margnat and Zejli, EPJC 84:1226 (2024), p.19 (110a), p.20 (116)-(117), publisher PDF SHA256 40bb05a18a09b99901a64b885e298ae472a39aa4d59304402c3d5570024b71f2. Audit Ricci convention of StaticEinstein. Hypotheses are those listed in this individual scope; the material equation, central bound and calibration are not inferred from the source. Identification of alpha with published chi is open. The singular witness is constructed for this audit, not attributed to the publication. Candidate pending two independent post-compilation reviews; no physical validation.

- [`JanusAudit.static_mass_constant_zero`](../lean/JanusAudit/StaticMassCentral.lean#L92)

R>0, m_geo=C+a*r^3 on (0,R), and finite eventual upper exponential bound imply C=0 by uniqueness of the derived right limit. This auxiliary result is composed with the independently proved primitive. Source: Petit, Margnat and Zejli, EPJC 84:1226 (2024), p.19 (110a), p.20 (116)-(117), publisher PDF SHA256 40bb05a18a09b99901a64b885e298ae472a39aa4d59304402c3d5570024b71f2. Audit Ricci convention of StaticEinstein. Hypotheses are those listed in this individual scope; the material equation, central bound and calibration are not inferred from the source. Identification of alpha with published chi is open. The singular witness is constructed for this audit, not attributed to the publication. Candidate pending two independent post-compilation reviews; no physical validation.

- [`JanusAudit.static_mass_eq_cubic_of_bound`](../lean/JanusAudit/StaticMassCentral.lean#L108)

R>0, nu,lambda C2, explicit temporal equation and finite eventual upper exponential bound imply m_geo=alpha*rho*c^2*r^3/6 on (0,R); no integral or central limit assumed. Source: Petit, Margnat and Zejli, EPJC 84:1226 (2024), p.19 (110a), p.20 (116)-(117), publisher PDF SHA256 40bb05a18a09b99901a64b885e298ae472a39aa4d59304402c3d5570024b71f2. Audit Ricci convention of StaticEinstein. Hypotheses are those listed in this individual scope; the material equation, central bound and calibration are not inferred from the source. Identification of alpha with published chi is open. The singular witness is constructed for this audit, not attributed to the publication. Candidate pending two independent post-compilation reviews; no physical validation.

- [`JanusAudit.static_mass_eq_geometricMass`](../lean/JanusAudit/StaticMassCentral.lean#L122)

Conditional equality with the integral geometricMass: previous closure assumptions, c nonzero, and alpha=8*pi*G/c^4. Reuses geometricMass_eq; no new integral calculation. G and rho signs are mathematically unnecessary; includes physical G>0,c>0,rho>=0. Source: Petit, Margnat and Zejli, EPJC 84:1226 (2024), p.19 (110a), p.20 (116)-(117), publisher PDF SHA256 40bb05a18a09b99901a64b885e298ae472a39aa4d59304402c3d5570024b71f2. Audit Ricci convention of StaticEinstein. Hypotheses are those listed in this individual scope; the material equation, central bound and calibration are not inferred from the source. Identification of alpha with published chi is open. The singular witness is constructed for this audit, not attributed to the publication. Candidate pending two independent post-compilation reviews; no physical validation.

- [`JanusAudit.static_mass_vacuum_of_bound`](../lean/JanusAudit/StaticMassCentral.lean#L137)

For rho=0 and any alpha,c, R>0, nu,lambda C2, explicit temporal equation and central bound imply m_geo=0 and exp(-lambda)=1 on (0,R). No division by rho or coupling calibration. Source: Petit, Margnat and Zejli, EPJC 84:1226 (2024), p.19 (110a), p.20 (116)-(117), publisher PDF SHA256 40bb05a18a09b99901a64b885e298ae472a39aa4d59304402c3d5570024b71f2. Audit Ricci convention of StaticEinstein. Hypotheses are those listed in this individual scope; the material equation, central bound and calibration are not inferred from the source. Identification of alpha with published chi is open. The singular witness is constructed for this audit, not attributed to the publication. Candidate pending two independent post-compilation reviews; no physical validation.

- [`JanusAudit.static_central_witness_mass`](../lean/JanusAudit/StaticMassCentral.lean#L155)

Constructed lambda=-log(1+2/r), r>0, yields m_geo=-1. No full field solution asserted. Source: Petit, Margnat and Zejli, EPJC 84:1226 (2024), p.19 (110a), p.20 (116)-(117), publisher PDF SHA256 40bb05a18a09b99901a64b885e298ae472a39aa4d59304402c3d5570024b71f2. Audit Ricci convention of StaticEinstein. Hypotheses are those listed in this individual scope; the material equation, central bound and calibration are not inferred from the source. Identification of alpha with published chi is open. The singular witness is constructed for this audit, not attributed to the publication. Candidate pending two independent post-compilation reviews; no physical validation.

- [`JanusAudit.static_central_witness_limit`](../lean/JanusAudit/StaticMassCentral.lean#L162)

Constructed singular witness has totalized m_geo(0)=0 but right limit -1. Totalized endpoint evaluation does not impose central regularity. Source: Petit, Margnat and Zejli, EPJC 84:1226 (2024), p.19 (110a), p.20 (116)-(117), publisher PDF SHA256 40bb05a18a09b99901a64b885e298ae472a39aa4d59304402c3d5570024b71f2. Audit Ricci convention of StaticEinstein. Hypotheses are those listed in this individual scope; the material equation, central bound and calibration are not inferred from the source. Identification of alpha with published chi is open. The singular witness is constructed for this audit, not attributed to the publication. Candidate pending two independent post-compilation reviews; no physical validation.

- [`JanusAudit.static_central_witness_unbounded`](../lean/JanusAudit/StaticMassCentral.lean#L171)

Constructed singular witness admits no finite eventual upper bound on exp(-lambda) near 0 from the right, since its mass limit is -1. Source: Petit, Margnat and Zejli, EPJC 84:1226 (2024), p.19 (110a), p.20 (116)-(117), publisher PDF SHA256 40bb05a18a09b99901a64b885e298ae472a39aa4d59304402c3d5570024b71f2. Audit Ricci convention of StaticEinstein. Hypotheses are those listed in this individual scope; the material equation, central bound and calibration are not inferred from the source. Identification of alpha with published chi is open. The singular witness is constructed for this audit, not attributed to the publication. Candidate pending two independent post-compilation reviews; no physical validation.

- [`JanusAudit.static_central_witness_contDiffOn`](../lean/JanusAudit/StaticMassCentral.lean#L179)

Constructed lambda=-log(1+2/r) is C2 on every (0,R), without a central extension. Source: Petit, Margnat and Zejli, EPJC 84:1226 (2024), p.19 (110a), p.20 (116)-(117), publisher PDF SHA256 40bb05a18a09b99901a64b885e298ae472a39aa4d59304402c3d5570024b71f2. Audit Ricci convention of StaticEinstein. Hypotheses are those listed in this individual scope; the material equation, central bound and calibration are not inferred from the source. Identification of alpha with published chi is open. The singular witness is constructed for this audit, not attributed to the publication. Candidate pending two independent post-compilation reviews; no physical validation.

- [`JanusAudit.static_central_witness_temporal`](../lean/JanusAudit/StaticMassCentral.lean#L190)

Constructed nu=0, lambda=-log(1+2/r), rho=0 satisfies the temporal Einstein equation on (0,R), for any alpha,c. No other Einstein equation or full solution established. Source: Petit, Margnat and Zejli, EPJC 84:1226 (2024), p.19 (110a), p.20 (116)-(117), publisher PDF SHA256 40bb05a18a09b99901a64b885e298ae472a39aa4d59304402c3d5570024b71f2. Audit Ricci convention of StaticEinstein. Hypotheses are those listed in this individual scope; the material equation, central bound and calibration are not inferred from the source. Identification of alpha with published chi is open. The singular witness is constructed for this audit, not attributed to the publication. Candidate pending two independent post-compilation reviews; no physical validation.

## HilbertVolume

[Source intégrale](../lean/JanusAudit/HilbertVolume.lean)

- [`JanusAudit.hilbert_det_hasDerivAt`](../lean/JanusAudit/HilbertVolume.lean#L33)

EPJC 84:1226 (2024), p.15, second equality of (84), preparatory obligation. Finite real matrices N,H of arbitrary finite size: actual derivative of det(N+t H) at zero equals the explicit signed permutation coefficient C(N,H). No symmetry or nondegeneracy needed. Identification with det(N)*trace(N inverse H) is supplied separately by hilbert_det_coefficient_trace under det N nonzero.

- [`JanusAudit.hilbert_det_eventually_ne_zero`](../lean/JanusAudit/HilbertVolume.lean#L81)

EPJC 84:1226 (2024), p.15, second equality of (84), preparatory obligation. If det N is nonzero, det(N+t H) remains nonzero in a neighborhood of zero; derived from determinant differentiability, not assumed globally.

- [`JanusAudit.hilbert_inv_sqrt_abs_hasDerivAt`](../lean/JanusAudit/HilbertVolume.lean#L87)

EPJC 84:1226 (2024), p.15, second equality of (84), preparatory obligation. Scalar analytic helper: HasDerivAt f d x and f(x) nonzero imply derivative of 1/sqrt(abs(f)) equals -d/(2*f(x)*sqrt(abs(f(x)))). Both sign components treated; singular point excluded.

- [`JanusAudit.hilbert_volume_eq`](../lean/JanusAudit/HilbertVolume.lean#L117)

EPJC 84:1226 (2024), p.15, second equality of (84), preparatory obligation. Algebraic normalization sqrt(abs(det(N inverse))) = 1/sqrt(abs(det N)). Lean inverse operations are totalized; the equality at singular matrices has no physical interpretation.

- [`JanusAudit.hilbert_volume_hasDerivAt_coefficient`](../lean/JanusAudit/HilbertVolume.lean#L122)

EPJC 84:1226 (2024), p.15, second equality of (84), preparatory obligation. Starting from inverse-matrix volume and det N nonzero, derivative at zero is -mu(N)*C(N,H)/(2 det N). All matrix directions retained. This coefficient-form theorem does not itself express the trace; hilbert_volume_hasDerivAt supplies it. No Frechet derivative, component Hilbert tensor or full equation (84) certified.

- [`JanusAudit.hilbert_material_deriv_coefficient`](../lean/JanusAudit/HilbertVolume.lean#L133)

EPJC 84:1226 (2024), p.15, second equality of (84), preparatory obligation. Pointwise matrix material L with its actual directional derivative dL at zero and det N nonzero: -2/mu times derivative of mu L equals L(N)*C(N,H)/det N -2*dL. Other fields are fixed parameters, metric derivatives absent from this contract. No functional action, matter equations, boundary terms or cross-metric dependence inferred.

- [`JanusAudit.hilbert_witness_determinant`](../lean/JanusAudit/HilbertVolume.lean#L178)

EPJC 84:1226 (2024), p.15, second equality of (84), preparatory obligation. Audit witness N=[[2,1,0,0],[1,-1,0,0],[0,0,-1,0],[0,0,0,-1]], H01=H10=1, other entries zero: determinant along the whole path equals -(2+(1+t)^2). Not a published Janus matter model.

- [`JanusAudit.hilbert_witness_symmetric_offdiagonal`](../lean/JanusAudit/HilbertVolume.lean#L186)

EPJC 84:1226 (2024), p.15, second equality of (84), preparatory obligation. The two explicit witness matrices are symmetric and every diagonal entry of H is zero. No signature theorem claimed.

- [`JanusAudit.hilbert_witness_volume_hasDerivAt`](../lean/JanusAudit/HilbertVolume.lean#L199)

EPJC 84:1226 (2024), p.15, second equality of (84), preparatory obligation. For the explicit symmetric off-diagonal witness, actual inverse-determinant volume derivative is -1/(3 sqrt 3) at zero. Refutes diagonal-only coverage of variations; no physical counterexample to Janus.

- [`JanusAudit.hilbert_det_coefficient_trace`](../lean/JanusAudit/HilbertVolume.lean#L48)

EPJC 84:1226 (2024), p.15, second equality of (84). Finite real square matrices, det N nonzero: explicit Leibniz derivative coefficient C(N,H)=det N * trace(N inverse H). Derived by column replacement and inverse cancellation; no derivative identity assumed. Symmetry is not needed; singular matrices excluded.

- [`JanusAudit.hilbert_volume_hasDerivAt`](../lean/JanusAudit/HilbertVolume.lean#L148)

EPJC 84:1226 (2024), p.15, second equality of (84). First target directional identity from mu(N)=sqrt(abs(det(N inverse))): det N nonzero implies HasDerivAt(t -> mu(N+tH)) (-mu(N)*trace(N inverse H)/2) 0. Arbitrary finite real square matrices, all directions retained, either nonzero determinant sign. Metric application restricts to symmetric 4x4 N,H. No field or functional equation.

- [`JanusAudit.hilbert_material_deriv`](../lean/JanusAudit/HilbertVolume.lean#L159)

EPJC 84:1226 (2024), p.15, second equality of (84). Second target directional identity: det N nonzero and HasDerivAt(t -> L(N+tH)) dL 0 imply -2/mu(N)*deriv(t -> mu(N+tH)*L(N+tH)) 0=L(N)*trace(N inverse H)-2*dL. The volume derivative is proved, not assumed. Material variables, independent jets and other metric fixed; L is a function of matrix entries only, with no metric derivatives. No component extraction, Frechet/functional derivative or full action variation.

- [`JanusAudit.hilbert_witness_material`](../lean/JanusAudit/HilbertVolume.lean#L226)

EPJC 84:1226 (2024), p.15, second equality of (84). Audit construction with fixed covector v=(1,1,0,0), L(M)=M00+M01+M10+M11=v transpose M v. For the symmetric off-diagonal witness N,H, L(N+tH)=3+2t, derivative of mu*L at zero=1/sqrt(3), and normalized derivative=-2. Both volume and material terms are nonzero. Dimensionless test, no Janus matter model, signature or full field solution certified.

## LinkedVariationTests

[Source intégrale](../lean/JanusAudit/LinkedVariationTests.lean)

- [`JanusAudit.symmetricVariationTest_symmetric`](../lean/JanusAudit/LinkedVariationTests.lean#L44)

Symmetry of h=phi(Eij+Eji)/2 for all i,j in Fin 4, including diagonal tests, arbitrary real phi on the common coordinate space R4. Intended coefficient C=w+F+-w-F- from (22) restricted by (14). No derivation of the action, boundary cancellation, metric-path admissibility, independent vanishing of F+ or F-, or empirical validation. Candidate pending fresh whole-project compilation and two independent final reviews. Source: Petit and D’Agostini, ASS 357:67 (2015), DOI 10.1007/s10509-015-2250-6; PDF p.5 (14), p.6 (22)-(23), SHA256 afc8a4e11a87c30b3813998788f8623efbd96f1b5969d72d710be7a67bcab508. This per-declaration source differs from the legacy top-level 2024 publication metadata.

- [`JanusAudit.symmetricVariationTest_tsupport`](../lean/JanusAudit/LinkedVariationTests.lean#L50)

Topological support of the constructed tensor test is contained in tsupport phi, with no continuity or nonzero assumption on phi. Intended coefficient C=w+F+-w-F- from (22) restricted by (14). No derivation of the action, boundary cancellation, metric-path admissibility, independent vanishing of F+ or F-, or empirical validation. Candidate pending fresh whole-project compilation and two independent final reviews. Source: Petit and D’Agostini, ASS 357:67 (2015), DOI 10.1007/s10509-015-2250-6; PDF p.5 (14), p.6 (22)-(23), SHA256 afc8a4e11a87c30b3813998788f8623efbd96f1b5969d72d710be7a67bcab508. This per-declaration source differs from the legacy top-level 2024 publication metadata.

- [`JanusAudit.symmetricVariationTest_admissible`](../lean/JanusAudit/LinkedVariationTests.lean#L59)

For phi globally C-infinity, HasCompactSupport phi and tsupport phi subset U, constructs a symmetric tensor with smooth components, compact support and tsupport subset U. U is any subset of R4; metric-path admissibility is not established. Intended coefficient C=w+F+-w-F- from (22) restricted by (14). No derivation of the action, boundary cancellation, metric-path admissibility, independent vanishing of F+ or F-, or empirical validation. Candidate pending fresh whole-project compilation and two independent final reviews. Source: Petit and D’Agostini, ASS 357:67 (2015), DOI 10.1007/s10509-015-2250-6; PDF p.5 (14), p.6 (22)-(23), SHA256 afc8a4e11a87c30b3813998788f8623efbd96f1b5969d72d710be7a67bcab508. This per-declaration source differs from the legacy top-level 2024 publication metadata.

- [`JanusAudit.variationPair_symmetricVariationTest`](../lean/JanusAudit/LinkedVariationTests.lean#L74)

For a symmetric real 4x4 array C, computes the coordinate contraction with phi(Eij+Eji)/2 as phi*Cij, including i=j. This is a density/inverse-tensor pairing, not a metric inner product. Intended coefficient C=w+F+-w-F- from (22) restricted by (14). No derivation of the action, boundary cancellation, metric-path admissibility, independent vanishing of F+ or F-, or empirical validation. Candidate pending fresh whole-project compilation and two independent final reviews. Source: Petit and D’Agostini, ASS 357:67 (2015), DOI 10.1007/s10509-015-2250-6; PDF p.5 (14), p.6 (22)-(23), SHA256 afc8a4e11a87c30b3813998788f8623efbd96f1b5969d72d710be7a67bcab508. This per-declaration source differs from the legacy top-level 2024 publication metadata.

- [`JanusAudit.scalar_tests_of_symmetric_stationarity`](../lean/JanusAudit/LinkedVariationTests.lean#L84)

For an arbitrary measure mu on a measurable R4, any U, a globally symmetric array field C, and vanishing restricted integrals of C:h for ALL IsVariationTest U h, proves the scalar restricted test integral phi*Cij vanishes for every smooth compact phi with tsupport subset U. No integrability or continuity is needed for this equality of identical integrands under the total Bochner integral. These hypotheses alone are NOT claimed to imply C=0; local integrability, openness, the fundamental lemma and support conversion are residual obligations. Intended coefficient C=w+F+-w-F- from (22) restricted by (14). No derivation of the action, boundary cancellation, metric-path admissibility, independent vanishing of F+ or F-, or empirical validation. Candidate pending fresh whole-project compilation and two independent final reviews. Source: Petit and D’Agostini, ASS 357:67 (2015), DOI 10.1007/s10509-015-2250-6; PDF p.5 (14), p.6 (22)-(23), SHA256 afc8a4e11a87c30b3813998788f8623efbd96f1b5969d72d710be7a67bcab508. This per-declaration source differs from the legacy top-level 2024 publication metadata.

- [`JanusAudit.scalar_test_setIntegral_eq_integral`](../lean/JanusAudit/LinkedVariationTests.lean#L98)

For any measurable structure, measure mu, set U and real functions f, phi with tsupport phi subset U, the restricted integral of phi*f equals the whole-space integral. Neither openness, a negligible boundary nor integrability is needed for this identity of total Bochner integrals. This identity alone gives no local conclusion. Audit preparation of C=w+F+-w-F- from Petit–D’Agostini, ASS 357:67 (2015), DOI 10.1007/s10509-015-2250-6, PDF p.5 (14), p.6 (22)-(23), SHA256 afc8a4e11a87c30b3813998788f8623efbd96f1b5969d72d710be7a67bcab508. No action derivative, admissibility of metric paths, separate field equations or empirical validation. Candidate pending full compilation and two independent final reviews; per-declaration 2015 provenance overrides legacy top-level 2024 metadata.

- [`JanusAudit.scalar_test_integrable`](../lean/JanusAudit/LinkedVariationTests.lean#L109)

For a measurable R4 whose open sets are measurable, any measure mu, coefficient f locally integrable on U and globally continuous compactly supported phi with tsupport phi subset U, proves Integrable (phi*f) mu. No global integrability or continuous extension of f across the boundary is assumed. This supplies genuine integrability of the scalar test products, without claiming local nullity. Audit preparation of C=w+F+-w-F- from Petit–D’Agostini, ASS 357:67 (2015), DOI 10.1007/s10509-015-2250-6, PDF p.5 (14), p.6 (22)-(23), SHA256 afc8a4e11a87c30b3813998788f8623efbd96f1b5969d72d710be7a67bcab508. No action derivative, admissibility of metric paths, separate field equations or empirical validation. Candidate pending full compilation and two independent final reviews; per-declaration 2015 provenance overrides legacy top-level 2024 metadata.

- [`JanusAudit.scalar_tests_on_univ_of_symmetric_stationarity`](../lean/JanusAudit/LinkedVariationTests.lean#L126)

For any measure mu, arbitrary U and tensor field C symmetric on U only, vanishing restricted contractions against ALL IsVariationTest U h gives whole-space scalar test integral phi*Cij=0 for each i,j and smooth compact phi supported topologically in U. No symmetry outside U, integrability, openness or local nullity is assumed. Local integrability and the scalar fundamental lemma remain necessary for the subsequent almost-everywhere conclusion. Audit preparation of C=w+F+-w-F- from Petit–D’Agostini, ASS 357:67 (2015), DOI 10.1007/s10509-015-2250-6, PDF p.5 (14), p.6 (22)-(23), SHA256 afc8a4e11a87c30b3813998788f8623efbd96f1b5969d72d710be7a67bcab508. No action derivative, admissibility of metric paths, separate field equations or empirical validation. Candidate pending full compilation and two independent final reviews; per-declaration 2015 provenance overrides legacy top-level 2024 metadata.

## LinkedVariationLocalization

[Source intégrale](../lean/JanusAudit/LinkedVariationLocalization.lean)

- [`JanusAudit.variationPair_integrable_of_continuousOn`](../lean/JanusAudit/LinkedVariationLocalization.lean#L24)

For open U, a componentwise continuous coefficient C on U, and h satisfying IsVariationTest U h, proves whole-space integrability of variationPair C h. No symmetry of C is required. Support control and local integrability are reused, so the integral is not vacuous through nonintegrability. Lebesgue measure on Fin 4 -> Real; U may be empty or unbounded. C denotes the coordinate density w+F+-w-F- in (22) under (14), not a metric inner product. No action derivative, metric-path admissibility, boundary analysis, separate field equations or empirical validation. Candidate awaiting compilation and independent reviews; source metadata here overrides legacy top-level 2024 metadata.

- [`JanusAudit.tensor_zero_of_symmetric_stationarity`](../lean/JanusAudit/LinkedVariationLocalization.lean#L47)

For open U and C continuous componentwise and symmetric on U, vanishing integrals over U against every smooth compact symmetric test imply C(x)=0 for every x in U. Uses the scalar fundamental lemma, conversion to the restricted measure, and continuity with positivity of Lebesgue measure on opens. No C=0 or field equation premise. Lebesgue measure on Fin 4 -> Real; U may be empty or unbounded. C denotes the coordinate density w+F+-w-F- in (22) under (14), not a metric inner product. No action derivative, metric-path admissibility, boundary analysis, separate field equations or empirical validation. Candidate awaiting compilation and independent reviews; source metadata here overrides legacy top-level 2024 metadata.

- [`JanusAudit.symmetric_stationarity_of_tensor_zero`](../lean/JanusAudit/LinkedVariationLocalization.lean#L72)

For arbitrary U, pointwise C=0 on U implies vanishing integral contractions against every admissible test. This direction needs neither openness nor continuity nor symmetry of C. Lebesgue measure on Fin 4 -> Real; U may be empty or unbounded. C denotes the coordinate density w+F+-w-F- in (22) under (14), not a metric inner product. No action derivative, metric-path admissibility, boundary analysis, separate field equations or empirical validation. Candidate awaiting compilation and independent reviews; source metadata here overrides legacy top-level 2024 metadata.

- [`JanusAudit.symmetric_stationarity_iff_tensor_zero`](../lean/JanusAudit/LinkedVariationLocalization.lean#L81)

Equivalence between vanishing integral contractions for all IsVariationTest U h and C=0 everywhere on U, assuming only openness of U and componentwise continuity and symmetry of C on U. The forward conclusion is pointwise, not merely almost everywhere. Lebesgue measure on Fin 4 -> Real; U may be empty or unbounded. C denotes the coordinate density w+F+-w-F- in (22) under (14), not a metric inner product. No action derivative, metric-path admissibility, boundary analysis, separate field equations or empirical validation. Candidate awaiting compilation and independent reviews; source metadata here overrides legacy top-level 2024 metadata.

## HilbertComponents

[Source intégrale](../lean/JanusAudit/HilbertComponents.lean)

- [`JanusAudit.hilbert_component_probe_symmetric`](../lean/JanusAudit/HilbertComponents.lean#L38)

Finite index type: the normalized probe (Eij+Eji)/2 is symmetric, including i=j. Ordered-pair convention for EPJC 2024 p.15 (84). No differential or physical conclusion.

- [`JanusAudit.hilbert_trace_component_probe`](../lean/JanusAudit/HilbertComponents.lean#L45)

Finite real matrix A: trace(A*(Eij+Eji)/2)=(Aij+Aji)/2, including i=j. Computes both ordered entries; no symmetry premise. This is the algebraic component-extraction step for EPJC 2024 p.15 (84).

- [`JanusAudit.hilbert_material_component`](../lean/JanusAudit/HilbertComponents.lean#L56)

Finite real symmetric N with det N nonzero; arbitrary L on matrices with actual directional derivative dL along B=(Eij+Eji)/2 at zero: -2/mu(N)*deriv(mu(N+tB)*L(N+tB))(0)=L(N)*(N inverse)ij-2*dL. Uses the integrated volume/product derivative and derives inverse symmetry. In metric use n=Fin 4, N=g inverse, g=N inverse; independent material variables held fixed and metric derivatives absent. Pointwise normalized component convention only: no Frechet derivative, functional action, signature, boundary terms, matter closure or conservation established.

- [`JanusAudit.hilbert_independent_probe_eq`](../lean/JanusAudit/HilbertComponents.lean#L29)

Finite index type: the independent symmetric coordinate direction, with entries one at (i,j) and (j,i) and zero elsewhere, equals (if i=j then 1 else 2) times the normalized component probe. The diagonal case is not double counted. Algebraic factor-two audit for EPJC 2024 p.15 (84); no derivative linearity or physical conclusion is assumed.

- [`JanusAudit.hilbert_symmetric_decomposition`](../lean/JanusAudit/HilbertComponents.lean#L76)

Finite real symmetric H: H=sum over all ordered pairs (Hij smul (Eij+Eji)/2). Includes i=j without double counting; no differentiation or physics.

- [`JanusAudit.hilbert_linear_representation`](../lean/JanusAudit/HilbertComponents.lean#L91)

A single real linear functional ell on finite real matrices is represented on every symmetric H by sum_ij ell((Eij+Eji)/2)*Hij. Linearity is an explicit material-differential contract, not inferred from unrelated directional derivatives.

- [`JanusAudit.hilbert_coefficients_symmetric`](../lean/JanusAudit/HilbertComponents.lean#L99)

For any real linear functional ell, Qij=ell((Eij+Eji)/2) is symmetric. Algebraic construction only.

- [`JanusAudit.hilbert_trace_eq_pair`](../lean/JanusAudit/HilbertComponents.lean#L109)

For finite real A and symmetric H, trace(A*H)=sum_ij Aij*Hij. Ordered-pair contraction, not a metric inner product; no symmetry of A required.

- [`JanusAudit.hilbert_symmetric_representative_unique`](../lean/JanusAudit/HilbertComponents.lean#L117)

Finite real symmetric representatives A,C with identical ordered contractions on every symmetric H are equal. Symmetry of both is essential; no uniqueness among arbitrary matrices is claimed.

- [`JanusAudit.hilbert_material_tensor_unique`](../lean/JanusAudit/HilbertComponents.lean#L141)

Finite real symmetric N, det N nonzero; L on matrices; one real linear map ell and actual HasDerivAt(t -> L(N+tH), ell H, 0) for every symmetric H. Constructs T_ij=L(N)*(N inverse)_ij-2*ell((Eij+Eji)/2), proves symmetry, representation of the normalized derivative of mu*L in every symmetric direction, and uniqueness among symmetric representatives. The tensor formula and volume derivative are conclusions. Ambient linear map is a sufficient, not minimal, contract. For metric use n=Fin 4, fixed independent matter/jets and other metric, no metric derivatives. No functional variation, covariance, Lorentz signature, matter closure or conservation.

- [`JanusAudit.hilbert_material_direction_of_fderiv`](../lean/JanusAudit/HilbertComponents.lean#L181)

Finite real matrices N,H; HasFDerivAt L ell N with continuous real linear ell implies HasDerivAt(t -> L(N+tH), ell H, 0). Supplies the common directional premise; Frechet differentiability is not established for unspecified Janus matter.

- [`JanusAudit.hilbert_witness_common_derivative`](../lean/JanusAudit/HilbertComponents.lean#L200)

For the integrated 4x4 witness N and L(M)=M00+M01+M10+M11, every matrix direction H has actual derivative ell(H)=L(H). The fixed covector is (1,1,0,0). Audit witness only, not Janus matter.

- [`JanusAudit.hilbert_witness_tensor_components`](../lean/JanusAudit/HilbertComponents.lean#L215)

For the same integrated 4x4 witness, the inverse matrix is proved by multiplication; the constructed symmetric Hilbert tensor has T01=-1 and ordered contraction with H=E01+E10 equal to -2. Discriminates tensor component from independent-coordinate derivative. Exact algebra, no field solution or physical claim.

## HilbertIntegral

[Source intégrale](../lean/JanusAudit/HilbertIntegral.lean)

- [`JanusAudit.hilbert_density_hasDerivAt`](../lean/JanusAudit/HilbertIntegral.lean#L23)

Pointwise derivative of mu(N+tH)L(N+tH) equals -mu(N)/2 times the ordered-pair contraction of the constructed Hilbert representative with H. Finite real matrices, det N != 0, H symmetric, actual material derivative ell(H) in this direction and linear ell. No assumed density derivative. N symmetry and Lorentz signature required only for physical interpretation. No action or conservation conclusion.

- [`JanusAudit.hilbert_material_integral_hasDerivAt`](../lean/JanusAudit/HilbertIntegral.lean#L53)

Directional first variation of one fixed-domain material integral without metric derivatives; derives integrability of V and HasDerivAt A (integral V) 0. Assumes a.e. det N != 0 and symmetric H, a common linear material differential ell giving all symmetric directional derivatives, eventual ae strong measurability of density, integrable density at zero, ae strong measurability of V, common positive radius and integrable spatial Lipschitz bound for density on that radius. Does not assume the interchange. No full action, field-space Frechet derivative, uniform Lorentz admissibility, crossed variations, matter equations or separate conservation. The common differential is an explicit premise; its existence is not inferred from unrelated directional derivatives.

- [`JanusAudit.hilbert_density_hasDerivAt_param`](../lean/JanusAudit/HilbertIntegral.lean#L77)

Translated local material-density derivative at arbitrary parameter t. Finite real N,H, symmetric H, det(N+tH) != 0, actual directional derivative of L at N+tH in direction H. Derives density derivative via translation and the local volume-product theorem; no complete density derivative premise. No integral or physical signature conclusion.

- [`JanusAudit.hilbert_material_integral_of_deriv_bound`](../lean/JanusAudit/HilbertIntegral.lean#L97)

First variation of one fixed-measure material integral without metric derivatives. On a common ball of positive radius, a.e. x: all affine matrices N(x)+tH(x) invertible, H symmetric, one linear differential ell(t,x) gives all symmetric material directional derivatives at that matrix. Assumes eventual ae strong measurability of density, integrable density at zero, ae strong measurability of constructed D(0), and integrable bound of norm D(t,x) uniform in t. Proves all density derivatives, then derives the integral derivative and integrability of D(0) via Mathlib dominated differentiation. No Lipschitz or interchange conclusion assumed. Uniform admissibility, measurability and bound are premises; no compact-domain derivation, Lorentz signature, full action, crossed terms, conservation or empirical conclusion.

## HilbertCompact

[Source intégrale](../lean/JanusAudit/HilbertCompact.lean)

- [`JanusAudit.hilbert_compact_nonzero_tube`](../lean/JanusAudit/HilbertCompact.lean#L20)

Compact topological X, continuous real f(t,x), f(0,x) nonzero at every x imply a common positive radius with f(t,x) nonzero for every x. Generic analytic support for det(N+tH); no explicit quantitative determinant margin or Lorentz signature.

- [`JanusAudit.hilbert_material_integral_of_compact`](../lean/JanusAudit/HilbertCompact.lean#L39)

Compact X with finite Borel measure; continuous affine determinant, pointwise initial invertibility and symmetric H; actual common material directional derivative ell(t,x) on a positive parameter ball; continuous density slices and jointly continuous constructed variation on the closed parameter tube. Derives uniform invertibility radius, all measurability/integrability and a constant integrable derivative bound, then reuses hilbert_material_integral_of_deriv_bound. Continuity from primitive matter data remains unproved; no full action, cross terms or conservation.

- [`JanusAudit.hilbert_material_integral_of_compact_data`](../lean/JanusAudit/HilbertCompact.lean#L93)

Compact topological X with a fixed finite Borel measure; finite real matrices; N,H continuous, det N nonzero everywhere, H symmetric. On an open neighborhood U of the initial graph, L and its actual matrix Frechet differential A are jointly continuous, with HasFDerivAt of each matrix fibre. Constructs a common closed admissible parameter tube, the common directional differential ell, density and variation continuity, all measurable/integrable premises and a constant dominating bound. Applies the existing compact and derivative-bound corollaries without repeating volume, tensor or interchange calculations. No spatial differentiability, Lorentz signature, field-space Frechet derivative, full action, cross terms, matter equations or conservation. Coordinate restriction of measure is not separately formalized.

- [`JanusAudit.hilbert_compact_det_margin`](../lean/JanusAudit/HilbertCompact.lean#L189)

Compact topological X; finite real matrices; continuous N,H; det N(x) nonzero at every x. For every prescribed r>0 constructs 0<epsilon<r and delta>0 such that delta<=abs(det(N(x)+t H(x))) for every x and every t in the closed interval [-epsilon,epsilon]. Reuses the existing nonzero tube theorem and the extreme value theorem; empty X included. Margin is a conclusion, not a premise, and is existential rather than numerical. No measure, matter or symmetry premise; no Lorentz signature, covariant determinant bound, coordinate integral transport, full action or conservation conclusion. Analytic support for the inverse-metric variations in (80),(81),(84), not a printed claim of the paper.

## HilbertCoordinates

[Source intégrale](../lean/JanusAudit/HilbertCoordinates.lean)

- [`JanusAudit.hilbert_coordinate_measure`](../lean/JanusAudit/HilbertCoordinates.lean#L20)

K compact in coordinate R^4. Constructs nu_K=comap(Subtype.val,Lebesgue), proves nu_K(univ)=Lebesgue(K), finiteness, and map(Subtype.val,nu_K)=Lebesgue.restrict K. Empty and null-measure compacts included. Analytic support for one material term of (80),(84), not a printed theorem. No metric volume factor in nu_K, no manifold or full spacetime action.

- [`JanusAudit.hilbert_material_density_integrable_near_zero`](../lean/JanusAudit/HilbertCoordinates.lean#L33)

Compact topological X with finite Borel measure; finite real matrices; continuous N,H; det N nonzero everywhere; L jointly continuous on an open U containing the initial graph. Constructs one epsilon>0 such that every density F(t,.) with |t|<epsilon is integrable. The common tube lies inside U and the nonsingular locus. Does not assume symmetry, material differential, density integrability or domination. No differentiation conclusion in this helper.

- [`JanusAudit.hilbert_material_integral_on_coordinates`](../lean/JanusAudit/HilbertCoordinates.lean#L88)

K compact in R^4, fixed coordinate Lebesgue measure. N,H are continuous only on K; det N nonzero everywhere on K; H symmetric. L and its actual matrix Frechet differential A are jointly continuous on a relative open U in K x Mat4 containing the initial graph. ell is an arbitrary ambient extension of A(x,N(x)).toLinearMap, with equality required only on K. Proves nearby IntegrableOn F with a common positive radius, IntegrableOn V, and HasDerivAt(t -> integral_K F(t,x), integral_K V(x),0). Instantiates HilbertCompact on the constructed subtype measure and transports integrability and integrals separately. No assumptions on fields outside K. No Lorentz signature, covariance, full action, crossed terms, conservation or field-space Frechet derivative.

- [`JanusAudit.hilbert_coordinate_cube_witness`](../lean/JanusAudit/HilbertCoordinates.lean#L138)

Exact audit construction, not a matter model attributed to Janus: transports the existing symmetric off-diagonal witness N,H,L(M)=M00+M01+M10+M11 to the coordinate cube [0,2]^4. Density is integrable for every t; the integral has derivative 16/sqrt(3) at zero, from cube volume 16 and the existing pointwise derivative 1/sqrt(3). No recalculation of the local variation and no physical validation.

## HilbertRelative

[Source intégrale](../lean/JanusAudit/HilbertRelative.lean)

- [`JanusAudit.hilbert_material_locality`](../lean/JanusAudit/HilbertRelative.lean#L19)

For arbitrary finite real matrices and one algebraically local material density L(x,M), H(x)=0 implies F(t,x)-F(0,x)=0 for every real t and V(x)=0, where F,V are the existing hilbertMaterialDensity and hilbertMaterialVariation. No regularity, symmetry or invertibility needed for this algebraic locality identity; totalized matrix inverse is not a physical metric at singular points. Supports localization of one material term, not curvature or metric-derivative terms.

- [`JanusAudit.hilbert_material_relative_integral`](../lean/JanusAudit/HilbertRelative.lean#L38)

C7: K compact in coordinate R^4 with fixed Lebesgue measure; H vanishes pointwise outside K. On K, N,H continuous, det N nonzero and H symmetric. Relative open U in K x Mat4 contains the initial graph; L and its actual matrix Frechet differential A jointly continuous on U; ell agrees with A(x,N(x)).toLinearMap on K. Reuses K9 unchanged. Proves a common positive radius with global Integrable(F(t)-F(0)), global Integrable V, and HasDerivAt(t -> integral_R4 (F(t,x)-F(0,x)), integral_R4 V, 0). Global integrability or measurability of F(0) is not assumed. Pointwise subtraction occurs before integration; integral_sub is used only on the finite compact after both restrictions are proved integrable. Empty or null-measure K and H=0 included. No spatial smoothness, Lorentz signature, covariance, full action, crossed metric terms, conservation or field-space Frechet derivative.

## KineticLocal

[Source intégrale](../lean/JanusAudit/KineticLocal.lean)

- [`JanusAudit.kinetic_omega_path`](../lean/JanusAudit/KineticLocal.lean#L24)

Actual derivative of omega=2/sqrt(2D) along any differentiable spatial path through (1,0,0): omega_prime=-x_prime/2. D=1+x^2+y^2+3*z^2/2; no derivative of omega assumed. Reduced-unit witness m=2,kB=T0=1,a=3/2,alpha=1/2,omega0=2. Local obstruction to this exact published family only. No global Vlasov-Poisson solution, integrability, stability, cylindrical derivation, or empirical Janus conclusion. Candidate pending fresh full compilation and two independent final reviews.

- [`JanusAudit.kinetic_log_path`](../lean/JanusAudit/KineticLocal.lean#L42)

Full path derivative of the literal quadratic residual-velocity ansatz after substitution C=(u+omega*y,v-omega*x,w). Assumes only HasDerivAt of the seven input paths and position (1,0,0); obtains all spatial and velocity coefficients by chain/product rules. Reduced-unit witness m=2,kB=T0=1,a=3/2,alpha=1/2,omega0=2. Local obstruction to this exact published family only. No global Vlasov-Poisson solution, integrability, stability, cylindrical derivation, or empirical Janus conclusion. Candidate pending fresh full compilation and two independent final reviews.

- [`JanusAudit.kinetic_partials`](../lean/JanusAudit/KineticLocal.lean#L85)

Six actual Cartesian partial derivatives of log f at position (1,0,0), for arbitrary real velocities. beta has three coordinate HasDerivAt hypotheses only; no axisymmetry or C1 premise is needed for this stronger pointwise statement. Reduced-unit witness m=2,kB=T0=1,a=3/2,alpha=1/2,omega0=2. Local obstruction to this exact published family only. No global Vlasov-Poisson solution, integrability, stability, cylindrical derivation, or empirical Janus conclusion. Candidate pending fresh full compilation and two independent final reviews.

- [`JanusAudit.kinetic_transport_polynomial`](../lean/JanusAudit/KineticLocal.lean#L113)

Actual six-partial transport P equals 2*u*v+(beta_x-2*gx-4)*u+(beta_y-4*gy)*v+(beta_z-5*gz)*w+4*gy. Constant local force values independent of velocity. The polynomial is proved from derivatives, never assumed or used to define transport. Reduced-unit witness m=2,kB=T0=1,a=3/2,alpha=1/2,omega0=2. Local obstruction to this exact published family only. No global Vlasov-Poisson solution, integrability, stability, cylindrical derivation, or empirical Janus conclusion. Candidate pending fresh full compilation and two independent final reviews.

- [`JanusAudit.kinetic_four_velocity_certificate`](../lean/JanusAudit/KineticLocal.lean#L125)

Derived mixed finite difference P(1,1,0)-P(1,0,0)-P(0,1,0)+P(0,0,0)=2, for all amplitude gradients and velocity-independent local forces. Reduced-unit witness m=2,kB=T0=1,a=3/2,alpha=1/2,omega0=2. Local obstruction to this exact published family only. No global Vlasov-Poisson solution, integrability, stability, cylindrical derivation, or empirical Janus conclusion. Candidate pending fresh full compilation and two independent final reviews.

- [`JanusAudit.kinetic_density_transport`](../lean/JanusAudit/KineticLocal.lean#L143)

Actual transport of f=exp(log f) equals exp(log f) times actual logarithmic transport, proved via the six exponential chain rules. Reduced-unit witness m=2,kB=T0=1,a=3/2,alpha=1/2,omega0=2. Local obstruction to this exact published family only. No global Vlasov-Poisson solution, integrability, stability, cylindrical derivation, or empirical Janus conclusion. Candidate pending fresh full compilation and two independent final reviews.

- [`JanusAudit.kinetic_density_nonstationary`](../lean/JanusAudit/KineticLocal.lean#L157)

At least one of the four explicit velocities (1,1,0),(1,0,0),(0,1,0),(0,0,0) has nonzero stationary transport of f. Exponential positivity excludes zero amplitude. No Vlasov equation is a premise. Reduced-unit witness m=2,kB=T0=1,a=3/2,alpha=1/2,omega0=2. Local obstruction to this exact published family only. No global Vlasov-Poisson solution, integrability, stability, cylindrical derivation, or empirical Janus conclusion. Candidate pending fresh full compilation and two independent final reviews.

## PressureEquivariance

[Source intégrale](../lean/JanusAudit/PressureEquivariance.lean)

- [`JanusAudit.pressure_left_diagonal`](../lean/JanusAudit/PressureEquivariance.lean#L36)

For arbitrary real diagonal entries e,p1,p2,p3, left multiplication by diag(1,-1,-1,-1) preserves e and negates the other entries. No metric raising/lowering or pressure-unit identification is assumed. Derived bounded audit of src-2019-consistency, eq-2019-modified-coupling, PDF pp.6-7 (30),(40)-(43). Candidate pending common fresh compilation and two independent reviews.

- [`JanusAudit.pressure_congruence_equivariant_iff`](../lean/JanusAudit/PressureEquivariance.lean#L47)

For real 4x4 P,A,B with B*A=1, equivariance of T -> P*T under T -> A*T*transpose(A), for every matrix T, is equivalent to P*A=A*P. Necessity follows already from symmetric T=1. No premise of equivariance is imposed on the conclusion of the equivalence. Derived bounded audit of src-2019-consistency, eq-2019-modified-coupling, PDF pp.6-7 (30),(40)-(43). Candidate pending common fresh compilation and two independent reviews.

- [`JanusAudit.pressure_mixed_equivariant_iff`](../lean/JanusAudit/PressureEquivariance.lean#L96)

For real 4x4 P,A,B with B*A=1 and A*B=1, equivariance of T -> P*T under T -> A*T*B for all T is equivalent to P*A=A*P. Mixed convention is treated separately from the lower-index notation (40)-(43). Derived bounded audit of src-2019-consistency, eq-2019-modified-coupling, PDF pp.6-7 (30),(40)-(43). Candidate pending common fresh compilation and two independent reviews.

- [`JanusAudit.pressure_transported_equivariant`](../lean/JanusAudit/PressureEquivariance.lean#L114)

For arbitrary real 4x4 P,A,B,T with B*A=1, (A*P*B)*(A*T*transpose(A))=A*(P*T)*transpose(A). A possible algebraic completion using a transported additional operator; not a completion attributed to Janus or a proof of symmetry, dynamics or physical admissibility. Derived bounded audit of src-2019-consistency, eq-2019-modified-coupling, PDF pp.6-7 (30),(40)-(43). Candidate pending common fresh compilation and two independent reviews.

- [`JanusAudit.pressure_boost_inverse`](../lean/JanusAudit/PressureEquivariance.lean#L132)

Exact witness A with time-space block [[5/3,4/3],[4/3,5/3]], spatial identity, and B with off-diagonal -4/3: B*A=A*B=1. Audit witness, not a source equation or field solution. Derived bounded audit of src-2019-consistency, eq-2019-modified-coupling, PDF pp.6-7 (30),(40)-(43). Candidate pending common fresh compilation and two independent reviews.

- [`JanusAudit.pressure_boost_preserves`](../lean/JanusAudit/PressureEquivariance.lean#L140)

The same exact witness obeys transpose(A)*diag(1,-1,-1,-1)*A=diag(1,-1,-1,-1); preservation of a Lorentzian form only. No manifold, field equations, material solution or general physical validation. Derived bounded audit of src-2019-consistency, eq-2019-modified-coupling, PDF pp.6-7 (30),(40)-(43). Candidate pending common fresh compilation and two independent reviews.

- [`JanusAudit.pressure_boost_defect`](../lean/JanusAudit/PressureEquivariance.lean#L149)

For the same witness and symmetric input T=1, the (0,1) entry of phi*(A*T*transpose(A))-A*(phi*T)*transpose(A) is exactly 40/9. Tests the extension as fixed left multiplication, not every possible extension of the diagonal source rule. Derived bounded audit of src-2019-consistency, eq-2019-modified-coupling, PDF pp.6-7 (30),(40)-(43). Candidate pending common fresh compilation and two independent reviews.

- [`JanusAudit.pressure_boost_not_equivariant`](../lean/JanusAudit/PressureEquivariance.lean#L159)

Fixed left multiplication by phi is not equivariant under this explicit Lorentz transformation for all real matrices; T=1 is a symmetric witness. Does not rule out a preferred frame, transformed extra operator, another tensor prescription or later Janus versions. Derived bounded audit of src-2019-consistency, eq-2019-modified-coupling, PDF pp.6-7 (30),(40)-(43). Candidate pending common fresh compilation and two independent reviews.

- [`JanusAudit.pressure_symmetric_equivariant_iff`](../lean/JanusAudit/PressureEquivariance.lean#L70)

For real 4x4 P,A,B with B*A=1, equivariance of T -> P*T under T -> A*T*transpose(A), quantified only over T with transpose(T)=T, is equivalent to P*A=A*P. No symmetry of P is required; the necessity uses the symmetric identity input. No output-symmetry assertion is implicit. Derived bounded audit of src-2019-consistency, eq-2019-modified-coupling, PDF pp.6-7 (30),(40)-(43). Candidate pending common fresh compilation and two independent final reviews. See consolidation report.

- [`JanusAudit.pressure_left_symmetric_iff`](../lean/JanusAudit/PressureEquivariance.lean#L88)

For real 4x4 P,T with transpose(P)=P and transpose(T)=T, transpose(P*T)=P*T iff P*T=T*P. The assumptions concern the inputs; output symmetry is a conclusion, not an assumption. No field or material dynamics. Derived bounded audit of src-2019-consistency, eq-2019-modified-coupling, PDF pp.6-7 (30),(40)-(43). Candidate pending common fresh compilation and two independent final reviews. See consolidation report.

- [`JanusAudit.pressure_boost_dust_witness`](../lean/JanusAudit/PressureEquivariance.lean#L174)

Exact rest-dust algebraic witness D=diag(1,0,0,0), A with time-space block [[5/3,4/3],[4/3,5/3]], P=diag(1,-1,-1,-1): transpose(D)=D, entry (1,0) of P*(A*D*transpose(A))-A*(P*D)*transpose(A) is -40/9, and P*(A*D*transpose(A)) is not symmetric. Normalized density in a local orthonormal frame only; no solution of Janus field equations, units formalization, or extension to a transported operator. Derived bounded audit of src-2019-consistency, eq-2019-modified-coupling, PDF pp.6-7 (30),(40)-(43). Candidate pending common fresh compilation and two independent final reviews. See consolidation report.

## HilbertBiVolume

[Source intégrale](../lean/JanusAudit/HilbertBiVolume.lean)

- [`JanusAudit.hilbert_bivolume_hasDerivAt`](../lean/JanusAudit/HilbertBiVolume.lean#L16)
- [`JanusAudit.hilbert_bivolume_representatives`](../lean/JanusAudit/HilbertBiVolume.lean#L44)
- [`JanusAudit.hilbert_bivolume_linear_density`](../lean/JanusAudit/HilbertBiVolume.lean#L67)
- [`JanusAudit.hilbert_bivolume_linear_hasDerivAt`](../lean/JanusAudit/HilbertBiVolume.lean#L77)
- [`JanusAudit.hilbert_bivolume_linear_witness`](../lean/JanusAudit/HilbertBiVolume.lean#L89)

Pointwise simultaneous matrix derivative of mu(N)*F(mu(M)/mu(N)), N and M independent real inverse matrices, nonzero determinants, scalar HasDerivAt F at q. Symmetric N,M,H,K identify ordered-pair representatives (F-q*d)*N inverse and d*M inverse, each normalized by its own volume. Linear witness F(q)=Cq cancels N dependence and retains M variation. Fin 1 witness tests omission only; no Lorentz signature, action integration, field equations, specific Janus matter, conservation or empirical conclusion. Candidate pending fresh common compilation and two independent reviews.

## KineticNormalization

[Source intégrale](../lean/JanusAudit/KineticNormalization.lean)

- [`JanusAudit.kinetic88_factorization`](../lean/JanusAudit/KineticNormalization.lean#L28)

Exact factorization of the literal (88) at fixed spatial coefficients; all real t,P,Q,f0 and velocities. At a fixed spatial point, t=m/(2*kB*T0), P=1+r^2/r0^2-rho^2/rho0^2, Q=1+r^2/r0^2. No coordinate-Jacobian proof, spatial mass, transport solution, Poisson closure or empirical validation. Candidate; full fresh compilation and two independent final reviews required.

- [`JanusAudit.kinetic88_integral_product`](../lean/JanusAudit/KineticNormalization.lean#L38)

Actual integral on R x (R x R), with explicit product Lebesgue measure, equals the product of three unevaluated one-dimensional Gaussian integrals times f0. No integrability or normalization premise; total Bochner integral convention. At a fixed spatial point, t=m/(2*kB*T0), P=1+r^2/r0^2-rho^2/rho0^2, Q=1+r^2/r0^2. No coordinate-Jacobian proof, spatial mass, transport solution, Poisson closure or empirical validation. Candidate; full fresh compilation and two independent final reviews required.

- [`JanusAudit.kinetic89_radicals`](../lean/JanusAudit/KineticNormalization.lean#L51)

For t>0, the real 3/2 power in (89) equals (t/pi)*sqrt(t/pi). P,Q,n arbitrary reals; square roots are Lean real square roots. At a fixed spatial point, t=m/(2*kB*T0), P=1+r^2/r0^2-rho^2/rho0^2, Q=1+r^2/r0^2. No coordinate-Jacobian proof, spatial mass, transport solution, Poisson closure or empirical validation. Candidate; full fresh compilation and two independent final reviews required.

- [`JanusAudit.kinetic89_gaussian_cancel`](../lean/JanusAudit/KineticNormalization.lean#L59)

For t,P,Q>0 and any real n, the printed coefficient cancels sqrt(pi/t)*sqrt(pi/(t*P))*sqrt(pi/(t*Q)) to n. Does not itself evaluate an integral. At a fixed spatial point, t=m/(2*kB*T0), P=1+r^2/r0^2-rho^2/rho0^2, Q=1+r^2/r0^2. No coordinate-Jacobian proof, spatial mass, transport solution, Poisson closure or empirical validation. Candidate; full fresh compilation and two independent final reviews required.

- [`JanusAudit.kinetic89_parameter_ratio`](../lean/JanusAudit/KineticNormalization.lean#L88)

Algebraic identity (m/(2*kB*T0))/pi=m/(2*pi*kB*T0), even for totalized real division; physical use requires nonzero denominators. At a fixed spatial point, t=m/(2*kB*T0), P=1+r^2/r0^2-rho^2/rho0^2, Q=1+r^2/r0^2. No coordinate-Jacobian proof, spatial mass, transport solution, Poisson closure or empirical validation. Candidate; full fresh compilation and two independent final reviews required.

- [`JanusAudit.kinetic88_nonneg_iff`](../lean/JanusAudit/KineticNormalization.lean#L97)

For t,P,Q>0, any real n and every velocity v, kinetic88 t P Q (kinetic89 t P Q n) v >= 0 iff n >= 0. No normalization or integral-value premise. Sign compatibility of (88)-(89) only; does not establish convergence, coordinate-Jacobian invariance, transport, Poisson closure, spatial mass or empirical validity. Fresh common compilation and two independent final reviews remain required.

## KineticGaussian

[Source intégrale](../lean/JanusAudit/KineticGaussian.lean)

- [`JanusAudit.kinetic88_integrable`](../lean/JanusAudit/KineticGaussian.lean#L17)

For t,P,Q>0 and any real f0, the literal (88) is integrable in product Lebesgue velocity measure, using the Mathlib Gaussian integrability theorem. At a fixed spatial point, t=m/(2*kB*T0), P=1+r^2/r0^2-rho^2/rho0^2, Q=1+r^2/r0^2. No coordinate-Jacobian proof, spatial mass, transport solution, Poisson closure or empirical validation. Candidate; full fresh compilation and two independent final reviews required.

- [`JanusAudit.kinetic88_integral`](../lean/JanusAudit/KineticGaussian.lean#L30)

Actual velocity integral equals f0*sqrt(pi/t)*sqrt(pi/(t*P))*sqrt(pi/(t*Q)), using Mathlib integral_gaussian. All real coefficients under total Bochner integral conventions; physical finite integral restricted to t,P,Q>0. At a fixed spatial point, t=m/(2*kB*T0), P=1+r^2/r0^2-rho^2/rho0^2, Q=1+r^2/r0^2. No coordinate-Jacobian proof, spatial mass, transport solution, Poisson closure or empirical validation. Candidate; full fresh compilation and two independent final reviews required.

- [`JanusAudit.kinetic88_normalized`](../lean/JanusAudit/KineticGaussian.lean#L37)

For t,P,Q>0 and arbitrary real n, integrating (88) with coefficient (89) gives n; no Vlasov or Poisson premise. At a fixed spatial point, t=m/(2*kB*T0), P=1+r^2/r0^2-rho^2/rho0^2, Q=1+r^2/r0^2. No coordinate-Jacobian proof, spatial mass, transport solution, Poisson closure or empirical validation. Candidate; full fresh compilation and two independent final reviews required.

- [`JanusAudit.kinetic88_normalization_iff`](../lean/JanusAudit/KineticGaussian.lean#L45)

For t,P,Q>0, the integral of (88) equals n iff f0 is exactly (89). Normalization is the left side of an equivalence, not an assumed field equation. At a fixed spatial point, t=m/(2*kB*T0), P=1+r^2/r0^2-rho^2/rho0^2, Q=1+r^2/r0^2. No coordinate-Jacobian proof, spatial mass, transport solution, Poisson closure or empirical validation. Candidate; full fresh compilation and two independent final reviews required.

## KineticMeasure

[Source intégrale](../lean/JanusAudit/KineticMeasure.lean)

- [`JanusAudit.kinetic_frame_radii`](../lean/JanusAudit/KineticMeasure.lean#L31)

For real x,y,z and x^2+y^2>0, both sqrt(x^2+y^2) and sqrt(x^2+y^2+z^2) are strictly positive. Denominator lemma for the explicit frame. Signed third component is a reconstruction of ambiguous printed (77), not a literal transcription or approved erratum. No independent Cartesian invariant quadratic identity, spatial derivative, mean-velocity identification, Poisson closure, spatial mass or empirical conclusion. Common fresh compilation and two independent final reviews pending.

- [`JanusAudit.kinetic_frame_det`](../lean/JanusAudit/KineticMeasure.lean#L39)

The explicit 3 by 3 matrix with rows (x/s,y/s,z/s), (-y/r,x/r,0), (-xz/(sr),-yz/(sr),r/s), with r=sqrt(x^2+y^2), s=sqrt(x^2+y^2+z^2), has determinant 1 under x^2+y^2>0. No determinant or orthogonality premise. Signed third component is a reconstruction of ambiguous printed (77), not a literal transcription or approved erratum. No independent Cartesian invariant quadratic identity, spatial derivative, mean-velocity identification, Poisson closure, spatial mass or empirical conclusion. Common fresh compilation and two independent final reviews pending.

- [`JanusAudit.kinetic_triple_apply`](../lean/JanusAudit/KineticMeasure.lean#L65)

The measurable reassociation from Fin 3 -> R to R x (R x R) sends v to (v 0,(v 1,v 2)). This is not a claim about Euclidean isometries of the default norms. Signed third component is a reconstruction of ambiguous printed (77), not a literal transcription or approved erratum. No independent Cartesian invariant quadratic identity, spatial derivative, mean-velocity identification, Poisson closure, spatial mass or empirical conclusion. Common fresh compilation and two independent final reviews pending.

- [`JanusAudit.kinetic_triple_measurePreserving`](../lean/JanusAudit/KineticMeasure.lean#L68)

The explicit measurable reassociation sends product Lebesgue measure on Fin 3 -> R to volume.prod (volume.prod volume). No additional hypotheses. Signed third component is a reconstruction of ambiguous printed (77), not a literal transcription or approved erratum. No independent Cartesian invariant quadratic identity, spatial derivative, mean-velocity identification, Poisson closure, spatial mass or empirical conclusion. Common fresh compilation and two independent final reviews pending.

- [`JanusAudit.kinetic_coords_apply`](../lean/JanusAudit/KineticMeasure.lean#L79)

Explicit signed scalar coordinates of the affine velocity change, expanded for arbitrary real x,y,z,c,v under totalized division. Geometric use requires x^2+y^2>0. Signed third component is a reconstruction of ambiguous printed (77), not a literal transcription or approved erratum. No independent Cartesian invariant quadratic identity, spatial derivative, mean-velocity identification, Poisson closure, spatial mass or empirical conclusion. Common fresh compilation and two independent final reviews pending.

- [`JanusAudit.kinetic_coords_axis_not_injective`](../lean/JanusAudit/KineticMeasure.lean#L95)

For every real z and fixed c, kineticCoords 0 0 z c is not injective: the distinct absolute velocities (1,0,0) and (0,0,0) have equal images. Failure of this totalized coordinate formula only, not a physical singularity or a nonexistence theorem for another frame. Signed third component is a reconstruction of ambiguous printed (77), not a literal transcription or approved erratum. No independent Cartesian invariant quadratic identity, spatial derivative, mean-velocity identification, Poisson closure, spatial mass or empirical conclusion. Common fresh compilation and two independent final reviews pending.

- [`JanusAudit.kinetic_coords_measurePreserving`](../lean/JanusAudit/KineticMeasure.lean#L104)

At any fixed position with x^2+y^2>0, and any fixed c in Cartesian velocity space Fin 3 -> R, the explicit map v -> kineticTriple(M*(v-c)) preserves Lebesgue measure to the nested product. This is derived from the explicit determinant and translation invariance. Signed third component is a reconstruction of ambiguous printed (77), not a literal transcription or approved erratum. No independent Cartesian invariant quadratic identity, spatial derivative, mean-velocity identification, Poisson closure, spatial mass or empirical conclusion. Common fresh compilation and two independent final reviews pending.

- [`JanusAudit.kinetic_cartesian_integrable`](../lean/JanusAudit/KineticMeasure.lean#L117)

For x^2+y^2>0 and t,P,Q>0, any real f0 and fixed c, kinetic88 t P Q f0 composed with the explicit kineticCoords is integrable in Cartesian product Lebesgue velocity measure. Signed third component is a reconstruction of ambiguous printed (77), not a literal transcription or approved erratum. No independent Cartesian invariant quadratic identity, spatial derivative, mean-velocity identification, Poisson closure, spatial mass or empirical conclusion. Common fresh compilation and two independent final reviews pending.

- [`JanusAudit.kinetic_cartesian_normalized`](../lean/JanusAudit/KineticMeasure.lean#L125)

For x^2+y^2>0 and t,P,Q>0, any real n and fixed c, integrating kinetic88 t P Q (kinetic89 t P Q n) after the explicit affine velocity change gives n. Reuses the existing kinetic88_normalized; normalization is not a hypothesis. Signed third component is a reconstruction of ambiguous printed (77), not a literal transcription or approved erratum. No independent Cartesian invariant quadratic identity, spatial derivative, mean-velocity identification, Poisson closure, spatial mass or empirical conclusion. Common fresh compilation and two independent final reviews pending.

## MomentumAction

[Source intégrale](../lean/JanusAudit/MomentumAction.lean)

- [`JanusAudit.momentum_transform`](../lean/JanusAudit/MomentumAction.lean#L43)
- [`JanusAudit.momentum_transform_of_congruence`](../lean/JanusAudit/MomentumAction.lean#L52)

Derives the upper-right momentum block of g*mu*transpose(g), hence P_prime=L*P, from the printed congruence law. Real 4x4 L,M,M_prime and four-vectors C,P,P_prime; arbitrary translation C. The second theorem assumes equality of the complete transformed moment matrices, not its momentum consequence. Neither Lorentz preservation, invertibility nor antisymmetry of M is needed for this algebra. The published coadjoint identification and existence/structure of the transformed angular block are not established. No field equations, signed-mass formula (30), quantum time reversal, particle existence or empirical validation. Full fresh compilation, frozen-candidate checks and two independent final reviews remain required.

- [`JanusAudit.timeReversal_momentum`](../lean/JanusAudit/MomentumAction.lean#L64)
- [`JanusAudit.momentum_transform_timeReversal`](../lean/JanusAudit/MomentumAction.lean#L70)

For the specific representative T=diag(-1,1,1,1), T*(E,px,py,pz)=(-E,px,py,pz); the second theorem derives this from the full 5x5 congruence with C=0 and arbitrary real M. All real components, including zero energy and zero momentum. Not an assertion for every retrochronous Lorentz matrix; the generic L_n in (27) must be identity to obtain this representative. No field equations, signed-mass formula (30), quantum time reversal, particle existence or empirical validation. Full fresh compilation, frozen-candidate checks and two independent final reviews remain required.

- [`JanusAudit.timeReversal_momentum_involutive`](../lean/JanusAudit/MomentumAction.lean#L76)
- [`JanusAudit.timeReversal_momentum_fixed_iff`](../lean/JanusAudit/MomentumAction.lean#L82)

Derived domain/degeneracy obligations for (29): T*(T*P)=P and T*P=P iff P(0)=0 for every real four-vector P. Spatial components unrestricted. No division, inverse, square root, mass shell or positive-energy restriction. No field equations, signed-mass formula (30), quantum time reversal, particle existence or empirical validation. Full fresh compilation, frozen-candidate checks and two independent final reviews remain required.

## ChargeConjugation

[Source intégrale](../lean/JanusAudit/ChargeConjugation.lean)

- [`JanusAudit.charge_group_mul_generator`](../lean/JanusAudit/ChargeConjugation.lean#L39)
- [`JanusAudit.charge_generator_mul_group`](../lean/JanusAudit/ChargeConjugation.lean#L48)
- [`JanusAudit.charge_generator_conjugation`](../lean/JanusAudit/ChargeConjugation.lean#L58)
- [`JanusAudit.charge_coadjoint_component`](../lean/JanusAudit/ChargeConjugation.lean#L87)
- [`JanusAudit.charge_coadjoint_component_twice`](../lean/JanusAudit/ChargeConjugation.lean#L98)
- [`JanusAudit.charge_coadjoint_negative_fixed_iff`](../lean/JanusAudit/ChargeConjugation.lean#L108)

Charge component of dual pullback by g_inverse Z g, derived from the generator of (38) and block (43). Real matrices, mu=1 or -1, arbitrary translations, explicit left inverse h*g=1, arbitrary real linear functional F. Charge q=F(E); neither q_prime=mu*q nor involutivity assumed. Twice applied transformation restores charge only; for mu=-1 the fixed charge is exactly zero. Ambient matrix-dual realization restricted to the charge line, not full Lorentz dual identification, quantization, Noether conservation or physical validation. Candidate awaiting fresh common compilation and two independent reviews.

## StaticRadialEinstein

[Source intégrale](../lean/JanusAudit/StaticRadialEinstein.lean)

- [`JanusAudit.static_radial_einstein_gamma`](../lean/JanusAudit/StaticRadialEinstein.lean#L27)

HasDerivAt nu n r, lambda l r and deriv nu nn r; r!=0, sin(theta)!=0. Computes mixed radial Einstein by the full staticRicciOf contractions of staticGammaField and obtains (1-exp(-lambda))/r^2-exp(-lambda)*n/r. No curvature value or matter law assumed. Source: EPJC 84:1226 (2024), publisher PDF p.19 (110a), p.20 (116),(118), SHA256 40bb05a18a09b99901a64b885e298ae472a39aa4d59304402c3d5570024b71f2. Coordinates x0,r,theta,phi; +---; staticRicciOf sign convention. Centre and polar axes excluded, no physical singularity inferred. No conservation, coupling calibration, epsilon prescription, pressure equation, complete Janus solution or empirical validation. Candidate pending fresh common build and two independent final reviews.

- [`JanusAudit.static_radial_einstein_from_metric`](../lean/JanusAudit/StaticRadialEinstein.lean#L49)

Open J, r in J, nu and lambda C2 on J, r>0 and 0<theta<pi. Proves the mixed radial Einstein component of the actual metric connection equals (1-exp(-lambda))/r^2-exp(-lambda)*deriv nu/r. Transfers differentiated connection terms using a proved regular neighbourhood, not pointwise substitution. Source: EPJC 84:1226 (2024), publisher PDF p.19 (110a), p.20 (116),(118), SHA256 40bb05a18a09b99901a64b885e298ae472a39aa4d59304402c3d5570024b71f2. Coordinates x0,r,theta,phi; +---; staticRicciOf sign convention. Centre and polar axes excluded, no physical singularity inferred. No conservation, coupling calibration, epsilon prescription, pressure equation, complete Janus solution or empirical validation. Candidate pending fresh common build and two independent final reviews.

- [`JanusAudit.static_radial_einstein_gradient`](../lean/JanusAudit/StaticRadialEinstein.lean#L84)

Same local C2/open J/positive radius/regular angle hypotheses. Proves r-2*m_geo>0 from m_geo=r*(1-exp(-lambda))/2 and isolates deriv nu/2=(m_geo-r^3*E^r_r/2)/(r*(r-2*m_geo)). Positivity follows within the exponential chart; no physical horizon classification or material identification of mass. Source: EPJC 84:1226 (2024), publisher PDF p.19 (110a), p.20 (116),(118), SHA256 40bb05a18a09b99901a64b885e298ae472a39aa4d59304402c3d5570024b71f2. Coordinates x0,r,theta,phi; +---; staticRicciOf sign convention. Centre and polar axes excluded, no physical singularity inferred. No conservation, coupling calibration, epsilon prescription, pressure equation, complete Janus solution or empirical validation. Candidate pending fresh common build and two independent final reviews.

- [`JanusAudit.static_radial_einstein_affine_witness`](../lean/JanusAudit/StaticRadialEinstein.lean#L107)

Real a,b, r>0, 0<theta<pi; exact constructed family nu(r)=a*r+b, lambda(r)=0. From the actual metric connection obtains E^r_r=-a/r while E^0_0=0. Includes a=0, b arbitrary. Not printed in the source and not asserted to solve matter equations. Source: EPJC 84:1226 (2024), publisher PDF p.19 (110a), p.20 (116),(118), SHA256 40bb05a18a09b99901a64b885e298ae472a39aa4d59304402c3d5570024b71f2. Coordinates x0,r,theta,phi; +---; staticRicciOf sign convention. Centre and polar axes excluded, no physical singularity inferred. No conservation, coupling calibration, epsilon prescription, pressure equation, complete Janus solution or empirical validation. Candidate pending fresh common build and two independent final reviews.

## StaticDivergence

[Source intégrale](../lean/JanusAudit/StaticDivergence.lean)

- [`JanusAudit.static_weighted_radial_from_metric`](../lean/JanusAudit/StaticDivergence.lean#L34)

Full mixed covariant derivative contraction from staticConnection equals the integrated weightedRadialDivergence expression. Assumes nu,lambda differentiable at r, r!=0, sin(theta)!=0; no matter differentiability needed for this operator identity. Coordinates x0,r,theta,phi; signature +---. Physical interpretation r>0, 0<theta<pi. Centre and axes excluded without physical singularity claim. No action-derived conservation, epsilon-mass normalization, full TOV or empirical validation. Candidate pending fresh common compilation and two independent reviews.

- [`JanusAudit.static_weighted_radial_balance`](../lean/JanusAudit/StaticDivergence.lean#L50)

Under additional HasDerivAt Q dQ r and Pr dPr r, derives D_r=-(Q*dPr+Pr*dQ+Q*(nu_prime*(E+Pr)/2+2*(Pr-Pt)/r)). Includes Q(r)=0; no division by weight. E and Pt arbitrary radial functions, no derivatives required. Coordinates x0,r,theta,phi; signature +---. Physical interpretation r>0, 0<theta<pi. Centre and axes excluded without physical singularity claim. No action-derived conservation, epsilon-mass normalization, full TOV or empirical validation. Candidate pending fresh common compilation and two independent reviews.

- [`JanusAudit.static_weighted_radial_conservation_iff`](../lean/JanusAudit/StaticDivergence.lean#L67)

Same derivatives and regular chart, additionally Q(r)!=0. Proves full radial divergence zero iff dPr+nu_prime*(E+Pr)/2+2*(Pr-Pt)/r+Pr*dQ/Q=0. Reuses the integrated reduced conservation criterion. Coordinates x0,r,theta,phi; signature +---. Physical interpretation r>0, 0<theta<pi. Centre and axes excluded without physical singularity claim. No action-derived conservation, epsilon-mass normalization, full TOV or empirical validation. Candidate pending fresh common compilation and two independent reviews.

- [`JanusAudit.static_positive_radial_divergence`](../lean/JanusAudit/StaticDivergence.lean#L87)

Published tensor (115), Q=1,E=rho*c^2,Pr=Pt=epsilon*pressure. With HasDerivAt pressure dp r and pointwise metric differentiability, derives D_r=-(epsilon*dp+nu_prime*(rho*c^2+epsilon*pressure)/2). c,epsilon real constants including zero. No density derivative. Coordinates x0,r,theta,phi; signature +---. Physical interpretation r>0, 0<theta<pi. Centre and axes excluded without physical singularity claim. No action-derived conservation, epsilon-mass normalization, full TOV or empirical validation. Candidate pending fresh common compilation and two independent reviews.

- [`JanusAudit.static_positive_radial_conservation_iff`](../lean/JanusAudit/StaticDivergence.lean#L101)

Same assumptions as positive divergence. Proves D_r=0 iff epsilon*dp=-nu_prime*(rho*c^2+epsilon*pressure)/2. Does not assume or establish D_r=0 independently. Coordinates x0,r,theta,phi; signature +---. Physical interpretation r>0, 0<theta<pi. Centre and axes excluded without physical singularity claim. No action-derived conservation, epsilon-mass normalization, full TOV or empirical validation. Candidate pending fresh common compilation and two independent reviews.

- [`JanusAudit.static_positive_zero_parameter_iff`](../lean/JanusAudit/StaticDivergence.lean#L113)

At epsilon=0, only pointwise metric differentiability and regular chart needed: D_r=0 iff nu_prime=0 or rho=0 or c=0. Pressure arbitrary, no differentiability assumed. Fixed-metric specialization, not a Newtonian limit. Coordinates x0,r,theta,phi; signature +---. Physical interpretation r>0, 0<theta<pi. Centre and axes excluded without physical singularity claim. No action-derived conservation, epsilon-mass normalization, full TOV or empirical validation. Candidate pending fresh common compilation and two independent reviews.

## MatterCrossVariation

[Source intégrale](../lean/JanusAudit/MatterCrossVariation.lean) · [Lecture Markdown](../lean/JanusAudit/MatterCrossVariation.md)

- [`JanusAudit.matter_cross_material_hasDerivAt`](../lean/JanusAudit/MatterCrossVariation.lean#L21)

Actual polynomial directional derivative of L_c(M,phi)=phi^2+c phi(M00-1) along M+tK, phi+t psi. All real parameters; no derivative premise. Audit construction with fixed coordinate covector e0, not published matter.

- [`JanusAudit.matter_cross_density_hasDerivAt`](../lean/JanusAudit/MatterCrossVariation.lean#L33)

Actual simultaneous directional derivative of D_c(N,M,phi)=mu(N)L_c(M,phi), assuming det N!=0 only. Reuses the integrated volume derivative. No action integration or field equation.

- [`JanusAudit.matter_cross_path_diagonal`](../lean/JanusAudit/MatterCrossVariation.lean#L51)

Exact diagonal normal form eta+tK=diag(1+t,-1+t,-1,-1), all real t. Auxiliary for signature qualification of the audit witness.

- [`JanusAudit.matter_cross_lorentz_path`](../lean/JanusAudit/MatterCrossVariation.lean#L60)

Symmetric witness path with determinant t^2-1 nonzero and diagonal signs +--- for -1<t<1. This is a local Lorentz domain, not a physical singularity theorem at the boundary.

- [`JanusAudit.matter_cross_eta_volume`](../lean/JanusAudit/MatterCrossVariation.lean#L78)

Exact eta determinant -1 and volume 1, nondegenerate four-dimensional audit base.

- [`JanusAudit.matter_cross_same_first_data`](../lean/JanusAudit/MatterCrossVariation.lean#L85)

At M=eta, every density in the c-family agrees for all N and phi; the entire N+tH restricted functions agree, hence all first-metric data agree.

- [`JanusAudit.matter_cross_first_hasDerivAt`](../lean/JanusAudit/MatterCrossVariation.lean#L93)

Actual shared first-metric derivative equals -mu(N) tr(N^-1 H) phi^2/2 under det N!=0. Ensures derivative equality is not an artifact of totalized deriv.

- [`JanusAudit.matter_cross_second_hasDerivAt`](../lean/JanusAudit/MatterCrossVariation.lean#L101)

At N=M=eta, phi=1, variation K=diag(1,1,0,0) in M has actual density derivative c. Both metrics are nondegenerate Lorentz at the base.

- [`JanusAudit.matter_cross_underdetermined`](../lean/JanusAudit/MatterCrossVariation.lean#L158)

Exact c=0 versus c=1 witness: equal values and all first-metric derivatives but cross derivatives 0 and 1 at the same metrics and scalar. Does not refute specified Janus matter.

- [`JanusAudit.matter_cross_no_reconstruction`](../lean/JanusAudit/MatterCrossVariation.lean#L181)

At the single base N=M=eta, phi=1, no function of the density value, all first-metric directional derivatives (every H), and two volume values reconstructs the cross derivative for all c in this explicit audit family. This does not claim failure when the entire material functional is specified away from this base.

- [`JanusAudit.matter_cross_isovolume_path`](../lean/JanusAudit/MatterCrossVariation.lean#L118)

For t > -1, the explicitly diagonal inverse metric diag(1+t,-(1+t)^-1,-1,-1) is symmetric with determinant -1, volume 1 and signs +---. Exact volume preservation extends the earlier affine witness; it does not prove a physical singularity or limit at t=-1.

- [`JanusAudit.matter_cross_isovolume_base`](../lean/JanusAudit/MatterCrossVariation.lean#L136)

The exact-volume-preserving inverse-metric path at t=0 equals eta. Hence the previously proved density and all first-metric data at eta apply unchanged; no new material premise.

- [`JanusAudit.matter_cross_isovolume_density`](../lean/JanusAudit/MatterCrossVariation.lean#L141)

For the same audit family with N=eta and scalar phi=1, D_c along diag(1+t,-(1+t)^-1,-1,-1) is exactly 1+c*t and has actual derivative c at zero. Algebraic identity for all real t; Lorentz interpretation only on t>-1. Combined with the path theorem, both volumes are exactly constant while c=0 and c=1 yield distinct cross variations.

## KineticCylindrical

[Source intégrale](../lean/JanusAudit/KineticCylindrical.lean) · [Lecture Markdown](../lean/JanusAudit/KineticCylindrical.md)

- [`JanusAudit.cyl_radius_path`](../lean/JanusAudit/KineticCylindrical.lean#L21)

Actual derivative of sqrt(x(t)^2+y(t)^2), assuming derivatives of x,y and positive radicand only. Real coordinates, R=sqrt(x^2+y^2); transport results assume x^2+y^2>0 and Frechet differentiability of F at the cylindrical state. Absolute velocities, no explicit azimuthal-position dependence or time derivative. No residual-velocity shift, principal-axis identification, Poisson closure, stationarity, axis extension, physical singularity or empirical validation.

- [`JanusAudit.cyl_velocity_path`](../lean/JanusAudit/KineticCylindrical.lean#L32)

Actual quotient/product derivatives of the radial and azimuthal absolute velocities along arbitrary differentiable Cartesian paths. Real coordinates, R=sqrt(x^2+y^2); transport results assume x^2+y^2>0 and Frechet differentiability of F at the cylindrical state. Absolute velocities, no explicit azimuthal-position dependence or time derivative. No residual-velocity shift, principal-axis identification, Poisson closure, stationarity, axis extension, physical singularity or empirical validation.

- [`JanusAudit.cyl_characteristic_rates`](../lean/JanusAudit/KineticCylindrical.lean#L54)

Derives radial rate p, radial acceleration gR+q^2/R and azimuthal acceleration gphi-p*q/R from Cartesian x'=u,y'=v,u'=gx,v'=gy at one point. Real coordinates, R=sqrt(x^2+y^2); transport results assume x^2+y^2>0 and Frechet differentiability of F at the cylindrical state. Absolute velocities, no explicit azimuthal-position dependence or time derivative. No residual-velocity shift, principal-axis identification, Poisson closure, stationarity, axis extension, physical singularity or empirical validation.

- [`JanusAudit.cyl_distribution_path`](../lean/JanusAudit/KineticCylindrical.lean#L88)

Chain rule for a Frechet-differentiable axisymmetric distribution along a Cartesian characteristic, with the derived moving-frame rates. Real coordinates, R=sqrt(x^2+y^2); transport results assume x^2+y^2>0 and Frechet differentiability of F at the cylindrical state. Absolute velocities, no explicit azimuthal-position dependence or time derivative. No residual-velocity shift, principal-axis identification, Poisson closure, stationarity, axis extension, physical singularity or empirical validation.

- [`JanusAudit.cyl_general_path`](../lean/JanusAudit/KineticCylindrical.lean#L114)

General chain rule for the cylindrical pullback along any differentiable Cartesian phase path; supplies the actual six partials. Real coordinates, R=sqrt(x^2+y^2); transport results assume x^2+y^2>0 and Frechet differentiability of F at the cylindrical state. Absolute velocities, no explicit azimuthal-position dependence or time derivative. No residual-velocity shift, principal-axis identification, Poisson closure, stationarity, axis extension, physical singularity or empirical validation.

- [`JanusAudit.cyl_cartesian_partials`](../lean/JanusAudit/KineticCylindrical.lean#L133)

All six genuine Cartesian partial derivatives of the cylindrical pullback at an arbitrary off-axis point, with absolute Cartesian velocity fixed in spatial derivatives. Real coordinates, R=sqrt(x^2+y^2); transport results assume x^2+y^2>0 and Frechet differentiability of F at the cylindrical state. Absolute velocities, no explicit azimuthal-position dependence or time derivative. No residual-velocity shift, principal-axis identification, Poisson closure, stationarity, axis extension, physical singularity or empirical validation.

- [`JanusAudit.cyl_transport_differential`](../lean/JanusAudit/KineticCylindrical.lean#L173)

Combines the six actual partials using linearity of the differential; the Cartesian transport is defined by deriv, not by the desired cylindrical formula. Real coordinates, R=sqrt(x^2+y^2); transport results assume x^2+y^2>0 and Frechet differentiability of F at the cylindrical state. Absolute velocities, no explicit azimuthal-position dependence or time derivative. No residual-velocity shift, principal-axis identification, Poisson closure, stationarity, axis extension, physical singularity or empirical validation.

- [`JanusAudit.cyl_transport_from_cartesian`](../lean/JanusAudit/KineticCylindrical.lean#L191)

Cartesian six-partial transport equals the differential applied to (p,w,gR+q^2/R,gphi-p*q/R,gz); established with affine paths and uniqueness of derivatives. Real coordinates, R=sqrt(x^2+y^2); transport results assume x^2+y^2>0 and Frechet differentiability of F at the cylindrical state. Absolute velocities, no explicit azimuthal-position dependence or time derivative. No residual-velocity shift, principal-axis identification, Poisson closure, stationarity, axis extension, physical singularity or empirical validation.

- [`JanusAudit.cyl_fderiv_components`](../lean/JanusAudit/KineticCylindrical.lean#L215)

Expansion of an arbitrary five-dimensional real Frechet derivative into five actual coordinate partial derivatives; no off-axis condition needed for this linear-calculus helper. Real coordinates, R=sqrt(x^2+y^2); transport results assume x^2+y^2>0 and Frechet differentiability of F at the cylindrical state. Absolute velocities, no explicit azimuthal-position dependence or time derivative. No residual-velocity shift, principal-axis identification, Poisson closure, stationarity, axis extension, physical singularity or empirical validation.

- [`JanusAudit.cyl_transport_partials`](../lean/JanusAudit/KineticCylindrical.lean#L249)

Main off-axis axisymmetric transport formula p*partial_R F+w*partial_z F+(gR+q^2/R)*partial_p F+(gphi-p*q/R)*partial_q F+gz*partial_w F, derived from actual Cartesian derivatives. Real coordinates, R=sqrt(x^2+y^2); transport results assume x^2+y^2>0 and Frechet differentiability of F at the cylindrical state. Absolute velocities, no explicit azimuthal-position dependence or time derivative. No residual-velocity shift, principal-axis identification, Poisson closure, stationarity, axis extension, physical singularity or empirical validation.

- [`JanusAudit.cyl_connection_witness`](../lean/JanusAudit/KineticCylindrical.lean#L270)

Exact signed coordinate probe F=q at (x,y,z,u,v,w)=(1,0,0,1,1,0), g=0, has Cartesian transport -1. Non-vacuity and moving-frame witness; F is not asserted to be a nonnegative integrable density. Real coordinates, R=sqrt(x^2+y^2); transport results assume x^2+y^2>0 and Frechet differentiability of F at the cylindrical state. Absolute velocities, no explicit azimuthal-position dependence or time derivative. No residual-velocity shift, principal-axis identification, Poisson closure, stationarity, axis extension, physical singularity or empirical validation.

- [`JanusAudit.cyl_axis_collapse`](../lean/JanusAudit/KineticCylindrical.lean#L281)

At x=y=0, the totalized cylindrical map identifies two distinct transverse velocities for every z,w. Coordinate information loss only, no physical singularity inference. Real coordinates, R=sqrt(x^2+y^2); transport results assume x^2+y^2>0 and Frechet differentiability of F at the cylindrical state. Absolute velocities, no explicit azimuthal-position dependence or time derivative. No residual-velocity shift, principal-axis identification, Poisson closure, stationarity, axis extension, physical singularity or empirical validation.

## ScalarRadialExchange

[Source intégrale](../lean/JanusAudit/ScalarRadialExchange.lean) · [Lecture Markdown](../lean/JanusAudit/ScalarRadialExchange.md)

- [`JanusAudit.pc2_lagrangian_value_derivative`](../lean/JanusAudit/ScalarRadialExchange.lean#L58)

Actual value derivative of the specified quadratic own scalar Lagrangian: m*phi; all real arguments. Audit model only; no global Janus or empirical validation.

- [`JanusAudit.pc2_lagrangian_velocity_derivative`](../lean/JanusAudit/ScalarRadialExchange.lean#L65)

Actual radial velocity derivative: -gInvRR*phiPrime; all real arguments. Audit model only; no global Janus or empirical validation.

- [`JanusAudit.pc2_lagrangian_metric_derivative`](../lean/JanusAudit/ScalarRadialExchange.lean#L72)

Actual inverse radial metric derivative with scalar jet fixed: -phiPrime^2/2; all real arguments. Audit model only; no global Janus or empirical validation.

- [`JanusAudit.pc2_measure_ne_zero`](../lean/JanusAudit/ScalarRadialExchange.lean#L78)

Reduced static density exp((nu+lambda)/2)*r^2 is nonzero for r!=0; no endpoint or physical singularity conclusion. Audit model only; no global Janus or empirical validation.

- [`JanusAudit.pc2_measure_ratio`](../lean/JanusAudit/ScalarRadialExchange.lean#L84)

For r!=0, reduced h/g density ratio equals radialVolumeFactor nub lamb nu lam; barred numerator, no assumption of constancy. Audit model only; no global Janus or empirical validation.

- [`JanusAudit.pc2_rest_force_eq`](../lean/JanusAudit/ScalarRadialExchange.lean#L92)

Actual phi derivative of the remainder density equals mu_h*beta*psi. Remainder L_h=-X_h(psi)/2+n*psi^2/2+beta*phi*psi has no phi derivative. No field or barred metric differentiability required for this partial derivative. Audit model only; no global Janus or empirical validation.

- [`JanusAudit.pc2_momentum_from_lagrangian`](../lean/JanusAudit/ScalarRadialExchange.lean#L101)

Actual velocity derivative of the own density equals the defined radial canonical momentum, with fields and metric values held fixed. Audit model only; no global Janus or empirical validation.

- [`JanusAudit.pc2_source_hilbert_diagonal`](../lean/JanusAudit/ScalarRadialExchange.lean#L113)

Componentwise Hilbert rule (84) evaluated for a radial jet gives the anisotropic mixed source diag(K+V,-K+V,K+V,K+V); computed metric derivative, not a general functional variation theorem. Audit model only; no global Janus or empirical validation.

- [`JanusAudit.pc2_own_euler_eq`](../lean/JanusAudit/ScalarRadialExchange.lean#L127)

Explicit reduced Euler operator mu_g*[m*phi-exp(-lambda)*(phiSecond+((nuPrime-lambdaPrime)/2+2/r)*phiPrime)]. HasDerivAt nu,lambda,phi and deriv phi at r; r!=0. No conservation premise. Audit model only; no global Janus or empirical validation.

- [`JanusAudit.pc2_radial_off_shell`](../lean/JanusAudit/ScalarRadialExchange.lean#L146)

Full positive coordinate radial divergence from staticConnection equals the computed scalar Euler residual times phiPrime. Pointwise derivatives nu,lambda,phi,deriv phi; r!=0 and sin(theta)!=0. No matter equation assumed. Audit model only; no global Janus or empirical validation.

- [`JanusAudit.pc2_radial_exchange`](../lean/JanusAudit/ScalarRadialExchange.lean#L166)

On the explicit full phi Euler-Lagrange equation (own density Euler + remainder force =0), Div_g(T)_r = -q*beta*psi*phiPrime with q=mu_h/mu_g. Pointwise derivatives as above, regular spherical chart. The psi and Einstein equations are not needed for this implication and are not solved. Audit model only; no global Janus or empirical validation.

- [`JanusAudit.pc2_radial_conserved_of_decoupled`](../lean/JanusAudit/ScalarRadialExchange.lean#L190)

Structural beta=0 removes phi from remainder. The explicit full phi material equation implies radial conservation; no conservation hypothesis and no division by phi,phiPrime or beta. Audit model only; no global Janus or empirical validation.

- [`JanusAudit.pc2_radial_conserved_iff`](../lean/JanusAudit/ScalarRadialExchange.lean#L204)

Under the same full phi material equation and regularity, radial conservation iff beta=0 or psi=0 or phiPrime=0. Positivity of q excludes a zero-volume-ratio branch on the regular chart. Audit model only; no global Janus or empirical validation.

- [`JanusAudit.pc2_decoupled_inverse_witness`](../lean/JanusAudit/ScalarRadialExchange.lean#L220)

Nonconstant witness phi=1/r,psi=0,m=n=beta=0 on the flat static background: full phi material equation and radial conservation hold for r!=0,sin(theta)!=0. Does not solve the Einstein equations for the nonzero stress. Audit model only; no global Janus or empirical validation.

## JeansTimes

[Source intégrale](../lean/JanusAudit/JeansTimes.lean) · [Lecture Markdown](../lean/JanusAudit/JeansTimes.md)

- [`JanusAudit.jeansTime_pos`](../lean/JanusAudit/JeansTimes.lean#L26)

Positivity of the printed time expression for G>0 and rho>0. Scalar algebra of (107) only; no dispersion derivation, nonlinear formation, common physical clock identification or empirical validation.

- [`JanusAudit.jeansTime_ratio`](../lean/JanusAudit/JeansTimes.lean#L32)

Exact ratio t(G,sigma)/t(G,rho)=sqrt(rho/sigma) for G,rho,sigma>0; sigma represents abs(rhoBar). No density ordering assumed. Scalar algebra of (107) only; no dispersion derivation, nonlinear formation, common physical clock identification or empirical validation.

- [`JanusAudit.jeansTime_le_factor_iff`](../lean/JanusAudit/JeansTimes.lean#L43)

Sharp quantitative criterion t(G,sigma)<=epsilon*t(G,rho) iff rho<=epsilon^2*sigma for G,rho,sigma>0 and epsilon>=0. A small epsilon requires its explicit density condition; not inferred from rho<sigma. Scalar algebra of (107) only; no dispersion derivation, nonlinear formation, common physical clock identification or empirical validation.

- [`JanusAudit.jeansTime_lt_iff`](../lean/JanusAudit/JeansTimes.lean#L51)

Strict order reversal t(G,sigma)<t(G,rho) iff rho<sigma for G,rho,sigma>0. Scalar algebra of (107) only; no dispersion derivation, nonlinear formation, common physical clock identification or empirical validation.

- [`JanusAudit.jeansTime_le_tenth_iff`](../lean/JanusAudit/JeansTimes.lean#L60)

Factor-ten criterion t(G,sigma)<=t(G,rho)/10 iff 100*rho<=sigma for G,rho,sigma>0. Scalar algebra of (107) only; no dispersion derivation, nonlinear formation, common physical clock identification or empirical validation.

- [`JanusAudit.jeansTime_strict_order_not_tenth`](../lean/JanusAudit/JeansTimes.lean#L74)

Exact counterexample G=1,rho=1,sigma=4: the barred time is strictly shorter but is not at most one tenth of the other time. Scalar algebra of (107) only; no dispersion derivation, nonlinear formation, common physical clock identification or empirical validation.

- [`JanusAudit.jeansTime_of_nonpos_product`](../lean/JanusAudit/JeansTimes.lean#L84)

Totalized real expression equals zero when G*rho<=0, including G=0 or rho=0. This is not a physical limit or a divergence theorem. Scalar algebra of (107) only; no dispersion derivation, nonlinear formation, common physical clock identification or empirical validation.

</details>
