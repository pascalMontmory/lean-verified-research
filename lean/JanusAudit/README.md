# Janus

[Accueil](../../README.fr.md) · [English overview](../../README.md) · [Vérification](../../verification/latest.json)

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
[Lean : timeReversal_det](Lorentz.md) ·
[Lean : spacetimeReversal_det](Lorentz.md) ·
[Lean : timeReversal_preserves](Lorentz.md) ·
[Lean : spacetimeReversal_preserves](Lorentz.md).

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
[Lean : flrw_determinant](FLRW.md) ·
[Lean : flrw_determinant_ratio](FLRW.md) ·
[Lean : flrw_volume_factor_eq_abs_cube](FLRWVolume.md).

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
[Lean : flrw_scalar_from_metric_of_contDiffOn_Ioo](FLRWEinstein.md) ·
[Lean : flrw_einstein_mixed_from_metric_of_contDiffOn_Ioo](FLRWEinstein.md) ·
[Lean : flrw_einstein_divergence_from_metric_of_contDiffOn_Ioo](FLRWEinsteinDivergence.md).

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
[Lean : flrw_isotropic_divergence_time_from_metric](FLRWDivergence.md) ·
[Lean : flrw_isotropic_energy_balance](FLRWDivergence.md) ·
[Lean : flrw_dust_divergence_iff_energy_constant_on_Ioo](FLRWDivergence.md).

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
[Lean : dust_first_integral_on_Ioo](FirstIntegral.md) ·
[Lean : dust_first_integral_converse_at](FirstIntegral.md) ·
[Lean : dust_first_integral_constant_counterexample](FirstIntegral.md).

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
[Lean : dust_constraints_C3_on_Ioo](DustConstraints.md).

### Changement de temps

Pour des fonctions deux fois dérivables, la composition satisfait :

$$
\frac{d^2}{dt^2}a(\chi(t))
=a''(\chi(t))\bigl(\chi'(t)\bigr)^2
+a'(\chi(t))\chi''(t).
$$

Le terme en $\chi''$ est essentiel pour un changement de temps non affine.
[Lean : time_change_second_deriv](TimeChange.md).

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
[Lean : geometricMass_eq](GeometricMass.md) ·
[Lean : pressure_eq_of_hydrostatic](Hydrostatic.md) ·
[Lean : static_mass_eq_geometricMass](StaticMassCentral.md).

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
[Lean : weighted_isotropic_conservation_iff](WeightedConservation.md) ·
[Lean : radial_volume_logDeriv](WeightedConservation.md).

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
[Lean : hilbert_volume_hasDerivAt](HilbertVolume.md).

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
[Lean : kinetic88_integrable](KineticGaussian.md) ·
[Lean : kinetic88_normalized](KineticGaussian.md).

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
[Dérivée](MatterCrossVariation.md) ·
[Chemin et obstruction](MatterCrossVariation.md).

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
[Transport, témoin et limite sur l'axe](KineticCylindrical.md).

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
[Échange, critère et témoin](ScalarRadialExchange.md).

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

[Énoncés et preuves du module JeansTimes](JeansTimes.md)

## Lecture complète sans ouvrir les fichiers Lean

**320 déclarations dans 49 modules.** Chaque lien Markdown contient les énoncés et les preuves intégrales, avec la même empreinte que la source contrôlée.

| Module | Déclarations | Lecture Markdown | Source compilée |
| --- | ---: | --- | --- |
| Lorentz | 8 | [Lorentz.md](Lorentz.md) | [Lorentz.lean](Lorentz.lean) |
| FLRW | 3 | [FLRW.md](FLRW.md) | [FLRW.lean](FLRW.lean) |
| Acceleration | 2 | [Acceleration.md](Acceleration.md) | [Acceleration.lean](Acceleration.lean) |
| TOVComparison | 5 | [TOVComparison.md](TOVComparison.md) | [TOVComparison.lean](TOVComparison.lean) |
| GeometricMass | 3 | [GeometricMass.md](GeometricMass.md) | [GeometricMass.lean](GeometricMass.lean) |
| Hydrostatic | 6 | [Hydrostatic.md](Hydrostatic.md) | [Hydrostatic.lean](Hydrostatic.lean) |
| StaticMetrics | 11 | [StaticMetrics.md](StaticMetrics.md) | [StaticMetrics.lean](StaticMetrics.lean) |
| WeightedConservation | 11 | [WeightedConservation.md](WeightedConservation.md) | [WeightedConservation.lean](WeightedConservation.lean) |
| FirstIntegral | 7 | [FirstIntegral.md](FirstIntegral.md) | [FirstIntegral.lean](FirstIntegral.lean) |
| TimeChange | 8 | [TimeChange.md](TimeChange.md) | [TimeChange.lean](TimeChange.lean) |
| DustConstraints | 6 | [DustConstraints.md](DustConstraints.md) | [DustConstraints.lean](DustConstraints.lean) |
| FLRWCurvature | 9 | [FLRWCurvature.md](FLRWCurvature.md) | [FLRWCurvature.lean](FLRWCurvature.lean) |
| FLRWLocal | 4 | [FLRWLocal.md](FLRWLocal.md) | [FLRWLocal.lean](FLRWLocal.lean) |
| FLRWRegularity | 3 | [FLRWRegularity.md](FLRWRegularity.md) | [FLRWRegularity.lean](FLRWRegularity.lean) |
| FLRWRicci22 | 13 | [FLRWRicci22.md](FLRWRicci22.md) | [FLRWRicci22.lean](FLRWRicci22.lean) |
| FLRWRicci22Witness | 1 | [FLRWRicci22Witness.md](FLRWRicci22Witness.md) | [FLRWRicci22Witness.lean](FLRWRicci22Witness.lean) |
| FLRWVolume | 6 | [FLRWVolume.md](FLRWVolume.md) | [FLRWVolume.lean](FLRWVolume.lean) |
| FLRWNegativeVolume | 1 | [FLRWNegativeVolume.md](FLRWNegativeVolume.md) | [FLRWNegativeVolume.lean](FLRWNegativeVolume.lean) |
| FLRWDivergence | 8 | [FLRWDivergence.md](FLRWDivergence.md) | [FLRWDivergence.lean](FLRWDivergence.lean) |
| StaticConnection | 6 | [StaticConnection.md](StaticConnection.md) | [StaticConnection.lean](StaticConnection.lean) |
| StaticEinstein | 5 | [StaticEinstein.md](StaticEinstein.md) | [StaticEinstein.lean](StaticEinstein.lean) |
| StaticEinsteinWitness | 1 | [StaticEinsteinWitness.md](StaticEinsteinWitness.md) | [StaticEinsteinWitness.lean](StaticEinsteinWitness.lean) |
| FLRWRicciCompletion | 3 | [FLRWRicciCompletion.md](FLRWRicciCompletion.md) | [FLRWRicciCompletion.lean](FLRWRicciCompletion.lean) |
| FLRWEinstein | 3 | [FLRWEinstein.md](FLRWEinstein.md) | [FLRWEinstein.lean](FLRWEinstein.lean) |
| FLRWEinsteinDivergence | 3 | [FLRWEinsteinDivergence.md](FLRWEinsteinDivergence.md) | [FLRWEinsteinDivergence.lean](FLRWEinsteinDivergence.lean) |
| FLRWIndexContraction | 10 | [FLRWIndexContraction.md](FLRWIndexContraction.md) | [FLRWIndexContraction.lean](FLRWIndexContraction.lean) |
| StaticMassCentral | 12 | [StaticMassCentral.md](StaticMassCentral.md) | [StaticMassCentral.lean](StaticMassCentral.lean) |
| HilbertVolume | 13 | [HilbertVolume.md](HilbertVolume.md) | [HilbertVolume.lean](HilbertVolume.lean) |
| LinkedVariationTests | 8 | [LinkedVariationTests.md](LinkedVariationTests.md) | [LinkedVariationTests.lean](LinkedVariationTests.lean) |
| LinkedVariationLocalization | 4 | [LinkedVariationLocalization.md](LinkedVariationLocalization.md) | [LinkedVariationLocalization.lean](LinkedVariationLocalization.lean) |
| HilbertComponents | 13 | [HilbertComponents.md](HilbertComponents.md) | [HilbertComponents.lean](HilbertComponents.lean) |
| HilbertIntegral | 4 | [HilbertIntegral.md](HilbertIntegral.md) | [HilbertIntegral.lean](HilbertIntegral.lean) |
| HilbertCompact | 4 | [HilbertCompact.md](HilbertCompact.md) | [HilbertCompact.lean](HilbertCompact.lean) |
| HilbertCoordinates | 4 | [HilbertCoordinates.md](HilbertCoordinates.md) | [HilbertCoordinates.lean](HilbertCoordinates.lean) |
| HilbertRelative | 2 | [HilbertRelative.md](HilbertRelative.md) | [HilbertRelative.lean](HilbertRelative.lean) |
| KineticLocal | 7 | [KineticLocal.md](KineticLocal.md) | [KineticLocal.lean](KineticLocal.lean) |
| PressureEquivariance | 11 | [PressureEquivariance.md](PressureEquivariance.md) | [PressureEquivariance.lean](PressureEquivariance.lean) |
| HilbertBiVolume | 5 | [HilbertBiVolume.md](HilbertBiVolume.md) | [HilbertBiVolume.lean](HilbertBiVolume.lean) |
| KineticNormalization | 6 | [KineticNormalization.md](KineticNormalization.md) | [KineticNormalization.lean](KineticNormalization.lean) |
| KineticGaussian | 4 | [KineticGaussian.md](KineticGaussian.md) | [KineticGaussian.lean](KineticGaussian.lean) |
| KineticMeasure | 9 | [KineticMeasure.md](KineticMeasure.md) | [KineticMeasure.lean](KineticMeasure.lean) |
| MomentumAction | 6 | [MomentumAction.md](MomentumAction.md) | [MomentumAction.lean](MomentumAction.lean) |
| ChargeConjugation | 6 | [ChargeConjugation.md](ChargeConjugation.md) | [ChargeConjugation.lean](ChargeConjugation.lean) |
| StaticRadialEinstein | 4 | [StaticRadialEinstein.md](StaticRadialEinstein.md) | [StaticRadialEinstein.lean](StaticRadialEinstein.lean) |
| StaticDivergence | 6 | [StaticDivergence.md](StaticDivergence.md) | [StaticDivergence.lean](StaticDivergence.lean) |
| MatterCrossVariation | 13 | [MatterCrossVariation.md](MatterCrossVariation.md) | [MatterCrossVariation.lean](MatterCrossVariation.lean) |
| KineticCylindrical | 12 | [KineticCylindrical.md](KineticCylindrical.md) | [KineticCylindrical.lean](KineticCylindrical.lean) |
| ScalarRadialExchange | 14 | [ScalarRadialExchange.md](ScalarRadialExchange.md) | [ScalarRadialExchange.lean](ScalarRadialExchange.lean) |
| JeansTimes | 7 | [JeansTimes.md](JeansTimes.md) | [JeansTimes.lean](JeansTimes.lean) |
