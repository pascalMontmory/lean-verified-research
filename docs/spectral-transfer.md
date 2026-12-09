# Certificats spectraux

[Accueil](../README.fr.md) · [English overview](../README.md) · [Vérification](../verification/latest.json)

25 théorèmes. Les formules, domaines et hypothèses exacts figurent dans les déclarations Lean liées ci-dessous.

Les descriptions de portée sont des aides de lecture. Le contrôle Lean porte sur le type exact de chaque théorème. Les numéros d’équations renvoient à leur contexte scientifique, sans certifier intégralement les publications sources.

## Moments et taux effectif

Pour un ensemble fini de modes, on définit :

$$
M_k(t)=\sum_iw_ie_i^ke^{-te_i},\qquad M_k'(t)=-M_{k+1}(t).
$$

Lorsque $M_0(t)\ne0$, les poids normalisés sont
$p_i(t)=w_ie^{-te_i}/M_0(t)$. Le taux effectif vérifie :

$$
\frac{d}{dt}\frac{M_1(t)}{M_0(t)}
=-\left[\frac{M_2(t)}{M_0(t)}-
\left(\frac{M_1(t)}{M_0(t)}\right)^2\right]
=-\operatorname{Var}_{p(t)}(e).
$$

Pour interpréter cette expression comme une variance probabiliste, les poids
doivent être positifs ou nuls et normalisés. Le théorème algébrique distingue
ces hypothèses de la condition de dénominateur non nul.
[Lean : moment_derivative](../lean/SpectralTransfer.lean#L90) ·
[Lean : finite_rate_derivative_eq_neg_variance](../lean/SpectralTransfer.lean#L134).

### Une variance nulle contraint les modes portés

Pour $p_i\ge0$ et $\sum_i p_i=1$ :

$$
\operatorname{Var}_p(e)=\sum_i p_i e_i^2-
\left(\sum_i p_i e_i\right)^2.
$$

Si cette variance est nulle, chaque mode de poids strictement positif est
égal à la moyenne.
[Lean : variance_eq_second_moment](../lean/SpectralTransfer.lean#L29) ·
[Lean : zero_variance_forces_supported_mode](../lean/SpectralTransfer.lean#L46).

### Quatre valeurs ne certifient pas une décroissance exponentielle

Le module construit une suite à deux modes $A_n$ et $B_n=1/(n+1)$ telles que :

$$
A_n=B_n\quad(0\le n\le3),\qquad
\exists q\in(0,1),\ \forall n,\ A_n\le q^n,
$$

$$
\nexists C\in\mathbb R,\ q\in[0,1),\ \forall n,\ B_n\le Cq^n.
$$

Ce contre-exemple est exact ; l'accord des premiers échantillons ne détermine
pas le comportement de la suite entière.
[Lean : four_samples_do_not_determine_exponential_decay](../lean/SpectralTransfer.lean#L210).

## Catalogue exhaustif des preuves

Les formules ci-dessus donnent une lecture mathématique des résultats principaux. Le catalogue conserve les **25 déclarations**, leurs hypothèses exactes, leurs références et leurs limites. Il comprend aussi les lemmes intermédiaires et les contre-exemples. La notation de cette page ne remplace pas le type Lean.

<details>
<summary>Ouvrir les 25 déclarations et leurs sources Lean</summary>

## SpectralTransfer

[Source intégrale](../lean/SpectralTransfer.lean)

- [`SpectralTransfer.contamination_no_exponential_bound`](../lean/SpectralTransfer.lean#L287)
- [`SpectralTransfer.contamination_uniformly_small`](../lean/SpectralTransfer.lean#L274)
- [`SpectralTransfer.effective_rate_derivative`](../lean/SpectralTransfer.lean#L75)
- [`SpectralTransfer.finite_effective_rate_derivative`](../lean/SpectralTransfer.lean#L103)
- [`SpectralTransfer.finite_rate_derivative_eq_neg_variance`](../lean/SpectralTransfer.lean#L134)
- [`SpectralTransfer.four_samples_do_not_determine_exponential_decay`](../lean/SpectralTransfer.lean#L210)
- [`SpectralTransfer.four_samples_equal`](../lean/SpectralTransfer.lean#L159)
- [`SpectralTransfer.gapless_le_one`](../lean/SpectralTransfer.lean#L189)
- [`SpectralTransfer.gapless_no_exponential_bound`](../lean/SpectralTransfer.lean#L202)
- [`SpectralTransfer.gapless_not_summable`](../lean/SpectralTransfer.lean#L194)
- [`SpectralTransfer.gapless_positive`](../lean/SpectralTransfer.lean#L185)
- [`SpectralTransfer.moment_derivative`](../lean/SpectralTransfer.lean#L90)
- [`SpectralTransfer.node_bounds`](../lean/SpectralTransfer.lean#L151)
- [`SpectralTransfer.normalized_balance`](../lean/SpectralTransfer.lean#L62)
- [`SpectralTransfer.support_endpoint_lower_bound`](../lean/SpectralTransfer.lean#L258)
- [`SpectralTransfer.support_polynomial_nonneg`](../lean/SpectralTransfer.lean#L222)
- [`SpectralTransfer.support_polynomial_sum`](../lean/SpectralTransfer.lean#L228)
- [`SpectralTransfer.tilted_moment`](../lean/SpectralTransfer.lean#L123)
- [`SpectralTransfer.tilted_weight_normalized`](../lean/SpectralTransfer.lean#L115)
- [`SpectralTransfer.twoMode_contraction`](../lean/SpectralTransfer.lean#L169)
- [`SpectralTransfer.twoMode_exponential_bound`](../lean/SpectralTransfer.lean#L175)
- [`SpectralTransfer.twoMode_nonneg`](../lean/SpectralTransfer.lean#L163)
- [`SpectralTransfer.variance_eq_second_moment`](../lean/SpectralTransfer.lean#L29)
- [`SpectralTransfer.variance_nonneg`](../lean/SpectralTransfer.lean#L25)
- [`SpectralTransfer.zero_variance_forces_supported_mode`](../lean/SpectralTransfer.lean#L46)

Finite spectral identities and counterexamples to inferring a positive spectral gap from finitely many moments. No resolution of Riemann, Yang–Mills or Navier–Stokes.

</details>
