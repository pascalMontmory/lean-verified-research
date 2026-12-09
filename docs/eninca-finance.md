# EnincaFinance

[Accueil](../README.fr.md) · [English overview](../README.md) · [Vérification](../verification/latest.json)

54 théorèmes. Les formules, domaines et hypothèses exacts figurent dans les déclarations Lean liées ci-dessous.

Les descriptions de portée sont des aides de lecture. Le contrôle Lean porte sur le type exact de chaque théorème. Les numéros d’équations renvoient à leur contexte scientifique, sans certifier intégralement les publications sources.

## Équations comptables et invariants

### Valeur nette d'une vente

Notons $q_r$ la quantité revendable après frais en actif de base, $s$ la
quantité vendue, $p_s$ son prix, $f_s$ le taux de frais de vente dans la
devise de cotation, $p_m$ le prix de valorisation du reliquat et $C$ les
autres coûts définis par `Terms`. Le journal construit satisfait :

$$
V=(q_r-s)p_m+s(1-f_s)p_s-C.
$$

Pour une position entièrement revendue, avec $q_r>0$ et $f_s<1$ :

$$
V\ge0\quad\Longleftrightarrow\quad
p_s\ge\frac{C}{q_r(1-f_s)}.
$$

Les conversions des frais en devises tierces sont incluses dans $C$. Ce sont
des identités du journal formalisé, pas une garantie de profit ou d'exécution.
[Lean : value_reduction](../lean/EnincaFinance/SpotLedger.lean#L94) ·
[Lean : closed_threshold](../lean/EnincaFinance/SpotLedger.lean#L102).

### Frais nets : une seule comptabilisation

Pour un principal $P$ et des frais $F$ dans le même actif, remplacer un
mouvement net par deux mouvements conserve tous les soldes et la valeur :

$$
\operatorname{solde}\bigl([P-F]\mathbin{+\!+}J\bigr)
=\operatorname{solde}\bigl([P,-F]\mathbin{+\!+}J\bigr).
$$

La notation $+\!+$ désigne la concaténation de listes de mouvements.
[Lean : net_fee_equivalent](../lean/EnincaFinance/NetFee.lean#L11).

### Réservation et libération

Pour un état valide, une réservation d'un montant entier $q$ dans l'actif
$a$ réussit exactement lorsque :

$$
R_a+q\le B_a,
$$

où $R_a$ est le montant déjà réservé et $B_a$ le solde.
[Lean : reserve_success_iff_capacity](../lean/EnincaFinance/ReservationCapacity.lean#L17).

La transition de libération, identifiée par $k$, est idempotente sur l'état :

$$
\operatorname{next}(\operatorname{next}(S,k),k)
=\operatorname{next}(S,k).
$$

Le statut de réponse peut distinguer la première libération d'une répétition.
La preuve concerne l'état et conserve les soldes, sous les invariants précisés
dans les théorèmes de correction. Elle ne certifie pas un serveur de marché.
[Lean : state_idempotent](../lean/EnincaFinance/FullRelease.lean#L116) ·
[Lean : release_sound](../lean/EnincaFinance/FullRelease.lean#L147).

## Catalogue exhaustif des preuves

Les formules ci-dessus donnent une lecture mathématique des résultats principaux. Le catalogue conserve les **54 déclarations**, leurs hypothèses exactes, leurs références et leurs limites. Il comprend aussi les lemmes intermédiaires et les contre-exemples. La notation de cette page ne remplace pas le type Lean.

<details>
<summary>Ouvrir les 54 déclarations et leurs sources Lean</summary>

## SpotLedger

[Source intégrale](../lean/EnincaFinance/SpotLedger.lean)

- [`EnincaFinance.Spot.fee_once`](../lean/EnincaFinance/SpotLedger.lean#L78)
- [`EnincaFinance.Spot.balance_reduction`](../lean/EnincaFinance/SpotLedger.lean#L83)
- [`EnincaFinance.Spot.value_reduction`](../lean/EnincaFinance/SpotLedger.lean#L94)
- [`EnincaFinance.Spot.closed_threshold`](../lean/EnincaFinance/SpotLedger.lean#L102)

Constructed ten-movement journal on four distinct assets over real numbers. Fee slots counted once, balances and valuation reduced. Closed threshold requires resellable>0 and sellQuoteRate<1. No platform decoder, state witness, liquidity or completeness proof.

## NetFee

[Source intégrale](../lean/EnincaFinance/NetFee.lean)

- [`EnincaFinance.Spot.net_fee_equivalent`](../lean/EnincaFinance/NetFee.lean#L11)

Same-asset net versus separate fee, real arithmetic and common valuation rate; arbitrary suffix. All balances and valuation preserved, not metadata. No platform correspondence.

## Reservation

[Source intégrale](../lean/EnincaFinance/Reservation.lean)

- [`EnincaFinance.Reservation.reserve_some_iff`](../lean/EnincaFinance/Reservation.lean#L43)
- [`EnincaFinance.Reservation.reserve_none_iff`](../lean/EnincaFinance/Reservation.lean#L54)
- [`EnincaFinance.Reservation.reserve_preserves`](../lean/EnincaFinance/Reservation.lean#L62)

Pure Nat reservation for arbitrary decidable asset type. Success preserves Valid from Valid input, all balances and other assets, with exact availability decrement. No order identity, external-state fidelity, settlement, rounding or profit claim.

## ReservationCapacity

[Source intégrale](../lean/EnincaFinance/ReservationCapacity.lean)

- [`EnincaFinance.Reservation.reserve_success_iff_capacity`](../lean/EnincaFinance/ReservationCapacity.lean#L17)

Exact success/capacity equivalence for the actual reserve function on Valid Nat states; no external initialization, identity or settlement claim.

## IdentifiedReservation

[Source intégrale](../lean/EnincaFinance/IdentifiedReservation.lean)

- [`EnincaFinance.IdentifiedReservation.lookup_none_iff`](../lean/EnincaFinance/IdentifiedReservation.lean#L53)
- [`EnincaFinance.IdentifiedReservation.replay`](../lean/EnincaFinance/IdentifiedReservation.lean#L61)
- [`EnincaFinance.IdentifiedReservation.conflict`](../lean/EnincaFinance/IdentifiedReservation.lean#L65)
- [`EnincaFinance.IdentifiedReservation.fresh_success`](../lean/EnincaFinance/IdentifiedReservation.lean#L70)
- [`EnincaFinance.IdentifiedReservation.fresh_failure`](../lean/EnincaFinance/IdentifiedReservation.lean#L76)
- [`EnincaFinance.IdentifiedReservation.fresh_success_exact`](../lean/EnincaFinance/IdentifiedReservation.lean#L83)
- [`EnincaFinance.IdentifiedReservation.fresh_capacity`](../lean/EnincaFinance/IdentifiedReservation.lean#L95)
- [`EnincaFinance.IdentifiedReservation.state_idempotent`](../lean/EnincaFinance/IdentifiedReservation.lean#L104)
- [`EnincaFinance.IdentifiedReservation.fresh_preserves`](../lean/EnincaFinance/IdentifiedReservation.lean#L115)
- [`EnincaFinance.IdentifiedReservation.step_preserves`](../lean/EnincaFinance/IdentifiedReservation.lean#L131)
- [`EnincaFinance.IdentifiedReservation.lookup_persists`](../lean/EnincaFinance/IdentifiedReservation.lean#L146)
- [`EnincaFinance.IdentifiedReservation.run_preserves`](../lean/EnincaFinance/IdentifiedReservation.lean#L161)
- [`EnincaFinance.IdentifiedReservation.lookup_run`](../lean/EnincaFinance/IdentifiedReservation.lean#L173)
- [`EnincaFinance.IdentifiedReservation.replay_after_run`](../lean/EnincaFinance/IdentifiedReservation.lean#L181)
- [`EnincaFinance.IdentifiedReservation.created_replay_after_run`](../lean/EnincaFinance/IdentifiedReservation.lean#L186)

Calculable serial identified reservation on the unchanged Nat State/Request: exact branches, full-state projection idempotence, Valid and key uniqueness preservation, unchanged balances and exact availability decrement, persistent first-match associations through finite chained calls. Idempotence and lookup persistence need neither Valid nor Unique; invariant preservation needs both initial invariants. No Owned, release, eviction, durable concurrency, external funds, fees or profit claim.

## ReservationOwnership

[Source intégrale](../lean/EnincaFinance/ReservationOwnership.lean)

- [`EnincaFinance.ReservationOwnership.owned_empty`](../lean/EnincaFinance/ReservationOwnership.lean#L33)
- [`EnincaFinance.ReservationOwnership.next_preserves_owned`](../lean/EnincaFinance/ReservationOwnership.lean#L42)
- [`EnincaFinance.ReservationOwnership.run_preserves_owned`](../lean/EnincaFinance/ReservationOwnership.lean#L64)
- [`EnincaFinance.ReservationOwnership.run_preserves`](../lean/EnincaFinance/ReservationOwnership.lean#L73)
- [`EnincaFinance.ReservationOwnership.run_from_empty`](../lean/EnincaFinance/ReservationOwnership.lean#L84)

For arbitrary decidable Asset/Id, fixed E : Asset -> Nat, and finite registry/calls: Owned is preserved from initial Owned, without Valid/Unique. Empty initialization sets E=initial reserved. Combined run_preserves requires initial Valid, Unique and Owned; run_from_empty requires only initial Valid. Fixed inherited reserve, Nat atoms and serial finite calls through unchanged next/run only. No release, settlement, fees, adapter, eviction, concurrency, real funds or external ownership guarantee; no originality claim.

## FullRelease

[Source intégrale](../lean/EnincaFinance/FullRelease.lean)

- [`EnincaFinance.FullRelease.active_absent`](../lean/EnincaFinance/FullRelease.lean#L64)
- [`EnincaFinance.FullRelease.mass_split`](../lean/EnincaFinance/FullRelease.lean#L77)
- [`EnincaFinance.FullRelease.unknown`](../lean/EnincaFinance/FullRelease.lean#L102)
- [`EnincaFinance.FullRelease.replay`](../lean/EnincaFinance/FullRelease.lean#L105)
- [`EnincaFinance.FullRelease.underfunded`](../lean/EnincaFinance/FullRelease.lean#L109)
- [`EnincaFinance.FullRelease.state_idempotent`](../lean/EnincaFinance/FullRelease.lean#L116)
- [`EnincaFinance.FullRelease.funded_owned`](../lean/EnincaFinance/FullRelease.lean#L128)
- [`EnincaFinance.FullRelease.release_sound`](../lean/EnincaFinance/FullRelease.lean#L147)
- [`EnincaFinance.FullRelease.next_preserves`](../lean/EnincaFinance/FullRelease.lean#L181)
- [`EnincaFinance.FullRelease.next_frame`](../lean/EnincaFinance/FullRelease.lean#L191)
- [`EnincaFinance.FullRelease.run_frame`](../lean/EnincaFinance/FullRelease.lean#L206)
- [`EnincaFinance.FullRelease.run_preserves`](../lean/EnincaFinance/FullRelease.lean#L217)
- [`EnincaFinance.FullRelease.replay_after_run`](../lean/EnincaFinance/FullRelease.lean#L223)
- [`EnincaFinance.FullRelease.released_replay_after_run`](../lean/EnincaFinance/FullRelease.lean#L232)
- [`EnincaFinance.FullRelease.initialized`](../lean/EnincaFinance/FullRelease.lean#L249)

Fixed history, sequential full release of intact reservations, Nat amounts and fixed E. mass_split requires Unique, known active key; funded_owned additionally initial ActiveOwned; release_sound initial WF. Full-state idempotence and frame/replay theorems do not require WF; run_preserves requires it. initialized reuses the existing creation theorem for D=[] only. No mixed lifecycle, partial settlement, fees, external funds, concurrency or durability guarantee. Candidate pending common compilation and two reviews.

## FullReleaseChecks

[Source intégrale](../lean/EnincaFinance/FullReleaseChecks.lean)

- [`EnincaFinance.FullRelease.Checks.inherited_and_other_asset`](../lean/EnincaFinance/FullReleaseChecks.lean#L23)
- [`EnincaFinance.FullRelease.Checks.replay_current_state`](../lean/EnincaFinance/FullReleaseChecks.lean#L31)
- [`EnincaFinance.FullRelease.Checks.zero_closes`](../lean/EnincaFinance/FullReleaseChecks.lean#L40)
- [`EnincaFinance.FullRelease.Checks.unknown_unchanged`](../lean/EnincaFinance/FullReleaseChecks.lean#L44)
- [`EnincaFinance.FullRelease.Checks.exact_boundary`](../lean/EnincaFinance/FullReleaseChecks.lean#L49)
- [`EnincaFinance.FullRelease.Checks.refusal_unchanged`](../lean/EnincaFinance/FullReleaseChecks.lean#L56)
- [`EnincaFinance.FullRelease.Checks.guard_does_not_protect_inheritance`](../lean/EnincaFinance/FullReleaseChecks.lean#L61)
- [`EnincaFinance.FullRelease.Checks.uniqueness_is_needed`](../lean/EnincaFinance/FullReleaseChecks.lean#L72)
- [`EnincaFinance.FullRelease.Checks.validity_needed_for_availability`](../lean/EnincaFinance/FullReleaseChecks.lean#L86)

Nine closed propositions on explicit Nat-identity/Bool-asset fixtures and per-asset Nat amounts. W7, W8 and W11 refute dropping ActiveOwned, Unique and Valid from the respective universal claims; no minimality for every instance. Only the displayed conjuncts are checked, not every documentary property of each oracle. No W9, W10, W12, mixed lifecycle, external account, market observation or new theorem claimed.

- [`EnincaFinance.FullRelease.Checks.release_order_is_not_full_state_commutation`](../lean/EnincaFinance/FullReleaseChecks.lean#L95)

One existing closed counterexample: the released lists differ for the two specified call orders. This refutes full-state commutation in this list representation; it asserts neither general noncommutation nor a new equality of balances/reserves. Same historical declaration, without new proof or scientific admission.

</details>
