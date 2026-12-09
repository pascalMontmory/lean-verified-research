# EnincaFinance

[Accueil](../../README.fr.md) · [English overview](../../README.md) · [Vérification](../../verification/latest.json)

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
[Lean : value_reduction](SpotLedger.md) ·
[Lean : closed_threshold](SpotLedger.md).

### Frais nets : une seule comptabilisation

Pour un principal $P$ et des frais $F$ dans le même actif, remplacer un
mouvement net par deux mouvements conserve tous les soldes et la valeur :

$$
\operatorname{solde}\bigl([P-F]\mathbin{+\!+}J\bigr)
=\operatorname{solde}\bigl([P,-F]\mathbin{+\!+}J\bigr).
$$

La notation $+\!+$ désigne la concaténation de listes de mouvements.
[Lean : net_fee_equivalent](NetFee.md).

### Réservation et libération

Pour un état valide, une réservation d'un montant entier $q$ dans l'actif
$a$ réussit exactement lorsque :

$$
R_a+q\le B_a,
$$

où $R_a$ est le montant déjà réservé et $B_a$ le solde.
[Lean : reserve_success_iff_capacity](ReservationCapacity.md).

La transition de libération, identifiée par $k$, est idempotente sur l'état :

$$
\operatorname{next}(\operatorname{next}(S,k),k)
=\operatorname{next}(S,k).
$$

Le statut de réponse peut distinguer la première libération d'une répétition.
La preuve concerne l'état et conserve les soldes, sous les invariants précisés
dans les théorèmes de correction. Elle ne certifie pas un serveur de marché.
[Lean : state_idempotent](FullRelease.md) ·
[Lean : release_sound](FullRelease.md).

## Lecture complète sans ouvrir les fichiers Lean

**54 déclarations dans 8 modules.** Chaque lien Markdown contient les énoncés et les preuves intégrales, avec la même empreinte que la source contrôlée.

| Module | Déclarations | Lecture Markdown | Source compilée |
| --- | ---: | --- | --- |
| SpotLedger | 4 | [SpotLedger.md](SpotLedger.md) | [SpotLedger.lean](SpotLedger.lean) |
| NetFee | 1 | [NetFee.md](NetFee.md) | [NetFee.lean](NetFee.lean) |
| Reservation | 3 | [Reservation.md](Reservation.md) | [Reservation.lean](Reservation.lean) |
| ReservationCapacity | 1 | [ReservationCapacity.md](ReservationCapacity.md) | [ReservationCapacity.lean](ReservationCapacity.lean) |
| IdentifiedReservation | 15 | [IdentifiedReservation.md](IdentifiedReservation.md) | [IdentifiedReservation.lean](IdentifiedReservation.lean) |
| ReservationOwnership | 5 | [ReservationOwnership.md](ReservationOwnership.md) | [ReservationOwnership.lean](ReservationOwnership.lean) |
| FullRelease | 15 | [FullRelease.md](FullRelease.md) | [FullRelease.lean](FullRelease.lean) |
| FullReleaseChecks | 10 | [FullReleaseChecks.md](FullReleaseChecks.md) | [FullReleaseChecks.lean](FullReleaseChecks.lean) |
