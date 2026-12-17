# Preuves Securaw, OpenTimestamps et Bitcoin

Ces pièces horodatent des contenus précis. Elles sont distinctes du contrôle des théorèmes par le noyau Lean. Les fichiers originaux ne sont ni réécrits ni rétrodatés.

## ECDLP · 44 théorèmes au 16 décembre 2026

**Confirmation Bitcoin du manifeste des 44 théorèmes** · [Reçu enrichi](releases/ecdlp-2866287/bitcoin/manifest.json.ots) · [Blocs vérifiés](releases/ecdlp-2866287/bitcoin/manifest-verification.json) · 980475, 980494. [Reçu du bloc TimeChain](releases/ecdlp-2866287/bitcoin/timechain-block.ots) · [Contrôle](releases/ecdlp-2866287/bitcoin/timechain-block.json).

Le [manifeste](releases/ecdlp-2866287/manifest.json) fixe 38 fichiers de
la [révision 2866287](https://github.com/pascalMontmory/lean-verified-research/tree/286628795789b1c82ffa25890097d7aeac23d00a)
et identifie 17 déclarations du corpus initial et 27 du complément. Depuis
un clone contenant cette révision, `python3 timestamps/ecdlp_manifest.py`
reconstruit le manifeste depuis les objets Git et compare les octets.

SHA-256 du manifeste
`bf72d4682dd1e94a7858c015ab98e81a699ea7abbe3b3d5f8ccb60941edf46ec`.

| Objet engagé | Pièces du 16 décembre à 23 h 31 UTC | État au dépôt initial |
|---|---|---|
| Manifeste scientifique | [OTS direct](releases/ecdlp-2866287/manifest.json.ots) · [contrôle](releases/ecdlp-2866287/direct-verification.json) | Quatre calendriers, confirmation Bitcoin en attente |
| Bloc TimeChain 29618678 | [OTS du bloc](releases/ecdlp-2866287/timechain-block.ots) · [contrôle](releases/ecdlp-2866287/timechain-verification.json) | Confirmation Bitcoin en attente |

[Securaw](https://www.timechain2.com/securaw/proof.php?event=fileproof-20261216233128-2268)
relie le SHA-256 du manifeste à cet événement. Les réponses publiques de
[niveau 2](releases/ecdlp-2866287/level2.json) et de
[niveau 3](releases/ecdlp-2866287/level3.json) déclarent valides le
rattachement et l'inclusion. Le contrôle distinct d'autorisation de couche
est indiqué indisponible. Le [niveau 4 initial](releases/ecdlp-2866287/level4.json)
attend Bitcoin. Le numéro 29618678 désigne un bloc interne à TimeChain.
Le reçu OTS direct permet de vérifier le manifeste indépendamment de ce lien.

### Version du 12 décembre

La [copie enrichie du reçu](releases/v2026.12.12/manifest.upgraded.ots)
et le [contrôle Bitcoin](releases/v2026.12.12/bitcoin-verification.json)
établissent quatre attestations dans les blocs 979741, 979742, 979748
et 979760. Le premier bloc porte l'heure du 12 décembre à 02 h 04 min 30 s
UTC. Vérification des en-têtes auprès de Blockstream et Mempool, sans
nœud complet local. Cette version couvre les deux sources des 17 premiers
théorèmes ECDLP. Les 27 suivants appartiennent au manifeste du 16 décembre.

## Manifestes de publication

Chaque reçu engage le SHA-256 du manifeste de sa version. Le manifeste recense les sources Lean et les métadonnées. Une réponse de calendrier ne suffit pas à confirmer un ancrage Bitcoin. Vérifier la copie locale du reçu avec `ots verify` après mise à jour.

- [v2026.12.12](releases/v2026.12.12/manifest.json) · [Reçu](releases/v2026.12.12/manifest.json.ots) · SHA-256 `379f3961c0f4422d8ca51c163010736818c7227e04ab6161df6e1e64e4980502`

- [v2026.12.17](releases/v2026.12.17/manifest.json) · [Reçu](releases/v2026.12.17/manifest.json.ots) · SHA-256 `bfd5096aa740635922155c25e2537a8a6370292bc9743984b3f5fb266f1b91f5`

## Reçus directs sur les manifestes

Les quatre reçus ci-dessous ont été revérifiés le 9 décembre 2026 auprès de Blockstream et Mempool : engagement SHA-256, chemin OTS, racine de Merkle, en-tête et preuve de travail du bloc. La présence dans la chaîne repose sur ces deux explorateurs publics, sans nœud Bitcoin complet local.

| Résultat et version | Bloc Bitcoin | Heure UTC du bloc | Pièces |
| --- | ---: | --- | --- |
| `JanusAudit.radial_volume_logDeriv` — `3b9708a7ac1e` | 977602 | 2026-11-26T00:42:56+00:00 | [Manifeste](direct/3b9708a7ac1e95367834c9836be644182419382fead7f249060cfe0100a7f3c4/manifest.json) · [OTS](direct/3b9708a7ac1e95367834c9836be644182419382fead7f249060cfe0100a7f3c4/manifest.json.ots) · [Contrôle](direct/3b9708a7ac1e95367834c9836be644182419382fead7f249060cfe0100a7f3c4/public-verification.json) · [Certificat PDF](direct/3b9708a7ac1e95367834c9836be644182419382fead7f249060cfe0100a7f3c4/certificate.pdf) · [Securaw](https://www.timechain2.com/securaw/proof.php?event=fileproof-20261126002732-2512) |
| `JanusAudit.radial_volume_logDeriv` — `4e2a98a00e24` | 977597 | 2026-11-26T00:09:00+00:00 | [Manifeste](direct/4e2a98a00e24964d1ac53ed94c832dae3b068452726f2d13871fd53280b72763/manifest.json) · [OTS](direct/4e2a98a00e24964d1ac53ed94c832dae3b068452726f2d13871fd53280b72763/manifest.json.ots) · [Contrôle](direct/4e2a98a00e24964d1ac53ed94c832dae3b068452726f2d13871fd53280b72763/public-verification.json) · [Certificat PDF](direct/4e2a98a00e24964d1ac53ed94c832dae3b068452726f2d13871fd53280b72763/certificate.pdf) · [Securaw](https://www.timechain2.com/securaw/proof.php?event=fileproof-20261125232400-7222) |
| `JanusAudit.hydrostatic_gradient_integral` — `9f44480c5cf9` | 977611 | 2026-11-26T02:38:20+00:00 | [Manifeste](direct/9f44480c5cf90d0e48abd9d916edd912acce1f2ac52a4a08f7c513dd9ae2606f/manifest.json) · [OTS](direct/9f44480c5cf90d0e48abd9d916edd912acce1f2ac52a4a08f7c513dd9ae2606f/manifest.json.ots) · [Contrôle](direct/9f44480c5cf90d0e48abd9d916edd912acce1f2ac52a4a08f7c513dd9ae2606f/public-verification.json) · [Certificat PDF](direct/9f44480c5cf90d0e48abd9d916edd912acce1f2ac52a4a08f7c513dd9ae2606f/certificate.pdf) · [Securaw](https://www.timechain2.com/securaw/proof.php?event=fileproof-20261126020047-6978) |
| `JanusAudit.radial_volume_logDeriv` — `d4341d79dbce` | 977592 | 2026-11-25T23:46:17+00:00 | [Manifeste](direct/d4341d79dbce990bb1ca96d714d43527b1c12967a66eaf98aa6fc6fc0487f491/manifest.json) · [OTS](direct/d4341d79dbce990bb1ca96d714d43527b1c12967a66eaf98aa6fc6fc0487f491/manifest.json.ots) · [Contrôle](direct/d4341d79dbce990bb1ca96d714d43527b1c12967a66eaf98aa6fc6fc0487f491/public-verification.json) · [Certificat PDF](direct/d4341d79dbce990bb1ca96d714d43527b1c12967a66eaf98aa6fc6fc0487f491/certificate.pdf) · [Securaw](https://www.timechain2.com/securaw/proof.php?event=fileproof-20261125233747-6119) |

Trois versions concernent le même théorème `radial_volume_logDeriv` et une version concerne `hydrostatic_gradient_integral`. Ce sont quatre manifestes, pas quatre découvertes distinctes. Les anciens PDF peuvent afficher « en attente » : leur état historique reste inchangé ; les reçus de contrôle ci-dessus donnent la confirmation ultérieure.

Les manifestes recensent aussi des pièces historiques non redistribuées ici. L’index donne exactement les fichiers publics dont les octets correspondent encore à leurs empreintes. La vérification locale ne prétend pas vérifier un dossier historique complet absent.

## Lot du laboratoire — 540 théorèmes

Le manifeste du lot est [conservé ici](batch/7e6a5b7bd1510335527fbeabc3bf580502784b1df17c80ade30fda9de941fd1f/manifest.json) et son événement est [consultable dans Securaw](https://www.timechain2.com/securaw/proof.php?event=fileproof-20261209025343-8376). Il référence 540 théorèmes et 88 fichiers publics correspondent exactement à ses empreintes.

Le [reçu OTS du bloc TimeChain](batch/7e6a5b7bd1510335527fbeabc3bf580502784b1df17c80ade30fda9de941fd1f/timechain-block.ots) a été [revérifié](batch/7e6a5b7bd1510335527fbeabc3bf580502784b1df17c80ade30fda9de941fd1f/public-block-verification.json) : bloc Bitcoin **979361**, horodaté **2026-12-09T03:13:46+00:00**.

Ce reçu OTS engage le **hash du bloc TimeChain**, pas directement le SHA-256 du manifeste scientifique. Le rattachement du manifeste à l’événement reste une attestation du service Securaw, documentée par les réponses `level2.json`, `level3.json` et `level4.json`. Il ne faut donc pas le présenter comme un horodatage OTS direct des 540 théorèmes.

Les 776 déclarations ajoutées depuis ce lot, dont les 39 déclarations Janus et les 17 lemmes ECDLP publiés le 10 décembre, ne sont pas couvertes par ce lot historique. Aucun reçu ancien ne leur est attribué. Les imports des points d’entrée Janus et EnincaVortex ont changé. L’index les exclut des correspondances avec l’ancien manifeste. Celui-ci et toutes les pièces originales restent inchangés.

## Vérifier soi-même

Depuis la racine du dépôt :

```sh
python3 timestamps/check_integrity.py
python3 -m venv .ots-env
.ots-env/bin/pip install -r timestamps/requirements.txt
```

Pour chaque dossier `timestamps/direct/<empreinte>` :

```sh
.ots-env/bin/python timestamps/verify_bitcoin.py \
  --manifest timestamps/direct/<empreinte>/manifest.json \
  --receipt timestamps/direct/<empreinte>/manifest.json.ots
```

Pour le reçu du bloc TimeChain, passer son digest avec `--digest` au lieu de `--manifest`. Le digest attendu se trouve dans `level4.json` sous `timechain2_block.block_hash`. Cette commande ne vérifie pas à elle seule le rattachement Securaw entre événement et manifeste.

La vérification Bitcoin nécessite un accès réseau aux deux explorateurs. Les reçus originaux `.ots` peuvent également être examinés avec le client public [OpenTimestamps](https://github.com/opentimestamps/opentimestamps-client).

L’[index machine](index.json) distingue les deux types d’engagement et liste chaque fichier correspondant. Aucune affirmation de propriété, d’originalité ou de validité physique ne résulte automatiquement de ces horodatages.
