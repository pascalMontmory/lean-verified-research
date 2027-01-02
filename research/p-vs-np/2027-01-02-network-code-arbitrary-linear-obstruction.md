# 2027-01-02 — Obstruction aux cartes conjointes binaires arbitraires

Statut : preuve écrite et certificat exact exécuté, hors catalogue Lean. Originalité internationale non établie. Suite du commit 4e6ae219897bcbfcb3e5593c594d7faf23fa4195. Difficulté unique : la propagation non additive des erreurs (T_e arbitraires) permet-elle une économie relative constante à sélection sous-linéaire ?

## 1. Modèle et résultat

Code causal de Zhang–Li–Li, arXiv:2612.32008v1 (19 décembre 2026), 15 sites, 34 arêtes, 11 demandes. Deux feuilles de r voies GF(4) chacune. W=GF(4)^(2r), dimension binaire d=4r, une feuille de largeur b=2r. Cartes des sites originelles, appliquées coordonnée par coordonnée, et arêtes de pas 1 inchangées. Sur chacune des 20 cordes de pas 4 ou 6, S_e:W→W est une carte F2-linéaire quelconque, même singulière, sans conservation de l'augmentation, sans commutation. Dans les coordonnées originales des feuilles, ses quatre blocs sont implantés séparément par quatre canaux dont les largeurs sont au moins les rangs binaires des blocs. Pas de canal partagé gratuit. Décodeurs terminaux arbitraires, même non linéaires, utilisant uniquement les deux mots de leur propre demande. Termes fonctionnels, éventuellement masqués, coefficients arbitraires dans un anneau unitaire non trivial; reconstruction exacte de l'indicateur d'identité.

Soit B_ij le bloc de transfert causal final de la demande j au terminal i, avant décodage. R=max_{i≠j} rang_F2(B_ij); k_e=rang_F2(S_e−I).

**Théorème : somme_e k_e≤2053 R.** En particulier un transfert sans mélange inter-demandes impose S_e=I pour toutes les cordes, même si les S_e ne sont pas inversibles. Pour toute somme exacte de K termes, somme_j 2^(-R_j)≥1. Avec E_j l'énergie quadratique brute non pondérée de chaque terme,
    272r²−E_j ≤ 16424r R_j.
Si tous les termes économisent une fraction δ>0,
    log2 K ≥ (34/2053) δ r.
La même borne s'applique à la longueur maximale de sélection préfixe par Kraft. Cela exclut la conjecture de la session précédente dans un modèle strictement plus général.

## 2. Deux tentatives et certificat

L'inversion des réponses infinitésimales de la session précédente ne s'applique pas directement : avec deux cartes successives, la propagation contient des compositions S_f S_e intercalées de scalaires GF(4); on ne peut ni commuter les cartes avec ω ni supprimer leurs produits. Première tentative : isoler les inconnues par polynômes en variables GF(4)-linéaires non commutantes; elle donne une élimination, mais ne couvre pas les cartes F2-linéaires. Deuxième tentative : développer les chemins dirigés avec chaque scalaire à sa position réelle, puis substituer progressivement les cartes déjà traitées par I. La simplification développe uniquement les scalaires 3=1+ω, et annule les mots identiques deux à deux. Elle est valable sans commutation.

Numérotation : E=[(v,d) pour v=0..14 et d=1,4,6 dans cet ordre si v+d<15]; C sous-liste de E sans pas 1, W_ext sous-liste des pas sortants v+d≥15, mêmes ordres. Pour un site, les trois entrées sont dans l'ordre des pas (1,6,4), en provenance de (v−d mod 15,d); les trois sorties dans l'ordre (1,4,6). GF(4) codé par 0,1,2=ω,3=ω+1, ω²=ω+1. Poser ell(v)=(0,1,2)[floor((v mod 15)/5)], s=(a+b)/(ell(v−1)+ell(v−6)). Les sorties sont c+(ell(v+1)+ell(v−4))s, a+(ell(v+4)+ell(v−1))s, c+(ell(v+6)+ell(v−4))s. Ce sont les cartes déjà reproduites dans tests/network_code_joint_projections.py.

Le tableau ci-dessous donne corde e, terminal i, source j, scalaires amont a et aval b' (non nuls), et multiplicateur m_e. Après remplacement par I de toutes les cordes précédentes, le bloc (i,j) se réduit EXACTEMENT à M_b' (S_e−I) M_a. M_c est la multiplication scalaire par c sur W. Les nombres m_e sont obtenus à partir des chemins non simplifiés : m_e=1+∑_{f précédent} n_{ef}m_f, où n_{ef} compte les occurrences de f dans les chemins du bloc (i,j).

|e|i|j|a|b'|m_e|
|---:|---:|---:|---:|---:|---:|
|10|0|10|3|1|1|
|8|0|7|3|1|2|
|12|1|10|1|1|2|
|7|0|9|1|1|4|
|11|2|10|1|3|4|
|6|0|5|3|1|8|
|9|1|7|1|1|6|
|14|3|10|1|1|8|
|5|0|6|1|1|16|
|13|4|10|1|3|16|
|4|0|3|3|1|32|
|16|5|10|1|1|32|
|3|0|4|1|1|64|
|15|6|10|1|3|64|
|2|0|1|3|1|128|
|18|7|10|1|1|128|
|1|0|2|1|1|256|
|17|9|10|1|3|256|
|0|0|8|2|1|513|
|19|8|10|2|1|513|

Somme m_e=2053. Les 121 blocs avec toutes les cordes remplacées par I sont exactement les blocs de l'identité. Le certificat se vérifie en propageant les listes de mots (c0,e1,c1,...,eh,ch) sur le DAG : chaque coefficient non nul de la carte locale multiplie le dernier scalaire; à chaque corde concaténer (e,1). Pour la substitution, supprimer e et multiplier les deux scalaires adjacents. Développer chaque scalaire 3 en somme de 1 et 2, conserver les mots de multiplicité impaire. Comparer chaque bloc du tableau avec les deux mots (a,e,b') et (a*b') réduits par la même procédure. Ne jamais agréger les scalaires autour d'une carte inconnue. Compter n_ef sur les listes de chemins AVANT réduction.

## 3. Preuve quantitative

Fixer un terme. Remplacer les cartes précédentes par I dans le bloc témoin de e. Sur un chemin, la différence de produits se développe par télescopage, chaque terme contient S_f−I et d'autres facteurs arbitraires. Le rang de ce terme est ≤k_f, sans hypothèse d'inversibilité. En sommant sur les chemins, le rang de la différence entre le bloc réel et le bloc réduit est ≤∑ n_ef k_f. Comme les deux multiplications scalaires non nulles du bloc réduit sont inversibles, k_e≤R+∑ n_ef k_f. Induction dans l'ordre du tableau : k_e≤m_e R. La somme donne le résultat. Cette élimination causale globale ne se réduit pas à l'inversion d'une différentielle au voisinage de I.

Pour la couverture, choisir les 11 mots sources indépendants et uniformes dans W. Fixer i≠j maximisant R. Conditionner sur les neuf autres sources. Le terminal reçoit y=B_ii x_i+B_ij x_j+c. Pour chaque y et chaque valeur de x_i choisie par son décodeur, au plus 2^(d−R) choix de x_j sont compatibles. Il existe au plus 2^d valeurs de y, donc la réussite sur les deux mots demandés a probabilité ≤2^(-R). Ce comptage ne suppose pas B_ii inversible. Si la somme des indicateurs de graphes de fonctions (avec coefficients arbitraires et masques éventuels) restitue l'identité, à toute entrée au moins un terme doit produire la sortie correcte. Borne de l'union : ∑ 2^(-R_j)≥1. Pour des longueurs préfixes s_j, si toutes s_j<R_j, la somme de Kraft dépasserait 1.

Coût : sur chaque corde, les deux blocs droits de S_e diffèrent de I_b par des cartes de rang ≤k_e, donc leurs rangs valent au moins max(0,b−k_e). Même en ignorant les blocs croisés, économie ≤2[b²−max(0,b−k_e)²]≤4b k_e. Énergie initiale 68b²=272r². Ainsi économie ≤8r·2053R=16424rR. La formule est un majorant de l'économie, valide même pour les cartes singulières et sans conservation de a. L'énergie est brute, avant index, prix, degré et coût des opérations locales.

## 4. Tests effectivement exécutés

Fichier local network_code_arbitrary_linear.py (Python 3.13.5 pur), SHA256 1e6fc3e5a52586cdec7fe5a03e9703162865607274e48d0b468d9a2369751bcb, blob Git local 7906b92d5f52195d05f47ce45eb6bdd5db6058f8. Vérification des vingt identités de chemins, multiplicateurs, 121 blocs de référence. Deuxième vérification indépendante : propagation directe sur les vecteurs de base et comparaison exacte avec les mots de chemins, contrôle de chaque borne de rang et de l'énergie. 565 configurations (225 perturbations de rang un sur corde 10, 304 perturbations élémentaires sur les autres, 36 configurations denses/singulières à r=1,2,3). 26 444 vecteurs de base, toutes assertions réussies, 21,743 s de temps réel. Pas de hasard ni flottant. Le fichier exécuté est fourni dans le rapport de session; la présente note contient l'intégralité du certificat symbolique, mais ne prétend pas que le fichier Python a été publié dans ce commit.

## 5. Audit et limites

Mission README.md, docs/complexity.md, les quatre modules Lean prescrits, inventaire du journal et dernière note relus; commit cee50932184204f31f5347b1e4234f3611c56a98 retrouvé (sparse parity branching and local NS degree). Pas de relecture exhaustive du journal. Les quatre modules ne sont pas des minorants généraux.

Claude : anthropics/crypto-notes, note 000139 au commit a9d52cd52f439085d5bcb306a8c318cd258878e9. Les sept fichiers TeX et Main, DataMovement, Predictors, Language récupérés, audit ciblé des définitions et théorèmes. Saving : identité entière avec 2^N fois l'égalité, bornes 10r≤9N+512, 256r'≤511N+512; invariant : 2^(-τ), A(ρ+w4^k+1)≤s, As2^k≤2^w; halving : normalisation modulo Z, erreur c·2^(-floor(n/c)), degré 128, restauration; conversion : coût des tables partagé et g²λ²≤l. Main enchaîne no_cheap_data_movement, signed_predictor_bound, quantum_predictor_bound, guessing_is_hard, lookupParity_is_hard, superlinear_bound. Lean 4.34.1, README déclare propext, Classical.choice, Quot.sound. Double licence MIT ou CC0 1.0 confirmée dans README et fichiers de licence, sauf matériel tiers. PDF inaccessible via GitHub et raw; Lean/lake/elan absents; pas de compilation ni audit transitif indépendant des axiomes. La borne annoncée n(log n)^c pour P est compatible avec P=NP.

Gajesh : PR 1152, https://github.com/Layr-Labs/circuitbreaker-llm-verifier/pull/1152, créée 2026-12-15 20:04:21Z, fermée non fusionnée. Commit 6cec711c03c2c0ed2acd857c193e5049b9487b74, replay 71949bec-ddc8-4933-96ca-42263a7ed15f, attribution déclarée GPT-6.3-Astra et Gemini 4 Neon. Huit fichiers relus par extraits, aucun Lean dans ces huit. bound.json annonce L∈NP total uniforme, full B2, une sortie, 16 tables, toute longueur suffisante, n sqrt(log2 n)/5, reste explicite vide, lane_endpoint exposant 1. Licence spécifique non établie; aucun statut Valid accepté comme preuve. Geometry autorise des relations non fonctionnelles, compression requiert toutes les comparaisons de masses pondérées et facturation préfixe; notre modèle strictement restreint ne les couvre pas. Aucun transfert automatique vers le modèle réel de Claude : l'identité entière peut être nulle modulo Z, contrairement à sa demi-unité. Les bornes annoncées de Claude et Gajesh ne séparent pas P de NP.

Antériorités : Zhang–Li–Li arXiv:2612.32008v1; Koetter–Médard 2003, méthode algébrique des transferts; van Waarde–Tesi–Camlibel arXiv:1807.09141 (identifiabilité dynamique), Legat–Hendrickx arXiv:2010.04538 (identifiabilité locale), pas d'équivalence établie. IPS : Grochow–Pitassi FOCS 2014 arXiv:1404.3820; Forbes et al. CCC 2016 DOI 10.4230/LIPIcs.CCC.2016.32; Santhanam–Tzameret ECCC TR21-138. Relativisation Baker–Gill–Solovay 1975, preuves naturelles ECCC TR94-010, algébrisation STOC 2008/ECCC TR08-005. Aucun franchissement des barrières, aucun transfert IPS/EF à extensions arbitraires et aucun nouveau minorant général revendiqués.

## 6. Verrou restant

La modification de l'augmentation, les cartes non commutantes et les cartes singulières ne suffisent pas tant que les cartes des 15 sites et les arêtes d'arbre restent fixes et les termes fonctionnels. Prochaine conjecture (non testée) : permettre de remplacer les cartes locales de site par des applications binaires conjointes arbitraires, avec les mêmes canaux facturés, puis rechercher une somme exacte à log K=o(r), économie δ constante. L'identifiabilité par les chemins peut alors disparaître, car les coefficients de la carte de site changent; elle n'est pas un invariant de ce modèle général. Les relations à plusieurs sorties constituent une autre échappatoire, mais ne sont pas explorées ici. Aucun progrès asymptotique vers C+L=o(sqrt(log m)) n'est revendiqué.
