# Vortex · borne sur la vitesse tangentielle maximale

## Hypothèses et portée

Même modèle de Rankine que dans le dossier axial. Pressions dans [93 000, 100 000] Pa, extérieur H = 100 000 Pa, vitesse tangentielle au bord extérieur 10 m/s, même J positif, pression centrale du témoin 94 000 Pa. Dans les deux essais, le même air humide à 15 °C et 10 g/kg d’air sec est détendu selon T = 288,15 (p/H)^(2/7), puis ajusté à pression locale constante. Le témoin évacue la chaleur de condensation. L’autre essai la conserve. Le liquide reste dans le mélange.

À fraction de rayon au carré x, les vitesses axiales sont positives ou nulles, de carré U² + k(x)V² avec U vitesse au raccord, V pic tangentiel et même k ≥ 0 dans les deux essais. Le témoin a U > 0. Les deux exemples utilisent k=0 ou k=2(1−x). Le débit du cœur reste fixe. Il est donc légitime de comparer les intégrales des densités multipliées par la vitesse axiale locale et divisées par V², supposées continues.

## Encadrement indépendant de la solution numérique

Appeler v et w les pics du témoin et du cas avec chaleur conservée. On raisonne **sous l’hypothèse à exclure** w ≥ 0,999 v. Le rapport de densités obtenu ci-dessous n’est donc pas une affirmation sur tous les états ralentis.

Les travaux de pression C et D, intégrales des volumes spécifiques de p à H, vérifient C+50 = v²(1−x/2) et D+50 = w²(1−x/2). Ainsi D ≥ 0,999²(C+50)−50. La pression du témoin est comprise entre 94 000 et H. On écarte les cellules dont le travail maximal est inférieur à (C_axe−50)/2. Pour chaque cellule restante, le programme cherche la première cellule chaude où la borne supérieure cumulée de D permet d’atteindre le minimum requis. Il garde cette cellule et toutes les pressions inférieures jusqu’à 93 000 Pa. Le maximum du volume du témoin divisé par le minimum du volume chaud majore le rapport des densités sur tout cet ensemble.

certificate.py utilise des entiers en unités de 10⁻¹⁴. La température est encadrée par puissances septièmes. Pour l’exponentielle de saturation, 1+y ≤ exp(y) ≤ 1/(1−y) avec |y|<1, puis 18 élévations au carré à arrondi dirigé. Le défaut de saturation est croissant en pression à température donnée, décroissant en température et en eau condensée. Les bornes de la racine tronquée à zéro sont calculées par dichotomie avec les extrêmes opposés de température et de pression. Le produit des facteurs positifs du volume est encadré par leurs bornes séparées. Les sommes de rectangles majorent et minorent les intégrales sur chaque cellule entière. Pas de quadrature ponctuelle pour ce certificat.

## Résultat et limites

Deux découpages, 1 et 2 Pa, donnent tous deux un rapport inférieur à 0,997761. Lean vérifie que cette valeur est inférieure à 0,999² et que son produit par 1,002 est inférieur à un. À vitesse axiale au raccord non croissante, w < 0,999 v. Si cette vitesse augmente de 0,2 % au plus, w < v. Ces bornes suffisantes ne déterminent pas le point exact de basculement.

La preuve de comparaison et la relation entre travaux sont vérifiées dans Lean. L’encadrement thermodynamique repose sur le programme Python et le raisonnement ci-dessus. Il n’a pas été formalisé de bout en bout. Le résultat concerne toute solution satisfaisant ces hypothèses, sans prouver son existence. Il ne prédit pas le débit, la circulation ni la réponse de l’aspiration d’un réacteur réel.

Reproduction avec `bash verify.sh` puis, pour isoler le calcul, `python3 certificate.py`.
