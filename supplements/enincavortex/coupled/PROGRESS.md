# EV-Q001 · Contrôle et limites

## Chaîne logique

Dry construit une solution stationnaire radiale. Stretch vérifie indépendamment un exemple d’étirement incompressible. Ce sont deux modèles distincts. La solution isotherme de Dry ne sert pas au calcul numérique sec de la page 4, qui suit la loi de détente.

Thermal.slope s'applique à deux pressions p et rp, r>1, avec y le rapport des températures avant ajustement. La loi de détente impose y^7 = r². Sur la bande de 93 à 100 kPa, la température est entre 280 et 290 K (bornes immédiates par puissance septième). Thermal.sat_ratio entraîne que la saturation croît plus vite que la pression. Avec l'équilibre local, le rapport de liquide à chaleur conservée décroît au sens large lorsque la pression augmente. La fonction de volume diminue strictement. Bridge relie ces équations à la définition de Parcel et à l’ordre des densités. La densité est donc non croissante en fonction du travail D, dont la dérivée par rapport à la pression vaut −α. On peut prolonger cette loi par une constante à chaque extrémité pour les hypothèses globales de Switch. Les intervalles numériques restent dans la bande physique.

Les fonctions thermodynamiques sont continues sur la bande. Pour le liquide, toute suite de pressions convergente a ses valeurs de q dans le compact [0,0.01]. Par continuité des expressions d’équilibre, toute valeur d'adhérence satisfait l’équilibre limite. L’unicité force la convergence. Le travail de pression est strictement décroissant, donc son inverse est continu sur son image. Les intégrandes sont continus conjointement sur les rectangles compacts testés à U et V strictement positifs, ce qui donne la continuité des intégrales paramétrées. Ces arguments de raccordement sont fournis sur papier. Les lemmes Lean de seuil prennent les hypothèses de régularité en entrée.

Switch compare les débits normalisés. Le seuil U* existe si le débit est encadré à V fixé. Les signes opposés aux bornes, la continuité et la décroissance en V donnent aussi une solution unique à U fixé sur le domaine chaud. Pour les autres lois, les bornes par enveloppes ne requièrent pas l'unicité. Envelope s'applique à des majorants et minorants continus. Pour les bornes numériques par cellules, on applique le même argument ponctuel à chaque intervalle puis on additionne.

## Calcul en entiers

signed.py utilise S = 10^14. Chaque cellule de pression de largeur 1 Pa contient tout l’intervalle entre les deux entiers. La septième puissance encadre T. Pour la pression de vapeur saturante, l'exposant est divisé par 2^18, puis on encadre exp(y) par 1+y et 1/(1−y) avant 18 carrés arrondis vers l'extérieur. La différence de saturation à q donné croît en p et décroît en T et en q. Le programme combine les extrêmes indépendants puis encadre q par dichotomie, avec q=0 en l'absence de sursaturation. On multiplie et divise les bornes positives dans le sens conservateur. Les signes opposés de la différence à q=0 encadrent le seuil de saturation entre 98223 et 98224 Pa.

Les sommes inférieure et supérieure de volume sur les cellules encadrent D. Pour chaque anneau on encadre D = V²(1−x/2)−50 et cherche toutes les cellules compatibles par recherche binaire dans les sommes cumulées. Le témoin à p(0)=94000 donne directement un intervalle de V². Les densités et racines carrées axiales fournissent des rectangles englobant les flux normalisés. Les lignes « M/S bounds numerator » donnent les numérateurs des deux bornes du débit normalisé, à diviser par S.

Pour exclure toute vitesse supérieure à un essai, le programme majore la densité sur toutes les pressions inférieures possibles, puis utilise la décroissance de u_z/V². Pour exclure les vitesses inférieures, il minore la densité sur toutes les pressions supérieures possibles. Les tableaux de minimum suffixe et maximum préfixe permettent ces deux tests sans présumer la monotonie de la densité. Les tests de signe aux deux extrémités sont répétés après la recherche binaire. Les sorties de vitesse sont en mm/s, sauf la borne initiale en µm/s.

## Interprétation

Le témoin est une expérience de pensée où l’on extrait la chaleur produite, à quantité d'eau initiale égale. Changer U en même temps que le traitement thermique introduit un second effet. La vitesse d’aspiration d’un véritable moteur n’est pas calculée ici. Pour tester la causalité, comparer des simulations avec la même géométrie et les mêmes lois moteur, puis examiner comment varient U, J et le débit du cœur. Une visualisation de la condensation seule ne donne aucune de ces trois grandeurs.
