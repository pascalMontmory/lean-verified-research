# EnincaVortex · Circulation, chaleur latente et saturation

[Catalogue des 143 énoncés](catalogue.md) · [Audit](verification/axioms.txt) · [Reçu du supplément](verification/latest.json) · [Collection principale](../../docs/enincavortex.md)

[Réponse courte](REPONSE.md) · [Fiche PDF](Vortex-saturation.pdf)

[Suite des travaux sur le vortex sec et le bilan de section](coupled/README.md) · [Synthèse PDF](coupled/ami-1.pdf)

**12 décembre 2026 · Pascal Montmory.** Supplément de recherche indépendant. Les quatre premières études distinguent le moment cinétique d’une particule, la vorticité locale et la circulation sur un contour fixe. Les deux suivantes examinent l’effet de la chaleur latente avec des hypothèses différentes. Les 143 déclarations incluent les lemmes de calcul. Aucune priorité scientifique ni admission par le laboratoire n’est revendiquée.

**English.** These studies cover orbital angular momentum, a scalar maximum principle, initial vorticity tilting and a time-dependent viscous flow. The fourth study has a slip wall. It does not extend the preceding no-slip initial data. Two further studies compare prescribed heat release and local saturation adjustment. The calculations establish neither a stable inlet vortex nor an experimental prediction. The supplement has a separate verification record and is outside the tagged main release.

## 1. Moment cinétique et vorticité · 12 énoncés

Le long d’une trajectoire classique de position horizontale $(x,y)$, de vitesse $(u,v)$ et d’accélération $(A,B)$, le moment spécifique $L=xv-yu$ vérifie, pour $a<b$ et un instant intérieur $c$,

$$
L(b)-L(a)=(b-a)(xB-yA)(c).
$$

[Preuve du bilan](lean/EnincaVortex/Torque.lean#L13) et [borne](lean/EnincaVortex/Torque.lean#L28). Dans le champ d’Euler adimensionné $(-tx,-2ty,3tz)$, le fluide part du repos. Pour $x_0,y_0>0$ et $t>0$, le moment devient négatif alors que le rotationnel reste nul. La structure de gradient est vérifiée [sur les courbes à temps fixé](lean/EnincaVortex/Torque.lean#L100). Les traces imposent une déformation asymétrique. Le cadre des écoulements potentiels est classique, voir [Chorin et Marsden, chapitres 1 et 2](https://www.math.unipd.it/~ancona/pdf/notes/Chorin-Marsden-A_mathematical_introduction_to_fluid_mechanics-chapters_1%2C2.1.pdf).

## 2. Symétrie axiale · 15 énoncés

On étudie $F=r v_θ$ dans un cylindre fermé, pour une solution classique de l’équation scalaire

$$
F_t+(u+ν/r)F_r+wF_z=ν(F_{rr}+F_{zz}),\qquad r>0.
$$

Ici $u,w$ sont les vitesses radiale et verticale, $w≥0$ et $ν≥0$. La fonction est continue jusqu’à l’axe, nulle sur celui-ci et vérifie $F_z=0$ au sommet. Si $|F|≤M$ initialement, au sol et au bord latéral, [la borne subsiste](lean/EnincaVortex/Maximum.lean#L228). Pour $M=0$, [la vitesse tangentielle reste nulle](lean/EnincaVortex/Maximum.lean#L123) hors axe. La projection complète des équations vectorielles est une hypothèse du modèle. La preuve autorise une dérive radiale singulière hors axe.

Le principe du maximum pour cette quantité est classique. [Lei et Zhang](https://arxiv.org/pdf/1505.02628) l’exposent dans l’espace entier. La présente preuve précise les conditions sur le cylindre. Le témoin stationnaire $(-axz,-ayz,az^2)$ pour $a>0$ illustre le cisaillement près du sol avec adhérence et vorticité verticale nulle.

## 3. Basculement initial au-dessus d’un sol adhérent · 20 énoncés

Dans $|x|,|y|≤1$, $0≤z≤1$, prenons une densité unité, une viscosité constante et les données adimensionnées

$$
(U,V,W)=(-(3x+x^2)z,(1-3y)z,(3+x)z^2).
$$

À cet instant, le choix de pression

$$
P=2ν(3+x)z-(54+30x+6x^2)z^4/12+z^6/30
$$

donne les dérivées temporelles eulériennes suivantes, dont [la divergence est nulle](lean/EnincaVortex/Tilt.lean#L94).

$$
\begin{aligned}
U_t&=-x(3x+x^2)z^2-4νz+(5/2+x)z^4,\\
V_t&=-x(1-3y)z^2,\\
W_t&=(x+x^2)z^3-z^5/5.
\end{aligned}
$$

La vorticité verticale initiale est nulle. Le [rotationnel vertical de la dérivée temporelle](lean/EnincaVortex/Tilt.lean#L117) vaut $(3y-1)z^2$. Les données de vitesse et de dérivée temporelle sont nulles au sol. Pour un carré horizontal centré de demi-côté $0<L≤1$ à hauteur $z>0$, orienté dans le sens trigonométrique vu de dessus, on obtient

$$
Γ(0)=0,\qquad Γ'(0)=-4L^2z^2.
$$

Le [passage aux temps positifs](lean/EnincaVortex/Tilt.lean#L159) suppose une évolution qui réalise ces traces avec une dérivée dominée par une fonction intégrable. L’existence d’une telle solution reste ouverte. Du cisaillement entre par les côtés. La réorientation de vorticité près d’une admission est documentée expérimentalement par [Nichols, Vukasinovic et Glezer (2023)](https://bvukasinovic.gatech.edu/tekst/AIAA-2023-3891.pdf).

## 4. Inversion sur un contour fixe · 45 énoncés

La [solution explicite](lean/EnincaVortex/Evolution.lean) vérifie [les trois bilans de Navier–Stokes et l’incompressibilité](lean/EnincaVortex/Balance.lean), avec densité et viscosité cinématique unités. Sur $2≤x≤3$, $-1≤y≤1$, $0≤z≤2$, posons $q=1/(x^2+z^2)$, $h=(e^{2t}-1)/2$. Les composantes sont

$$
U=x(1-3q),\qquad W=z(1-3q),\qquad V=-2y+F,
$$

$$
F=z^2+2h+6hz^2q+6h^2(q-2z^2q^2)-12h^3(q^2-2z^2q^3).
$$

La pression vaut $P=-(x^2+z^2-6+9q)/2-2y^2$. Le sol est [imperméable et glissant](lean/EnincaVortex/Loop.lean#L6). Les autres faces prennent les traces du champ. La singularité $x=z=0$ est extérieure au canal. Sur le rectangle horizontal à $z=1$ bordant cette boîte, avec la même orientation que précédemment, [la circulation](lean/EnincaVortex/Loop.lean#L33) vaut

$$
Γ(t)=6h(2h-5)(4h+5)/125.
$$

Elle est [négative](lean/EnincaVortex/Loop.lean#L58) pour $0<t<\log(6)/2$, puis [nulle](lean/EnincaVortex/Loop.lean#L49) au seuil et [positive](lean/EnincaVortex/Loop.lean#L71) ensuite. Le temps est adimensionné. Les entrées peuvent apporter de la vorticité et $U>0$ dans le canal. Ce calcul ne démontre ni l’existence d’un cœur de vortex stable, ni une génération depuis le repos, ni la persistance du phénomène avec adhérence.

La forme de la vitesse se rattache à la construction de [Gibbon, Fokas et Doering (1999)](https://www.ma.imperial.ac.uk/~jdg/GFDPhysD.pdf). Après permutation des axes, le taux de déformation est $γ=-2$ et la correction dans le plan transversal est $-3q(x,z)$. Le champ et le contour particuliers servent de test explicite. La recherche bibliographique ciblée n’établit pas l’originalité de leur combinaison.

## 5. Chaleur imposée et contraction · 26 énoncés

Le [modèle compressible](lean/EnincaVortex/Latent.lean#L89) compare deux écoulements inviscides en rotation initiale, de même vitesse axiale uniforme, sur un cylindre ouvert. Les variables sont adimensionnées. Pour une étiquette matérielle $0<a≤1$, un temps $0≤t≤1/8$ et un paramètre $-1≤b≤1$, on pose

$$
R_b(t)=1-t/2+bt^3/6,\quad r=aR_b,\quad v_θ=a/R_b,\quad ρ=1/R_b^2.
$$

Le liquide se forme au [taux positif prescrit](lean/EnincaVortex/Latent.lean#L115) $Q_b=(R_b+3tR'_b)(1-ba^2/2)$. Dans chaque paire, le témoin évacue cette chaleur et suit le mouvement $R_0$. Le second essai conserve la chaleur et suit $R_b$. Ils partagent la conversion et les [données initiales](lean/EnincaVortex/Compare.lean#L6). Le [bilan énergétique](lean/EnincaVortex/Compare.lean#L119) inclut la chaleur une seule fois.

À rayon spatial $0<x≤1/2$ et temps positif fixés, la vitesse tangentielle vaut $x/R_b^2$. Dans cette famille, elle est [plus grande que celle du témoin](lean/EnincaVortex/Compare.lean#L71) si le chauffage augmente vers l’extérieur, [inchangée](lean/EnincaVortex/Compare.lean#L138) si le chauffage est uniforme, et plus faible s’il est concentré vers l’axe. Les pressions, les débits massiques et les flux latéraux peuvent différer. Le [cas sec](lean/EnincaVortex/Compare.lean#L149) conserve une rotation préexistante. Ces exemples ne fixent pas la cinétique de condensation dans un moteur.

## 6. Saturation et vitesse tangentielle · 25 énoncés

Cette étude traite un équilibre local distinct du modèle précédent. Pour une parcelle initialement sans liquide, $w$ est la masse de vapeur par unité de masse d’air sec, $q$ la fraction condensée dans les mêmes unités, $p$ la pression et $T$ la température absolue avant ajustement. Avec des constantes positives, les pressions partielle et saturante du modèle sont

$$
e(p,v)=\frac{pv}{ε+v},\qquad s(T)=E\exp\left[K\left(\frac1{T_{ref}}-\frac1T\right)\right].
$$

On adopte l’approximation de [Clausius–Clapeyron à chaleur latente constante, équation 1.49](https://sseh.uchicago.edu/doc/Catling_and_Kasting_Chapter_1.pdf). À pression fixée, la température finale est $T+hq$, avec $h=0$ pour le témoin refroidi C et $h>0$ pour le cas D conservant la chaleur. L’[équilibre est unique](lean/EnincaVortex/Saturation.lean#L78). Il y a [condensation](lean/EnincaVortex/Saturation.lean#L91) exactement si $s(T)<e(p,w)$. Dans ce cas, [la chaleur conservée réduit la masse condensée](lean/EnincaVortex/Saturation.lean#L111).

À rayon commun et gradients radiaux positifs, on suppose que la force due à la pression équilibre la rotation. Les gouttelettes sont entraînées avec le gaz et leur volume est négligeable. Pour le volume spécifique du mélange $α$ et le gradient radial $G$, le [critère de comparaison](lean/EnincaVortex/Rotation.lean#L43) est

$$
|v_D|>|v_C|\quad\Longleftrightarrow\quad G_D/G_C>α_C/α_D.
$$

**Exemple calculé.** La parcelle est sursaturée à 950 hPa et 10 °C avec 10 g de vapeur par kg sec. Les paramètres arrondis sont $ε=0{,}622$, $E=1228$ Pa, $T_{ref}=283{,}15$ K, $K=5420$ K et $h_D=2450$ K. À gradient identique, la vitesse de D dépasse celle de C de [0,39 à 0,44 %](lean/EnincaVortex/Example.lean#L71). Avec un gradient de D réduit de 1 %, [la comparaison s’inverse](lean/EnincaVortex/Example.lean#L81). Cette inversion concerne l’écart de vitesse. Ce calcul ne prédit pas le gradient réel d’un réacteur et ne mesure aucune accélération d’une même particule.

## Reproduction et provenance

Les sources ont été préparées avec l’aide de Codex. SymPy a servi au calcul de dérivées et de multiplicateurs polynomiaux du quatrième lot. Les preuves Lean sont autonomes vis-à-vis de SymPy. Le vérificateur de la collection est exécuté dans un répertoire temporaire avec une racine EnincaVortex et un inventaire propres au supplément. Les versions de Lean et Mathlib sont celles de la collection principale. Depuis la racine du dépôt, après installation de Lake et de la chaîne Lean épinglée, exécuter

~~~sh
(cd lean && lake exe cache get)
python3 supplements/enincavortex/verify.py
~~~

Le contrôle recompile les onze fichiers de recherche et leur racine, puis audite les axiomes. Les empreintes du reçu sont relatives à la copie temporaire. Les fichiers de scripts, la configuration Lake et la chaîne Lean proviennent de la racine du dépôt. Les horodatages et les effectifs de la collection principale restent propres à sa publication. Pour citer ce supplément, préciser le commit consulté.
