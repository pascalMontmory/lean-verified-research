# 30 décembre 2026 — Compression des rectangles par propriété des monômes et tri invariant

Statut : démonstration mathématique écrite, non formalisée, tests exacts réellement exécutés (JavaScript BigInt). Modèle auxiliaire homogène. Nouveauté non établie. Prose originale CC BY 4.0, crédit Pascal Montmory ; code original Apache-2.0, selon LICENSING.md. Parent observé 60768ab06db1aef07dc533406b1b9f3874ebfaba. Suite directe des notes uniform-nilpotent-fourier et distributed-signed-ring-product du 30 décembre. Question unique : éliminer le besoin d'accès local à des résidus de grande précision, et payer explicitement le nombre de nouveaux témoins. Aucun nouveau minorant général.

## Théorème (preuve écrite)

N=2^k, d>=1, U(X,Y)=somme_(0<=p,q<=d, p+q>0) c_pq X^p Y^q, avec |c_pq|<2^B, B>=1, table homogène fixée. Soit c0=0 ou c0=epsilon*2^b avec epsilon dans {-1,+1}, b>=0. Pour les deux listes de cibles alpha_i,gamma_j dans [0,d], fixons
    Z=[x^alpha y^gamma] prod_(i,j)(c0+U(x_i,y_j)).
Les coefficients hors troncature sont sans effet. Une cible de précision t>=1 est fixée ; choisir une largeur w telle que t+k<2^w. Il existe une somme invariante au sens de invariant.tex, sur N sites, chaque site lisant exclusivement ses propres alpha_i,gamma_i (beta identité), de valeur Z/2^t modulo 1. La même construction fonctionne pour des entrées invalides en les rejetant. Elle ne contient ni résidus de t bits, ni racines de Fourier, ni division impaire, ni oracle de coût non facturé.

Poser Q=O(w+log(2+N*d*B+N^2*(b+1)+t)), avec b=0 pour c0=0, largeur suffisante pour toutes les adresses, compteurs, valeurs et indices de bits ci-dessous. Alors une majoration du premier paramètre s (portes B2, nombre de témoins par site ET arguments de variables) est
    O(d^3 B+(d+1) Q(1+log^2(2+Nd))+k^2+Q^2).
Le second paramètre rho est 2 ceil(log2(d+1)). La taille totale est N*s. En particulier, si d,B,w,log(b+2) sont polylog(N), y compris t polynomial en N, c'est O(N polylog N)=O(sqrt(L) polylog L) pour L=N^2 cellules. Il s'agit d'une économie réelle du nombre total de variables et portes par terme PAR RAPPORT à l'expansion d'une cellule par facteur, pas d'un minorant de circuit ni d'un algorithme calculant Z à ce coût. Le nombre de bits d'indices globaux est plus grand que le O(d log L) de l'extraction Fourier précédente ; c'est un compromis distinct, motivé par la taille invariante.

## Preuve

1. Choix de monômes, propriété unique. Une contribution choisit exactement un monôme par cellule, éventuellement la constante. Une cellule non constante (i,j,p,q) est attribuée à sa ligne si p>0, sinon à sa colonne (q>0). Dans une contribution admissible, chaque ligne possède au plus d cellules attribuées et chaque colonne au plus d : la somme des exposants positifs du propriétaire est au plus sa cible. Même si une ligne est touchée par N cellules de type p=0, elle ne les héberge pas. Au site i, réserver d emplacements de ligne et d de colonne ; chaque liste contient les coordonnées de l'autre extrémité et p,q ; les actifs sont rangés strictement par autre coordonnée, puis viennent des inactifs à bits fixés. Imposer les règles de propriété, de plage, et, pour chaque actif, la sélection d'un bit h<B de |c_pq| qui vaut 1. Le signe du monôme est celui du coefficient. Un coefficient nul n'a aucune sélection. Ainsi un choix global de cellules, monômes et bits a exactement une représentation pour des étiquettes fixées, sous réserve de contrôler l'unicité de la cellule et les marges.

2. Équivariance. Les indices absolus ne sont pas donnés au circuit. Deviner des étiquettes ell_a dans F2^k avec ell_(a+e_i)=ell_a+e_i pour chaque direction i. Exactement N affectations, ell_a=a+c. Une cellule est désignée par les deux étiquettes relatives de ses sites physiques ; les listes sont ordonnées dans ces étiquettes. Changer c permute simultanément lignes et colonnes ainsi que leurs cibles, sans modifier la contribution contractée, car le noyau est homogène. L'invariant sum aura donc une multiplicité N à corriger. Aucune entrée d'adresse absolue gratuite.

3. Contrôle distribué des conflits. À chaque site ajouter deux marqueurs, portant respectivement l'étiquette de ligne et alpha, et l'étiquette de colonne et gamma. Compléter à P=2^ceil(log2(2d+2)) emplacements, avec des enregistrements factices canoniques. Les NP positions, numérotées par (ell_a,slot), sont triées par un réseau bitonique de Batcher, d'abord par actif,ligne,colonne. Les comparaisons portent sur des mots de O(Q) bits ; pour une couche, les partenaires diffèrent par un seul bit du numéro. Si ce bit appartient au slot, lecture locale ; sinon lecture au site a+e_i, avec offset fixe. La direction de la comparaison dépend des bits du numéro relatif. Chaque étape est un calcul déterministe certifié par ses mots de sortie devinés et testés localement. Les égalités de clés sont traitées déterministement. Il y a O(log^2(NP+2)) couches, P enregistrements par site, coût O(P Q log^2(NP+2)) en portes, variables et arguments. Rejeter si deux actifs consécutifs ont la même paire (ligne,colonne). La comparaison au bord entre deux sites n'exige pas un accès dynamique gratuit : le successeur de l'étiquette ell s'obtient par XOR avec 2^(j+1)-1 pour j la longueur du suffixe de 1. Lire les O(k) offsets possibles et multiplexer ; ne pas lire après la dernière position. Le coût additionnel est O((P+k)Q). Ceci exclut toute double sélection d'une cellule, notamment entre les deux types de propriétaire.

4. Deux contrôles de marges, sans envoyer une liste de taille N à un site. Reprendre le tableau initial et le trier par ligne, en mettant le marqueur de cette ligne après tous ses actifs, les autres enregistrements à la fin. Attribuer à un actif son poids p et au marqueur -alpha ; les autres poids valent 0. Faire un préfixe ordinaire signé sur cette liste ; au passage de chaque marqueur exiger un préfixe nul. Avec exactement un marqueur par ligne, c'est équivalent à toutes les sommes de ligne correctes (induction sur les lignes). Idem pour les colonnes avec q,-gamma. Pour réaliser le préfixe avec des offsets fixes, calculer d'abord la somme T_a des P poids locaux. Initialiser S_a=0. Au tour j, T'_a=T_a+T_(a+e_j), S'_a=S_a+[bit_j(ell_a)=1] T_(a+e_j), simultanément, à partir des anciens registres. Après j tours, T est la somme sur le bloc de j bits bas ; S est le préfixe des sites strictement précédents dans ce bloc, selon leurs étiquettes. Les deux moitiés sont disjointes, donc l'induction prouve l'invariant. Après k tours, le préfixe global à un slot est S_a plus le préfixe local. Toutes les valeurs ont O(Q) bits (la somme des modules est O(Nd^2)). Coût O((P+k)Q) par tri en plus des comparaisons. Les traces de tri et de préfixe sont uniques pour chaque tableau d'entrée et chaque repère ; elles ne rajoutent pas de multiplicité au comptage. Le circuit signé ne prétend pas effectuer un tri arbitraire de N^2 objets : il en trie O(Nd).

5. Échelle et signe. Noter H le nombre de cellules actives, J la somme des indices de bit des coefficients choisis. Les deux totaux sont calculés par la même réduction hypercube, en O(kQ) portes, témoins et arguments par site. Les N^2-H cellules omises ont toutes la constante c0. Si c0=0, rejeter H différent de N^2 et prendre E=J. Sinon E=J+b(N^2-H), et multiplier le signe par epsilon^(N^2-H), au seul site ell=0. Le calcul du produit b(N^2-H) sur des mots de largeur Q est O(Q^2) par multiplication scolaire. Une seule nouvelle échelle externe tau=t+k-E est admissible, si elle est strictement positive ; elle est dans la plage puisque t+k<2^w. Pour E>=t+k le poids signé est individuellement entier, donc supprimable modulo 1. Pour un choix de monômes, la somme sur les bits des coefficients reconstruit exactement c0^(N^2-H) prod c_pq, avant la suppression des termes entiers. La somme des contributions de chaque repère, normalisée par 2^(t+k), est Z/2^(t+k) modulo 1. Les N repères donnent Z/2^t modulo 1. Attention, il faut tronquer à t+k, pas à t avant la division par N. Aucun tableau de t bits construit.

6. Coût. Le circuit local commun vérifie les étiquettes (O(k^2)), la canonicalité, les trois traces de tri, les deux préfixes, les totaux, le signe et la relation d'échelle. La table fixe c_pq permet lecture d'un bit et du signe avec O(d^2 B) portes par actif par un multiplexeur standard, soit O(d^3 B) par site. Tous les témoins inutilisés sont fixés. Les comparaisons, registres de sortie et lectures des partenaires ont les mêmes majorations ci-dessus ; il n'y a pas de nouvelle variable par cellule omise. Les deux cibles seules sont des entrées publiques, les autres registres sont des variables de somme. Ceci établit la majoration de s, rho, et l'identité dans la définition de Claude. Le circuit par site peut avoir beaucoup d'offsets ; son degré réseau n'est PAS garanti 128. Fin.

## Deux tentatives non équivalentes, contre-exemples

A. Représenter les facteurs de l'extraction Fourier par leurs résidus K bits puis prendre un bit de leur produit. Sans accès succinct, cela paie K bits ou une table ; le procédé précédent ne donnait pas la borne distribuée. Ici on remplace entièrement le chemin Fourier par une représentation à certificats de tri déterministes et par l'attribution canonique. On ne prétend pas obtenir un accès local succinct aux résidus eux-mêmes.

B. Donner des listes de cellules à chaque ligne et chaque colonne, mais ne vérifier que les deux marges. Pour N=1, c0=1, U=X+Y, alpha=gamma=1 : choisir X dans la liste de ligne et Y dans celle de colonne satisfait les deux marges, mais invente une contribution 1 à [XY](1+X+Y)=0. Le tri d'unicité est indispensable, et non remplacé par un histogramme. Si l'on exigeait que la ligne héberge tout monôme qui la touche, le même U=Y, une ligne et N colonnes avec gamma_j=1 peut avoir N cellules actives sur cette ligne, malgré alpha=0. L'attribution par exposant positif résout ce problème structurel (dans le théorème carré, la même concentration est réalisable).

C. Pour une constante arbitraire c0=3 et N=1 sans cellule active, un poids 3/8 n'est pas un seul poids signé puissance de deux modulo 1. Le traitement monomial du fond échoue ; cela n'interdit pas une autre expansion. Dans la construction donnée, c0 est explicitement restreint à 0 ou +/-2^b. Pour précision courte on pourrait calculer une puissance modulaire par exponentiation, mais pour t polynomialement grand le coût en t est précisément ce qu'on évite. Pas de généralisation prétendue.

## Tests exacts réellement exécutés

{"rectangles":15,"candidates":3387,"accepted":1184,"rejected":2203,"anchors":9234,"comparisons":410,"congruences":5920,"negative":131,"zeroConstant":3}. JavaScript BigInt. 15 rectangles (N=1,2,4, d=1,2), 3387 combinaisons de listes de propriétaires, 1184 admissibles du point de vue cellules/marges et 2203 rejetées ; tous les repères vérifiés par le tri bitonique et les préfixes hypercube, comparaison à une vérification directe des marges et des conflits ; 410 coefficients comparés au DP indépendant cellule par cellule, dont 131 négatifs, 5920 congruences dyadiques sur les contributions, 3 noyaux à constante nulle. Aucune assertion échouée. Les tests simulent les couches et préfixes, et regroupent les poids signés par exposant ; ils ne synthétisent pas les circuits B2, ne comptent pas exhaustivement tous les codages binaires des traces, et ne prouvent pas la borne asymptotique. Le code est inclus ci-dessous et a été exécuté avant publication.

## Verrou exact, conjecture non validée (distincte de la preuve)

La conjecture utile serait une implantation analogue pour les tenseurs réellement engendrés par Saving et Stage, avec attribution des choix sur des propriétaires de capacité polylogarithmique, marges pondérées et contraintes de conflit vérifiables avec un nombre polylogarithmique d'offsets, ET une fermeture sous fusion, rééquilibrage et restauration du degré. Nous n'avons aucune preuve que les tenseurs arbitraires de ces opérations ont un fond monomial ou une description à propriétaires bornés. Le tri peut lui-même devenir coûteux si chaque site porte de nombreuses entrées dépendant de x ou si l'incidence est arbitraire. Le cas dense à degrés croissants d'ordre N n'a plus le gain annoncé. Le résultat ne préserve pas les faibles descriptions d'indices globaux de Fourier ; comparer ces budgets est essentiel. Pour une application à Halving, il faut économiser la taille totale du réseau original (et non seulement celle de cette expansion auxiliaire) tout en satisfaisant rho, w, tameness, nombre de pièces, et l'équivariance de la lecture des entrées. Le passage à des extensions arbitraires IPS/EF n'est pas démontré : la construction porte sur des coefficients tronqués et un résidu dyadique, pas sur des identités libres de certificats. Aucun dépassement quasi linéaire en minorant de circuit. Le problème de permutation de Claude est majoré par O(n log n) et un autre langage est nécessaire pour un minorant polynomialement superlinéaire.

## Audit cumulatif, provenance et antériorités

Lecture exclusivement research/p-vs-np pour le dépôt de travail : README.md, docs/complexity.md, LICENSING.md consultés ; inventaire récursif c092324bb4a3bb88850abf71f216fc6dc67f6752, notes distributed-signed-ring-product et uniform-nilpotent-fourier lues intégralement, lecture ciblée de factored-odd-scale-compiler, matched-provenance-obstruction et paired-frontier-tradeoff. Journal non relu exhaustivement. Les quatre Lean DirectionObstruction, AdaptiveBranchCounterexample, TransferEncodingObstructions et SparseZeroCutoff relus intégralement : respectivement témoin polynomial cubique, échec de transcript figé, annulations F3, identité de noyau pour projections ; aucun minorant général. Commit cee50932184204f31f5347b1e4234f3611c56a98 retrouvé, patch lu partiellement ; brouillon de branchement parity/Nullstellensatz, hors preuves générales.

Claude, note 000139, version a9d52cd52f439085d5bcb306a8c318cd258878e9, https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits ; README racine et LICENSE-MIT, LICENSE-CC0 récupérés cette session : MIT ou CC0 1.0, matériel tiers exclu. Sept TeX et Main, DataMovement, Predictors, Language récupérés ; lecture ciblée, plus invariant, halving, conversion, diagonal et DataMovement consultés en détail. Invariant : taille s inclut variables, arguments et portes ; entrée injective beta, échelle positive <2^w. Diagonale : universel de taille n^c 2^32n par site, simulation de jusqu'à 2^n descriptions ; Halving contredit V=V+1/2 modulo 1 avec erreur contrôlée. Stage : énergie diminuée, charge jusqu'à 3^j l après Saving, restauration degré 128 via translations ; cl^2<=2^lambda, c2^k<=n, n2^(k+a)<=g n0, c(w+g lambda n0)<=n2^k. Conversion p=129l, g^2 lambda^2<=l et quatre conditions, coût kappa*l*n*2^m, kappa=4*10^8 d0 (T+1)(kappa0+1), précision par terme Gamma0=w+nu*2^k+n, erreur totale 2^-n. Halving requiert A(rho+w4^k+1)<=s et As2^k<=2^w, au plus A pièces de taille locale 2^(a-1)s après perte de a dimensions. Aucune de ces inégalités n'est déduite par notre théorème. Les tris bitoniques sont DÉJÀ utilisés par Claude dans conversion.tex, lem:exact : la nouveauté éventuelle n'est pas leur usage, mais la réduction du nombre d'enregistrements par propriété des monômes et la vérification des marges et conflits à multiplicité 1. DataMovement.lean fait une disjonction sur existence de Stage, puis no_halving ou stage_of_translations. Main superlinear_bound passe par no_cheap_data_movement, signed_predictor_bound, quantum_predictor_bound, GuessingIsHard et LookupParityIsHard.superlinear. README Lean et lean-toolchain annoncent Lean 4.34.1 et seulement propext, Classical.choice, Quot.sound ; aucun audit transitif indépendant ni compilation, lean/lake/elan absents de l'environnement. Tentatives PDF raw et GitHub blob échouées dans le lecteur web ; aucune analyse visuelle possible. Résultat annoncé P, n(log n)^c pour c>0 existentiel, circuits exacts B2 et prédiction/quantique ; le README public actuel confirme la limite quasi linéaire de la tâche.

Gajesh2007, PR 1152, créée 2026-12-15 20:04:21Z, tête 6cec711c03c2c0ed2acd857c193e5049b9487b74, replay 71949bec-ddc8-4933-96ca-42263a7ed15f, https://github.com/Layr-Labs/circuitbreaker-llm-verifier/pull/1152 ; https://github.com/Layr-Labs/circuitbreaker-llm-verifier/commit/6cec711c03c2c0ed2acd857c193e5049b9487b74 . PR, bound.json, submission.json, proof.md, transfer.md, compression.md consultés (lecture ciblée). N sqrt(log2 N)/5 déclaré sans reste soustractif, projection lane_endpoint exposant 1 ; NP total, témoin (N+2)^500, horloge (N+2)^10000, B2 exact avec toutes les tables binaires, un bit de sortie, fanout et profondeur arbitraires, pas de témoins en entrée du circuit. La borne intermédiaire de transfert s<=floor(N^(3/2)) dépend du mécanisme géométrique et du transfert adaptatif des tables : pas un minorant polynomialement superlinéaire inconditionnel acquis. Arborescence récursive consultée : aucun Lean ni licence identifié ; aucun droit de réutilisation supposé, aucune preuve reproduite. La PR est une déclaration, pas une certification indépendante ; capture Valid ignorée. La classe P de Claude est incluse dans NP, mais les langages et les modes de calcul diffèrent ; aucune des deux bornes déclarées ne sépare P de NP.

Antériorités : Batcher, Sorting Networks and their Applications (1968), DOI 10.1145/1468075.1468121, https://xlinux.nist.gov/dads/HTML/bitonicSort.html ; Miller-Harrison arXiv:1104.0323 et arXiv:1301.6635, comptage exact de matrices à marges bornées, cas classiques non signés. La représentation locale signée et le budget précis doivent être comparés, nouveauté non établie. Biamonte et al. arXiv:1405.7375 et O'Gorman arXiv:1906.00013, contractions tensorielles. Grochow-Pitassi FOCS 2014 ECCC TR14-052, arXiv:1404.3820 ; minorant superpolynomial IPS général implique VP!=VNP, pas directement P!=NP. Elbaz-Govindasamy-Lu-Tzameret STOC 2026 arXiv:2506.17210 (fragments IPS sur corps finis, antériorités Forbes CCC 2024 et FOCS 2022), pas une séparation générale. Recherche ECCC/arXiv/STOC/FOCS/CCC ciblée, non exhaustive. Baker-Gill-Solovay (1975), Razborov-Rudich ECCC TR94-010, Aaronson-Wigderson ECCC TR08-005 STOC 2008 : aucun traitement des oracles généraux ou algébrisés, aucune propriété large utile et constructive de fonctions, aucun franchissement prouvé. context.tex discute pourquoi la diagonalisation de Claude ne procède pas par propriété naturelle ni oracle opaque, mais cet argument ne certifie pas notre futur transfert. Aucune prétention de résolution de P contre NP.

## Code exact exécuté (Apache-2.0)

```js
function runTests(){
 const ok=(v)=>{if(!v)throw Error("assertion failed")};
 const add=(M,k,v)=>M.set(k,(M.get(k)||0n)+v);
 const cmp=(a,b)=>{for(let i=0;i<a.length;i++){if(a[i]!=b[i])return a[i]-b[i]}return 0};
 const mod=(a,m)=>(a%m+m)%m;
 let rectangles=0,candidates=0,accepted=0,rejected=0,anchors=0,comparisons=0,congruences=0,negative=0,zeroConstant=0;
 function check(N,d,k0,U){
  k0=BigInt(k0);U=U.map(([p,q,c])=>[p,q,BigInt(c)]);
  const key=a=>a.join(",");
  let dp=new Map([[key(Array(2*N).fill(0)),1n]]);
  for(let i=0;i<N;i++)for(let j=0;j<N;j++){
   let next=new Map();
   for(let [s,v] of dp)for(let [p,q,c] of [[0,0,k0],...U]){
    let a=s.split(",").map(Number);a[i]+=p;a[N+j]+=q;
    if(a[i]<=d&&a[N+j]<=d)add(next,key(a),v*c);
   }dp=next;
  }
  const P=2**Math.ceil(Math.log2(2*d+2)),M=N*P,lg=Math.log2(N);
  const marker=(type,r,j,target)=>({type,r,j,p:0,q:0,target});
  const dummy=marker(3,0,0,0);
  function verify(E,A,B,c){
   let sites=Array.from({length:N},(_,a)=>[marker(1,a^c,0,A[a]),marker(2,0,a^c,B[a])]);
   for(let [r,j,p,q,v] of E)sites[p?r:j].push({type:0,r:r^c,j:j^c,p,q,v,target:0});
   for(let arr of sites){ok(arr.length<=P);while(arr.length<P)arr.push(dummy)}
   const addr=i=>((Math.floor(i/P)^c)*P+i%P);
   const get=(arr,i)=>arr[addr(i)];
   const orig=sites.flat();
   function sort(by){
    let out=orig.slice();
    for(let t=2;t<=M;t*=2)for(let h=t/2;h>=1;h/=2)for(let i=0;i<M;i++){
     let j=i^h;if(j<=i)continue;
     let x=addr(i),y=addr(j),dir=(i&t)===0?1:-1;
     if(cmp(by(out[x]),by(out[y]))*dir>0)[out[x],out[y]]=[out[y],out[x]];
    }
    for(let i=1;i<M;i++)ok(cmp(by(get(out,i-1)),by(get(out,i)))<=0);
    return out;
   }
   let sorted=sort(x=>[x.type===0?0:1,x.r,x.j]),valid=true;
   for(let i=1;i<M;i++){let x=get(sorted,i-1),y=get(sorted,i);
    if(x.type===0&&y.type===0&&x.r===y.r&&x.j===y.j)valid=false;
   }
   for(let side of [1,2]){
    let field=side===1?"r":"j",pow=side===1?"p":"q";
    sorted=sort(x=>[x.type===0||x.type===side?0:1,x[field],x.type===0?0:1]);
    let W=sorted.map(x=>x.type===0?x[pow]:x.type===side?-x.target:0);
    let total=Array.from({length:N},(_,a)=>W.slice(a*P,(a+1)*P).reduce((x,y)=>x+y,0)),prefix=Array(N).fill(0);
    for(let b=0;b<lg;b++){
     let T=total.slice(),S=prefix.slice();
     for(let a=0;a<N;a++){total[a]=T[a]+T[a^(1<<b)];prefix[a]=S[a]+(((a^c)&(1<<b))?T[a^(1<<b)]:0)}
    }
    let sequential=0;
    for(let l=0;l<N;l++){let a=l^c,acc=prefix[a];ok(acc===sequential);
     for(let i=0;i<P;i++){acc+=W[a*P+i];sequential+=W[a*P+i];ok(acc===sequential);
      if(sorted[a*P+i].type===side&&acc!==0)valid=false;
     }
    }
   }
   anchors++;return valid;
  }
  let lists=[];
  for(let side of [0,1])for(let a=0;a<N;a++){
   let local=[];
   function rec(b,budget,E){
    if(b===N){local.push(E);return}
    rec(b+1,budget,E);
    for(let [p,q,v] of U){let weight=side===0?p:q;
     if((side===0?p>0:p===0&&q>0)&&weight<=budget)
      rec(b+1,budget-weight,[...E,side===0?[a,b,p,q,v]:[b,a,p,q,v]]);
    }
   }rec(0,d,[]);lists.push(local);
  }
  let result=new Map();
  function visit(i,E){
   if(i<lists.length){for(let e of lists[i])visit(i+1,E.concat(e));return}
   candidates++;
   let A=Array(N).fill(0),B=Array(N).fill(0),seen=new Set(),distinct=true;
   for(let [r,j,p,q] of E){A[r]+=p;B[j]+=q;let s=r*N+j;if(seen.has(s))distinct=false;seen.add(s)}
   const expected=distinct&&A.every(x=>x<=d)&&B.every(x=>x<=d);
   const aa=A.map(x=>Math.min(x,d)),bb=B.map(x=>Math.min(x,d));
   for(let c=0;c<N;c++)ok(verify(E,aa,bb,c)===expected);
   if(!expected){rejected++;return}
   accepted++;
   const h=N*N-E.length;
   let direct=k0**BigInt(h),hist=new Map([[0,1n]]);
   for(let e of E){let v=e[4];direct*=v;let next=new Map(),abs=v<0n?-v:v;
    for(let bit=0;abs;bit++,abs>>=1n)if(abs&1n)for(let [j,z] of hist)add(next,j+bit,z*(v<0n?-1n:1n));hist=next;
   }
   let H=new Map();
   if(k0!==0n||h===0){let a=k0<0n?-k0:k0,b=0;while(a>1n){ok(a%2n===0n);a/=2n;b++}
    for(let [e,z] of hist)add(H,e+b*h,z*(k0<0n&&h%2?-1n:1n));
   }
   let val=0n;for(let [e,z] of H)val+=z<<BigInt(e);ok(val===direct);
   for(let beta=1;beta<=5;beta++){let cutoff=beta+lg,tot=0n;
    for(let [e,z] of H)if(e<cutoff)tot+=BigInt(N)*z*(1n<<BigInt(e));
    const m=1n<<BigInt(cutoff);ok(mod(tot,m)===mod(BigInt(N)*direct,m));congruences++;
   }
   add(result,key([...A,...B]),val);
  }visit(0,[]);
  for(let s of new Set([...dp.keys(),...result.keys()])){let v=dp.get(s)||0n;ok(v===(result.get(s)||0n));comparisons++;if(v<0n)negative++}
  if(k0===0n)zeroConstant++;
  rectangles++;
 }
 for(let k0 of [0,1,-1,2,-4])check(1,2,k0,[[1,0,3],[0,1,-2],[1,1,5],[2,0,-1]]);
 for(let k0 of [0,1,-1,2,-4])check(2,1,k0,[[1,0,3],[0,1,-2],[1,1,5]]);
 for(let k0 of [0,1,-2])check(2,2,k0,[[1,0,3],[0,2,-1],[2,1,-3]]);
 for(let k0 of [1,-2])check(4,1,k0,[[1,1,-3]]);
 return {rectangles,candidates,accepted,rejected,anchors,comparisons,congruences,negative,zeroConstant};
}
console.log(runTests());
```
