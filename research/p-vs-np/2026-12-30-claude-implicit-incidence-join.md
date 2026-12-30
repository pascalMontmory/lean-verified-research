# 30 décembre 2026 — Jointure invariante des incidences implicites (rectangles hétérogènes et hyperarêtes)

Statut : preuve mathématique écrite ci-dessous, pas de compilation Lean ; tests finis exacts exécutés avant publication. Modèle auxiliaire, originalité non établie. Prose originale CC BY 4.0, crédit Pascal Montmory ; code Apache-2.0 suivant LICENSING.md. Parent vérifié : 431c99e272cd42e96ccfc116b61097479541cfd6. Suite de 2026-12-30-claude-owned-monomial-invariant-sort.md. Difficulté unique : supprimer l'homogénéité du noyau, sans lire les N^r cellules ni payer le fan-in concentré chez un site demandé.

## 1. Théorème écrit

N=2^k, r>=2, d>=1. Chaque site a de G=F2^k possède un mot public A_a de h bits et r cibles alpha_(j,a) dans [0,d]. Pour chaque tuple ordonné i=(i_1,...,i_r) de G^r, y compris les répétitions, définissons un facteur

    F_i = c0 + sum_{p in [0,d]^r, p!=0} c(i,p) prod_j X_(j,i_j)^p_j,

où c0=0 ou +/-2^b (b>=0), et où le signe et la magnitude de c(i,p), de B bits, sont produits par un circuit B2 fixé de C portes à partir de p, des mots A_(i_j), et des différences i_1 XOR i_j. Les coefficients sont des entiers signés ; des masques irréguliers sont permis en renvoyant zéro. Aucune table dense n'est disponible gratuitement. Les variables de rôles distincts sont distinctes même si leurs sites coïncident. Le circuit peut être non uniforme ; son nombre de sorties B+1 est compté explicitement.

Pour Z=[X^alpha] prod_{i in G^r} F_i, t>=1 fixé, w tel que t+k<2^w, il existe une somme invariante au sens d'invariant.tex, beta identité, de valeur Z/2^t modulo 1. Posons P puissance de deux de l'ordre de r^2 d+r+1, M=NP. Une largeur Q=O(h+B+w+rk+r log(d+1)+log(2+Nrd B)+log(b+2)+log(r+2)) suffit pour les mots de routage, compteurs, adresses et exponents (si c0=0, b=0). Les tailles satisfont

    s = O(P Q log^2(2+M) + rd(C+B+1) + k^2 + Q^2),
    rho = h + r ceil(log2(d+1)).

s majore séparément les portes B2, les variables de somme par site et les arguments de variables ; la constante est universelle. Les tailles des sorties et du multiplexage du bit de coefficient sont incluses. On peut rejeter les cibles invalides. En particulier, pour r,d,h,B,C,w,log(b+2) polylogarithmiques en N, s est polylog N et la taille totale N*s est O(N polylog N) même si le nombre de facteurs est N^r. Pour r fixé la taille relative à la description dense L=N^r est O(L^(1/r) polylog L), en revanche aucune économie par rapport à un réseau déjà succinct de taille O(N polylog N) n'est affirmée. Ce n'est pas un algorithme évaluant Z, ni un minorant.

### Preuve

1. Chaque contribution choisit la constante ou un monôme non constant dans chaque facteur. Attribuer une cellule active au premier rôle j avec p_j>0, donc au propriétaire (j,i_j). Par la contrainte de coefficient, chaque propriétaire héberge au plus d actifs : chacun consomme au moins une unité de sa cible. Il y a au plus Nrd actifs même si un site est consulté par tous. Réserver d slots par rôle et site, actifs en ordre lexicographique strict du tuple de coordonnées, inactifs à bits fixés. Choisir un bit d'indice e<B de la magnitude du coefficient ; exiger qu'il vaille 1. Les signes sont multipliés localement. Un coefficient nul n'admet aucun choix. Les listes canoniques sont bijectives avec les sélections de facteurs distincts pour un repère fixé, après contrôle des marges.

2. Repère : deviner ell_a de k bits, imposer ell_(a+e_j)=ell_a+e_j pour chaque direction unitaire. Les N solutions sont ell_a=a+c. Chaque circuit local voit les mêmes offsets fixes et ne connaît aucune adresse absolue gratuite. Les différences des ell sont les différences physiques. Le noyau dépend des données publiques déplacées avec leurs sites et de différences, non des coordonnées absolues devinées. Si des identifiants absolus font partie de la tâche, ils doivent être fournis dans A, pas remplacés par ell.

3. Contrôle de conflit : trier les Nrd slots par (actif, tuple), avec les inactifs à la fin ; rejeter deux tuples actifs consécutifs égaux, même si leurs propriétaires diffèrent. On utilise des positions (ell_a,slot) et des réseaux bitoniques de Batcher. Chaque comparateur compare des positions différant d'un bit, soit deux slots locaux, soit deux sites à offset unitaire fixé ; la direction dépend du numéro relatif. Les traces (y compris les champs copiés) sont déterministes, chaque mot de sortie est deviné puis testé. Aucune multiplicité supplémentaire. Pour vérifier deux voisins en ordre linéaire, le successeur XOR le masque formé des bits bas jusqu'au premier zéro ; on lit au plus O(log M) offsets possibles et multiplexe, en excluant la dernière position. On peut réutiliser un tri inverse vers les slots d'origine, tous identifiés de façon unique. Coût O(P Q log^2(2+M)) en portes, variables et lectures par site.

4. NOUVELLE ÉTAPE : jointure distribuée à multiplicité 1. Un enregistrement marqueur par site porte ell_a et A_a, vérifié directement contre l'entrée locale. Chaque slot actif crée r requêtes, une par extrémité, avec cible ell_(i_j), identifiant de slot et rôle j. Réserver r^2 d+1 positions par site, plus padding canonique jusqu'à une puissance de deux ; aucune allocation dynamique. Trier par (cible, marqueur avant requête, identifiant d'origine) ; les inactifs ont une clé sentinelle. Il y a exactement un marqueur par cible, même si de nombreuses requêtes y sont concentrées. Le préfixe ordonné du dernier marqueur fournit A_(i_j) à toutes ses requêtes. Il ne faut pas faire parvenir toutes les requêtes à ce marqueur physiquement.

   Construction du préfixe : sur les M positions relatives, définir x⊙y=y si y est un marqueur non vide, x sinon ; vide est neutre. Initialiser T_i à son marqueur ou vide et S_i à vide. Au tour j, le partenaire i XOR 2^j fournit le résumé T de l'autre moitié. Si bit j(i)=0, T'=T_i⊙T_part et S'=S_i ; sinon T'=T_part⊙T_i et S'=T_part⊙S_i. Par induction T représente le dernier marqueur du bloc courant et S le dernier avant la position dans le bloc. Après log M tours, S est le dernier marqueur strictement antérieur. À chaque requête vérifier l'égalité de clé, copier son mot ; retrier par identifiant d'origine. Le circuit de coefficient au propriétaire reçoit alors les r vrais mots publics. Coût O(PQ log M) pour le préfixe non commutatif ; les deux tris coûtent O(PQ log² M). P enregistrements à chaque site, même pour une requête très populaire. Aucun choix de réponse indépendant ne peut falsifier le noyau. La lecture de toutes les cibles d'entrée ne se fait pas en O(N) à un site : seul le marqueur lit son entrée. Les traces sont toutes uniques.

5. Marges : pour chaque rôle j, chaque actif émet un enregistrement (j,ell_(i_j),p_j), y compris les poids nuls ; chaque site émet r marqueurs (j,ell_a,-alpha_(j,a)). Trier ces P positions par (j,cible, marqueur après actifs). Un préfixe signé ordinaire (même réseau de doublement, avec addition) doit valoir zéro à chaque marqueur. Par induction sur les segments, cela équivaut exactement à toutes les marges correctes. L'absence de conflit et les marges sont nécessaires séparément. Les registres signés ont O(Q) bits. Toutes les traces et les slots non utilisés sont fixés. Ce tri ne dépend pas du nombre N^r de cellules.

6. Échelle : H est le nombre total d'actifs, J la somme des indices de bit choisis. Les totaux sont obtenus par réductions hypercube sur les sites et les slots, coût O((P+k)Q) par site. Si c0=0, rejeter H différent de N^r et prendre E=J ; sinon E=J+b(N^r-H). Le signe global de la constante est placé uniquement au site ell=0. L'échelle unique tau=t+k-E est acceptée si positive (et automatiquement <2^w). Si E>=t+k, le terme à cette précision est entier et peut être supprimé. Pour chaque repère, la somme avant la suppression reconstruit exactement Z/2^(t+k), par expansion binaire des magnitudes. N repères donnent Z/2^t modulo 1. Le produit global des circuits locaux prend seulement les valeurs -1,0,1. Les mêmes traces de tri peuvent être devinées pour chaque tau ; pour un choix donné un seul tau est admissible, aucune multiplicité nouvelle.

7. Coûts : il y a un nombre constant de tris de taille NP, et un nombre constant de scans ; P=O(r²d+r+1), donc O(PQ log²(2+M)) par site. Le noyau est évalué sur au plus rd slots (en réalité on peut évaluer tous les slots et ignorer les inactifs), à C portes plus O(B) pour le signe/bit. Les contrôles de repère coûtent O(k²), les calculs de largeur Q de l'échelle O(Q²), les listes, les comparaisons et les traces sont absorbées dans les tris. Les copies de registres pour garantir l'unicité ne requièrent qu'un nombre constant d'arguments par porte ou bit de sortie, et les lectures inter-sites sont explicitement comptées. Le circuit lit h+r ceil(log2(d+1)) entrées publiques locales, l'échelle externe et les variables devinées ; beta est l'identité. Ceci prouve l'énoncé. Fin.

## 2. Deux voies distinctes et contre-exemples

A. Évaluer toutes les cellules hétérogènes avant de compresser : coûte N^r évaluations du noyau. À l'inverse, donner la liste de mots à chaque propriétaire peut payer N h par site et perdre l'économie. La jointure ne fait ni l'un ni l'autre ; elle paie les seuls r²Nd emplacements potentiels et amortit les demandes d'un mot populaire par un préfixe. Cette technique de jointure par tri est classique ; seule sa combinaison avec l'attribution et l'échelle est ici proposée.

B. Dépendre d'une adresse absolue devinée au lieu d'une différence ou d'une donnée réelle. N=2, r=2, cible X_(1,0)X_(2,0), un seul monôme XY présent si les deux adresses physiques valent 0. Z=1. Si l'on évalue ce masque sur les ell devinés, le repère c=1 le supprime et c=0 le conserve ; la moyenne vaut 1/2, pas 1. Il faut donner les vraies étiquettes dans A ou imposer l'invariance de l'évaluation. Ce n'est pas une obstruction par rang statique.

C. Conjecture de fermeture sous fusion naïve FAUSSE : même les deux facteurs de poids f(z)=1+z (z booléen interne), g(z)=1, ont des valeurs 1 ou 2, mais leur contraction sum_{z=0,1} f(z)g(z)=3 n'est pas une constante monomiale dyadique. Ceci ne réfute pas l'existence d'une autre représentation signée de coût comparable ; il interdit de réappliquer le théorème sans contrôler le nouveau fond. Un choix par cellule omise, pour représenter 3 comme 1+2, peut réintroduire N^r témoins. Cette difficulté est indépendante de la jointure d'incidences.

## 3. Verrou non validé, distinct du théorème

La nouvelle classe accepte des masques et des coefficients dépendant de données d'extrémité, et une arité polylogarithmique. Elle est stable sous changements de noms de rôles/coordonnées qui transportent les mots et les différences (avec les relations d'accès effectivement payées), pas sous contraction arbitraire. Il faudrait démontrer pour les tenseurs réels engendrés par Saving une représentation à fond factorisable et choix actifs de capacité bornée, même après sommation de bits internes, équilibrage et restauration du degré. Une condition quantitative nécessaire pour l'utilisation de cette construction dans Halving est que P Q log²(NP)+rd(C+B+1)+k²+Q² soit assez petit, au plus 2^(a-1)s_ancien avec le rho autorisé, un nombre de pièces <=A et une erreur <=2^-k. Le gain N^r -> N polylog N ne garantit pas cette inégalité, puisque le réseau initial de Claude n'est pas donné comme un produit dense de N^r facteurs. Pas de conjecture prétendument prouvée. Le cas c0 arbitraire et les tenseurs avec grand nombre de degrés actifs restent ouverts, de même que les extensions IPS/EF arbitraires. Ni minorant polynomialement superlinéaire général, ni séparation de P et NP.

## 4. Audit cumulatif de cette session

Lecture sur research/p-vs-np exclusivement du dépôt de travail. Tête initiale 431c99e272cd42e96ccfc116b61097479541cfd6 ; README.md, docs/complexity.md, LICENSING.md consultés (lecture ciblée des deux premiers). Journal arborescent 224 entrées inventorié ; dernière note owned-monomial-invariant-sort lue pour sa preuve et limites, notes private-query-shared-table, private-query-decoded-dictionary et multitable-dictionary-obstruction consultées au début ; journal non exhaustif. Quatre sources Lean intégrales : DirectionObstruction cd142f560d90b36500a2729513aeccdc863dcef1 (témoin cubique), AdaptiveBranchCounterexample 581edc2793977fddac45297f441c8e1f24930e99 (transcript), TransferEncodingObstructions 187268314042a664080c447f4dc2a140f13afde6 (annulations F3), SparseZeroCutoff c5e8b46b2417942218a5327c97db716f0b132544 (projection rang un). Commit historique cee50932184204f31f5347b1e4234f3611c56a98 retrouvé ; patch consulté jusqu'à la preuve des branchements de parité avec certificats locaux, non audité intégralement.

Claude : https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits ; README racine et licences MIT/CC0 relus, matériel tiers exclu. Sept TeX et Main, DataMovement, Predictors, Language récupérés ; lecture ciblée de tous, notamment définition de taille, coûts de Saving, Stage, Conversion et Halving. Saving annonce 10r<=9N+512 et 256r'<=511N+512, coefficients entiers bornés par 2^(512(N+1)^2), puis énergie E diminuée de floor(E/M), charge multipliée par 3 et conditions de hauteur/normalisation ; ne garantit aucun fond monomial. Stage : cl²<=2^lambda, c2^k<=n, n2^(k+a)<=g n0 et c(w+g lambda n0)<=n2^kl ; Conversion paye les look-ups, déjà avec Batcher pour le cas exact. Halving impose A(rho+w4^k+1)<=s et As2^k<=2^w ; diagonale universelle val=val+1/2 modulo 1. Notre modèle ne donne pas les hypothèses de ces lemmes. Main superlinear_bound suit no_cheap_data_movement, signed_predictor_bound, quantum_predictor_bound, GuessingIsHard et LookupParityIsHard.superlinear. README Lean : Lean 4.34.1, propext, Classical.choice, Quot.sound déclarés, pas de replay indépendant ici. Le PDF existe dans l'arborescence mais les deux URL web échouent et la résolution DNS du conteneur échoue ; pas de lecture visuelle. lean/lake/elan absents, compilation et audit transitif non exécutés. Le résultat annoncé concerne P, circuits binaires généraux et variantes prédiction/quantique ; le README public indique explicitement une majoration quasi linéaire de la tâche et la nécessité d'un autre problème pour aller au-delà.

Gajesh2007, PR 1152, commit 6cec711c03c2c0ed2acd857c193e5049b9487b74, identifiant de soumission fourni 71949bec-ddc8-4933-96ca-42263a7ed15f : https://github.com/Layr-Labs/circuitbreaker-llm-verifier/commit/6cec711c03c2c0ed2acd857c193e5049b9487b74 . Commit et arborescence récursive de 109 fichiers retrouvés, bound.json et submission.json relus, proof.md, transfer.md, diagonal.md et patch de compression consultés de façon ciblée. Borne déclarée N sqrt(log2 N)/5 à toute longueur suffisante, remainder.terms=[] (zéro), projection.kind=lane_endpoint et exponent=1. NP total, témoin <=(N+2)^500, temps <=(N+2)^10000, B2 une sortie, toutes 16 tables, fanout et profondeur arbitraires, exact, pas de témoins en entrée des circuits. L'hypothèse s<=floor(N^(3/2)) de transfer.md n'est pas le minorant final. Aucun Lean ni licence identifié dans l'arborescence ; aucune reproduction de preuve. Le statut Valid n'a pas été utilisé, ni la validité mathématique supposée. L'identifiant de replay est fourni par la mission ; non revérifié auprès d'un service de validation cette session.

## 5. Antériorités et barrières

Batcher (1968), DOI 10.1145/1468075.1468121 ; jointures par tri et préfixes sont classiques ; Miller-Harrison arXiv:1104.0323 et 1301.6635 ; Liu-Meng, arXiv:2612.34544, 21 décembre 2026, annonce une dichotomie #P pour des marges prescrites (abstract consulté ; notre preuve représente une somme, ne l'évalue pas). Grochow-Pitassi FOCS 2014 ECCC TR14-052, arXiv:1404.3820 ; minorants IPS généraux impliquent VP!=VNP. ECCC TR26-166 rev.1 du 31 octobre 2026, https://eccc.weizmann.ac.il/report/2026/166/ , Chatterjee et al., simulation de fragments IPS par Frege, pas un transfert automatique aux circuits arbitraires. Recherche ECCC/arXiv/STOC/FOCS/CCC ciblée, non exhaustive ; aucun verdict de nouveauté. Baker-Gill-Solovay (1975), Razborov-Rudich ECCC TR94-010, Aaronson-Wigderson ECCC TR08-005 STOC 2008 : aucun franchissement prouvé. Notre jointure utilise les circuits explicites, pas un oracle opaque ; aucune propriété large/constructive utile n'est exhibée ; pas d'argument contre l'algébrisation. context.tex discute ces barrières pour Claude, pas pour notre hypothétique transfert. Pas de revendication d'originalité des primitives de tri.

## 6. Tests exacts réellement exécutés

{"instances":6,"ownerAssignments":3462,"collisionsRejected":2210,"overflowRejected":5407,"backgroundRejected":108,"coefficientComparisons":323,"negative":151,"dyadic":1615,"joinAnchors":672,"joinRequests":3352,"nonzeroMasks":106,"zeroMasks":22}. Le script JavaScript BigInt ci-dessous a été exécuté avant publication. Comparaison DP indépendante par facteur et énumération des listes de propriétaires (conflits et dépassements rejetés pendant la récursion), reconstruction des poids signés, congruences dyadiques, et simulation du tri bitonique + préfixe ordonné + tri de retour sur au plus 50 contributions admissibles par instance, avec chaque repère. Six instances hétérogènes (N=2,4 ; r=2,3 ; d=1,2) et masques de coefficients nuls. Les tests ne synthétisent pas de circuits B2, ne comptent pas exhaustivement tous les codages binaires des traces et ne valident pas la fermeture Stage. Aucune assertion échouée.

```js
function runTests(){
 const ok=(x,m)=>{if(!x)throw Error(m||"assertion")};
 const add=(m,k,v)=>m.set(k,(m.get(k)||0n)+v);
 const mod=(a,m)=>(a%m+m)%m;
 const key=a=>a.join(",");
 const cmp=(a,b)=>{for(let i=0;i<a.length;i++){if(a[i]!=b[i])return a[i]-b[i]}return 0};
 const count={instances:0,ownerAssignments:0,collisionsRejected:0,overflowRejected:0,backgroundRejected:0,coefficientComparisons:0,negative:0,dyadic:0,joinAnchors:0,joinRequests:0,nonzeroMasks:0,zeroMasks:0};
 function sort(a,keyfn){
  const n=a.length;
  for(let s=2;s<=n;s*=2)for(let q=s/2;q>=1;q/=2)for(let i=0;i<n;i++){let j=i^q;if(i<j&&((cmp(keyfn(a[i]),keyfn(a[j]))>0)==((i&s)==0))){[a[i],a[j]]=[a[j],a[i]]}}
  for(let i=1;i<n;i++)ok(cmp(keyfn(a[i-1]),keyfn(a[i]))<=0,"sort");
 }
 function exclusiveLast(a){
  const combine=(x,y)=>y===null?x:y;
  let T=a.map(x=>x.kind===0?x:null),S=a.map(()=>null);
  for(let q=1;q<a.length;q*=2){
   const t=T,s=S;
   T=t.map((v,i)=>(i&q)?combine(t[i^q],v):combine(v,t[i^q]));
   S=s.map((v,i)=>(i&q)?combine(t[i^q],v):v);
  }
  let ref=null;
  for(let i=0;i<a.length;i++){ok(S[i]===ref,"ordered prefix");if(a[i].kind===0)ref=a[i]}
  return S;
 }
 function coefficient(p,labels,words,seed){
  let h=seed+3*p.reduce((x,v,i)=>x+(i+1)*v,0);
  for(let j=0;j<labels.length;j++)h+=(j+2)*words[j]+(j?5*j*(labels[0]^labels[j]):0);
  return BigInt((h%7)-3);
 }
 function verifyJoin(N,r,d,A,selected,seed,anchor){
  const P=2**Math.ceil(Math.log2(1+r*r*d)),M=N*P;
  let arr=[],requests=[];
  for(let l=0;l<N;l++){
   const a=l^anchor;const base=l*P;
   arr.push({id:base,target:l,kind:0,word:A[a]});
   let owned=selected.filter(e=>e.t[e.owner]===a).sort((e,f)=>e.owner-f.owner||cmp(e.t.map(t=>t^anchor),f.t.map(t=>t^anchor)));
   ok(owned.length<=r*d,"owner capacity");
   let s=1;
   for(const e of owned){
    let ids=[];
    for(let j=0;j<r;j++){let id=base+s++;ids.push(id);arr.push({id,target:e.t[j]^anchor,kind:1,word:null})}
    requests.push({e,ids});
   }
   for(;s<P;s++)arr.push({id:base+s,target:N,kind:2,word:null});
  }
  ok(arr.length===M);
  sort(arr,x=>[x.target,x.kind,x.id]);
  let S=exclusiveLast(arr);
  arr=arr.map((x,i)=>{if(x.kind!==1)return x;ok(S[i]&&S[i].target===x.target,"marker");return {...x,word:S[i].word}});
  sort(arr,x=>[x.id]);
  for(let i=0;i<M;i++)ok(arr[i].id===i,"return address");
  for(const {e,ids} of requests){
   const words=ids.map(id=>arr[id].word);
   ok(words.every((x,j)=>x===A[e.t[j]]),"joined payload");
   ok(coefficient(e.p,e.t.map(t=>t^anchor),words,seed)===e.c,"anchor-invariant coefficient");
   count.joinRequests+=r;
  }
  count.joinAnchors++;
 }
 function instance(N,r,d,base,seed,patterns){
  count.instances++;
  const A=Array.from({length:N},(_,i)=>(i*i+3*i+seed)%11);
  const tuples=[];
  function tuple(t){if(t.length===r){tuples.push(t);return;}for(let i=0;i<N;i++)tuple([...t,i])}tuple([]);
  const M=tuples.length, B=BigInt(base), b=base===0?0:Math.log2(Math.abs(base));
  ok(base===0||Number.isInteger(b),"baseline");
  const opts=Array.from({length:r*N},()=>[]);
  const perTuple=tuples.map((t,idx)=>patterns.map(p=>{
    const c=coefficient(p,t,t.map(i=>A[i]),seed),owner=p.findIndex(v=>v>0);
    if(c===0n)count.zeroMasks++;else count.nonzeroMasks++;
    return {t,p,c,owner,idx};
  }).filter(e=>e.c!==0n));
  for(const list of perTuple)for(const e of list)opts[e.owner*N+e.t[e.owner]].push(e);
  let dp=new Map([[key(Array(r*N).fill(0)),1n]]);
  for(let idx=0;idx<M;idx++){
   let next=new Map();
   for(const [s,v] of dp){
    if(B!==0n)add(next,s,v*B);
    for(const e of perTuple[idx]){
     let x=s.split(",").map(Number);
     for(let j=0;j<r;j++)x[j*N+e.t[j]]+=e.p[j];
     if(x.every(a=>a<=d))add(next,key(x),v*e.c);
    }
   }dp=next;
  }
  const ownerSum=new Map(),hist=new Map(),chosen=[],used=new Set(),marg=Array(r*N).fill(0);
  let checked=0;
  function finish(){
   count.ownerAssignments++;
   let omitted=M-chosen.length;
   if(B===0n&&omitted!==0){count.backgroundRejected++;return}
   let z=B===0n?1n:B**BigInt(omitted);
   for(const e of chosen)z*=e.c;
   const s=key(marg);
   add(ownerSum,s,z);
   let sign=base<0&&omitted%2?-1n:1n;
   let h=new Map([[b*omitted,1n]]);
   for(const e of chosen){
    let c=e.c;if(c<0n){sign=-sign;c=-c}
    let next=new Map();
    for(let i=0;c>0n;i++,c>>=1n)if(c&1n)for(const [j,v] of h)add(next,j+i,v);
    h=next;
   }
   let recon=0n;for(const [E,v] of h){recon+=sign*v*(1n<<BigInt(E));}
   ok(recon===z,"signed bits");
   if(!hist.has(s))hist.set(s,new Map());
   for(const [E,v] of h)add(hist.get(s),E,sign*v);
   if(checked<50){for(let a=0;a<N;a++)verifyJoin(N,r,d,A,chosen,seed,a);checked++}
  }
  function owner(o){
   if(o===opts.length){finish();return}
   function select(start,left){
    owner(o+1);
    if(left===0)return;
    for(let j=start;j<opts[o].length;j++){
     const e=opts[o][j];
     if(used.has(e.idx)){count.collisionsRejected++;continue}
     if(e.p.some((p,l)=>marg[l*N+e.t[l]]+p>d)){count.overflowRejected++;continue}
     used.add(e.idx);chosen.push(e);for(let l=0;l<r;l++)marg[l*N+e.t[l]]+=e.p[l];
     select(j+1,left-1);
     for(let l=0;l<r;l++)marg[l*N+e.t[l]]-=e.p[l];chosen.pop();used.delete(e.idx);
    }
   }
   select(0,d);
  }
  owner(0);
  let all=new Set([...dp.keys(),...ownerSum.keys()]);
  for(const s of all){
   const z=dp.get(s)||0n;
   ok((ownerSum.get(s)||0n)===z,"DP vs owners");
   count.coefficientComparisons++;if(z<0n)count.negative++;
   for(let t=1;t<=5;t++){
    const k=Math.log2(N),limit=t+k,m=1n<<BigInt(limit);
    let num=0n;
    for(const [E,v] of hist.get(s)||[])if(E<limit)num+=v*(1n<<BigInt(E))*BigInt(N);
    ok(mod(num,m)===mod(z*BigInt(N),m),"dyadic anchor normalization");
    count.dyadic++;
   }
  }
 }
 instance(2,2,1,1,1,[[1,0],[0,1],[1,1]]);
 instance(2,2,2,-2,2,[[1,0],[0,1],[1,1],[2,0]]);
 instance(2,2,2,0,3,[[1,0],[0,1],[1,1]]);
 instance(2,3,1,2,4,[[1,1,1],[0,1,1],[0,0,1]]);
 instance(2,3,1,1,5,[[1,1,0],[0,1,1],[1,0,1],[0,0,1]]);
 instance(4,2,1,1,6,[[1,1],[0,1]]);
 // Direct counterexample: an absolute mask evaluated on guessed labels loses one of two anchors.
 ok((0===0?1:0)+(1===0?1:0)===1);
 // Fusing a hidden bit may produce a non-dyadic-monomial background.
 ok(1n+2n===3n);
 return count;
}
console.log(runTests());
```

## Addendum de provenance (même session)

PR 1152 relue directement après le premier commit : créée le 15 décembre 2026 à 20:04:21Z par yukon-autoresearch[bot] ; son corps identifie db91ec1c-6ea5-4798-bae0-24a49353c4b0 comme soumission rejouant 71949bec-ddc8-4933-96ca-42263a7ed15f. Modèles déclarés GPT-6.3-Astra et Gemini 4 Neon, déclaration non vérifiée indépendamment ; ni ce libellé, ni un score, ni la capture Valid ne certifient les lemmes. La PR distingue bien le coefficient 1/5, l'exposant logarithmique 1/2, le reste vide et lane_endpoint 1. Source : https://github.com/Layr-Labs/circuitbreaker-llm-verifier/pull/1152 .

Contrôle bibliographique complémentaire : Chen, Hu, Ren, New Algebrization Barriers to Circuit Lower Bounds via Communication Complexity of Missing-String, ECCC TR25-184, 18 novembre 2025, https://eccc.weizmann.ac.il/report/2025/184/ ; aucune réfutation de ces barrières par notre jointure. Grochow-Pitassi, FOCS 2014, arXiv:1404.3820 ; une représentation succincte d'une somme n'est pas un certificat IPS arbitraire. Le nouveau travail ne donne aucune preuve de la fermeture des extensions.
