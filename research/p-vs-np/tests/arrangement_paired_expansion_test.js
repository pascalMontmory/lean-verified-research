// Test exact des lemmes combinatoires; aucune preuve de la conjecture tensorielle.
function verify(){
 const fail=(b)=>{if(!b)throw Error("assertion failed")};
 let results=[];
 for(let m=1;m<=3;m++){
  let q=3*m, words=[];function gen(v){if(v.length===m){words.push(v);return;}for(let i=0;i<q;i++)if(!v.includes(i))gen([...v,i]);}gen([]);
  let D=words.length,d=m*(q-m), ids=new Map(words.map((w,i)=>[w.join(","),i])),id=w=>ids.get(w.join(",")), arcs=new Map(),edges=[];
  for(let u=0;u<D;u++)for(let j=0;j<m;j++)for(let v=0;v<q;v++)if(!words[u].includes(v)){let w=[...words[u]];w[j]=v;let z=id(w);arcs.set(u*D+z,edges.length);edges.push([u,z]);}
  fail(edges.length===D*d);
  const dis=(u,v)=>words[u].every(x=>!words[v].includes(x));
  const dist=[(u,v)=>Math.abs((u*13%19)-(v*13%19)),(u,v)=>{let a=u%3,b=v%3,r=u*7%11,s=v*7%11;return a===b?Math.abs(r-s):r+s;}];
  let counts=new Int32Array(edges.length), V=[0,0],W=[0,0],EH=[0,0], pairs=0,cubes=0,checks=0;
  for(let [u,v] of edges)dist.forEach((f,i)=>EH[i]+=f(u,v)**2);
  for(let u=0;u<D;u++)for(let v=0;v<D;v++){
   dist.forEach((f,i)=>V[i]+=f(u,v)**2);
   if(!dis(u,v))continue;pairs++;dist.forEach((f,i)=>W[i]+=f(u,v)**2);
   let N=1<<m, cube=Array.from({length:N},(_,b)=>id(words[u].map((x,j)=>b>>j&1?words[v][j]:x)));
   fail(cube.every(x=>x!==undefined));cubes++;
   for(let b=0;b<N;b++)for(let j=0;j<m;j++){let e=arcs.get(cube[b]*D+cube[b^(1<<j)]);fail(e!==undefined);counts[e]++;}
   for(let f of dist){let anti=0,side=0;for(let b=0;b<N;b++){anti+=f(cube[b],cube[b^(N-1)])**2;for(let j=0;j<m;j++)side+=f(cube[b],cube[b^(1<<j)])**2;}fail(anti<=side);checks++;}
  }
  fail(counts.every(x=>x===counts[0]&&x>0));
  for(let i=0;i<2;i++){fail(V[i]*pairs<=4*W[i]*D*D);fail(W[i]*D*d<=m*EH[i]*pairs);}
  const perms=[];for(let a=0;a<q-1;a++)perms.push(words.map(w=>id(w.map(x=>x===a?a+1:x===a+1?a:x))));for(let a=0;a<m-1;a++)perms.push(words.map(w=>{let v=[...w];[v[a],v[a+1]]=[v[a+1],v[a]];return id(v);}));
  let seen=new Set([0]),queue=[0];for(let i=0;i<queue.length;i++){let [u,v]=edges[queue[i]];for(let p of perms){let k=arcs.get(p[u]*D+p[v]);fail(k!==undefined);if(!seen.has(k)){seen.add(k);queue.push(k);}}}fail(seen.size===edges.length);
  let paired=0;for(let p of perms)for(let f of dist){let left=0,right=0;for(let [u,v] of edges)left+=(f(u,v)-f(p[u],p[v]))**2;for(let u=0;u<D;u++)right+=f(u,p[u])**2;fail(left<=4*d*right);paired++;}
  let coupling=0;
  if(m<=2){let mult=1;for(let j=m;j<=q-m;j++){let k=1;for(let i=0;i<m;i++)k*=j-i;mult*=k;}let a=new Map(),b=new Map();for(let u=0;u<D;u++)for(let v=0;v<D;v++){let zs=[];for(let z=0;z<D;z++)if(dis(u,z)&&dis(v,z))zs.push(z);fail(zs.length>0&&mult%zs.length===0);let w=mult/zs.length;for(let z of zs){a.set(u*D+z,(a.get(u*D+z)||0)+w);b.set(v*D+z,(b.get(v*D+z)||0)+w);coupling++;}}fail(a.size===pairs&&b.size===pairs);fail([...a.values(),...b.values()].every(x=>x===a.values().next().value));}
  results.push({m,D,d,arcs:edges.length,disjointPairs:pairs,cubes,cubeChecks:checks,edgeOccurrences:pairs*(1<<m)*m,uniformMultiplicity:counts[0],pairedChecks:paired,couplingTriples:coupling});
 }
 return results;
}
console.log(JSON.stringify(verify(),null,2));
