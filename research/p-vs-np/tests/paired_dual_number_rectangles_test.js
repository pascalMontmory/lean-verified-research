// SPDX-License-Identifier: Apache-2.0
// Exact BigInt tests: capped monoid and rectangular square-zero factors.
function run() {
 const assert=(p,msg)=>{if(!p)throw Error(msg)};
 const pow=(a,b)=>{if(b<0)throw Error("negative exponent");return a**BigInt(b)};
 const fact=n=>{let f=1n;for(let i=2;i<=n;i++)f*=BigInt(i);return f};
 const bin=(n,r)=>r<0||r>n?0n:fact(n)/(fact(r)*fact(n-r));
 function rect(R,C,r,s,[k,u,v,w]){
  if(R===0||C===0)return r+s===0?1n:0n;
  if(C===1&&R>1)return rect(C,R,s,r,[k,v,u,w]);
  if(R===1){
   if(r===0)return pow(k,C-s)*pow(v,s);
   let z=0n;
   if(s>0)z+=BigInt(s)*w*pow(v,s-1)*pow(k,C-s);
   if(C>s)z+=BigInt(C-s)*u*pow(v,s)*pow(k,C-s-1);
   return z;
  }
  let z=0n;
  for(let m=0;m<=Math.min(r,s);m++)z+=bin(r,m)*bin(s,m)*fact(m)*pow(BigInt(C)*u,r-m)*pow(BigInt(R)*v,s-m)*pow(w*k-u*v,m)*pow(k,R*C-r-s);
  return z;
 }
 function dp(R,C,K){
  let d=Array(1<<(R+C)).fill(0n);d[0]=1n;
  for(let i=0;i<R;i++)for(let j=0;j<C;j++){
   let f=Array(d.length).fill(0n), x=1<<i,y=1<<(R+j);
   for(let b=0;b<d.length;b++)for(const [mask,c] of [[0,K[0]],[x,K[1]],[y,K[2]],[x|y,K[3]]])if(!(b&mask))f[b|mask]+=d[b]*c;
   d=f;
  }return d;
 }
 let rectangles=0,zeros=0,negative=0,full=0;
 for(let R=0;R<=3;R++)for(let C=0;C<=3;C++)for(let k=-1;k<=1;k++)for(let u=-1;u<=1;u++)for(let v=-1;v<=1;v++)for(let w=-1;w<=1;w++){
  let K=[k,u,v,w].map(BigInt),d=dp(R,C,K);
  for(let r=0;r<=R;r++)for(let s=0;s<=C;s++){
   let z=rect(R,C,r,s,K),ref=d[((1<<r)-1)|(((1<<s)-1)<<R)];
   assert(z===ref,`rectangle ${R},${C},${r},${s},${K}`);
   rectangles++;if(k===0)zeros++;if(z<0n)negative++;
  }
 }
 const words=(n,q)=>Array.from({length:q**n},(_,i)=>Array.from({length:n},()=>{let x=i%q;i=Math.floor(i/q);return x}));
 const idx=a=>a.reduceRight((n,x)=>3*n+x,0);
 const sector=x=>x===0?0:1;
 function blocks(A,B,K){
  let R=[0,0],C=[0,0],ar=[],br=[];
  A.forEach((x,i)=>{R[sector(x)]++;if(x===2)ar.push(i)});
  B.forEach((x,j)=>{C[sector(x)]++;if(x===2)br.push(j)});
  let z=0n;
  for(const a of words(ar.length,2))for(const b of words(br.length,2)){
   let r=[[0,0],[0,0]],s=[[0,0],[0,0]];
   a.forEach((x,i)=>r[sector(A[ar[i]])][x]++);
   b.forEach((x,j)=>s[x][sector(B[br[j]])]++);
   let p=1n;
   for(let i=0;i<2;i++)for(let j=0;j<2;j++)p*=rect(R[i],C[j],r[i][j],s[i][j],K[i][j]);
   z+=p;
  }return z;
 }
 function blocksCounts(A,B,K){
  let R=[0,0],C=[0,0],r=0,s=0;
  A.forEach(x=>{R[sector(x)]++;if(x===2)r++});
  B.forEach(x=>{C[sector(x)]++;if(x===2)s++});
  let z=0n;
  for(let i=0;i<=r;i++)for(let j=0;j<=s;j++){
   let rr=[[0,0],[i,r-i]],ss=[[0,j],[0,s-j]];
   let p=bin(r,i)*bin(s,j);
   for(let a=0;a<2;a++)for(let b=0;b<2;b++)p*=rect(R[a],C[b],rr[a][b],ss[a][b],K[a][b]);
   z+=p;
  }return z;
 }
 function transformed(A,F){
  let z=0n;
  function walk(i,a,p){if(i===A.length){z+=p*F[idx(a)];return}
   if(A[i]===0)walk(i+1,[...a,2],p);
   else{walk(i+1,[...a,A[i]-1],p);walk(i+1,[...a,2],-p)}
  }walk(0,[],1n);return z;
 }
 let seed=20261230;
 const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
 let allocation=0;
 for(let test=0;test<36;test++){
  let M=test<6?1:test<28?2:3;
  let E=Array.from({length:3},()=>[rand(3),rand(3),BigInt(rand(7)-3)]);
  let W=words(M,3),F=W.map(()=>BigInt(rand(7)-3)),G=W.map(()=>BigInt(rand(7)-3));
  let K=Array.from({length:2},()=>Array.from({length:2},()=>[0n,0n,0n,0n]));
  const image=(a,t)=>t===0?[1n,0n]:[BigInt(a===0),BigInt(a===1)];
  for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(const [x,y,w] of E){
   let [p,q]=image(x,a),[r,s]=image(y,b);
   for(const [i,c] of [p*r,q*r,p*s,q*s].entries())K[a][b][i]+=w*c;
  }
  let z=0n;
  for(const a of words(M*M,3)){
   let x=Array(M).fill(0),y=Array(M).fill(0),p=1n;
   a.forEach((e,i)=>{let [u,v,w]=E[e],r=Math.floor(i/M),c=i%M;x[r]=Math.min(2,x[r]+u);y[c]=Math.min(2,y[c]+v);p*=w});
   z+=p*F[idx(x)]*G[idx(y)];
  }
  let f=W.map(a=>transformed(a,F)),g=W.map(a=>transformed(a,G)),z2=0n;
  for(let i=0;i<W.length;i++)for(let j=0;j<W.length;j++){
   let c=blocksCounts(W[i],W[j],K);
   assert(c===blocks(W[i],W[j],K),"allocation");allocation++;
   z2+=f[i]*g[j]*c;
  }
  assert(z===z2,`monoid ${M}: ${z} != ${z2}`);full++;
 }
 return {rectangles,zeroConstant:zeros,negative,allocation,full,assertionsFailed:0};
}
console.log(JSON.stringify(run()));
