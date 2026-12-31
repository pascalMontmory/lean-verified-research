// SPDX-License-Identifier: Apache-2.0
function check(){
 let seed=713,ncases=0,comparisons=0,sharp=0,terms=0;
 const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
 const pc=n=>{let k=0;while(n){n&=n-1;k++}return k};
 function fibre(cols,target){
  const piv=new Map();for(let x of cols){while(x){let j=31-Math.clz32(x);if(piv.has(j))x^=piv.get(j);else{piv.set(j,x);break}}}
  while(target){let j=31-Math.clz32(target);if(!piv.has(j))return 0n;target^=piv.get(j)}
  return 1n<<BigInt(cols.length-piv.size)
 }
 function direct(w,a,s){let z=0n;for(let x=0;x<2**w.length;x++){let y=0,p=1n;for(let i=0;i<w.length;i++){let b=x>>i&1;if(b)y^=a[i];p*=w[i][b]}if(y===s)z+=p}return z}
 function compiled(w,a,s,b){
  const n=w.length,base=w.map(v=>v.map(x=>Number((x%2n+2n)%2n))),c=w.map((v,i)=>v.map((x,j)=>(x-BigInt(base[i][j]))/2n));let z=0n;
  function go(i,k,p,target,free){if(k>=b||p===0n)return;if(i===n){terms++;z+=(1n<<BigInt(k))*p*fibre(free,target);return}
   const [u,v]=base[i];
   if(u&&v)go(i+1,k,p,target,[...free,a[i]]);
   else if(u||v)go(i+1,k,p,target^(v?a[i]:0),free);
   go(i+1,k+1,p*c[i][0],target,free);
   go(i+1,k+1,p*c[i][1],target^a[i],free);
  }go(0,0,1n,s,[]);return z;
 }
 for(let n=0;n<=9;n++)for(let j=0;j<90;j++){const r=rnd(7),a=Array.from({length:n},()=>rnd(2**r)),s=rnd(2**r),w=Array.from({length:n},()=>[BigInt(rnd(19)-9),BigInt(rnd(19)-9)]);const d=direct(w,a,s);ncases++;for(let b=1;b<=5;b++){if((compiled(w,a,s,b)-d)%(1n<<BigInt(b)))throw Error("mismatch");comparisons++}}
 for(let n=1;n<=12;n++)for(let r=0;r<=n;r++){let a=Array.from({length:n},(_,i)=>i<r?2**i:0),w=a.map(()=>[1n,1n]);if(direct(w,a,0)!==(1n<<BigInt(n-r)))throw Error("sharp");sharp++}
 return {ncases,comparisons,sharp,terms};
}
console.log(check());
