// SPDX-License-Identifier: Apache-2.0
// Pascal Montmory research; exact BigInt checks.
function run() {
  let seed=20261230;
  const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
  const weight=()=>BigInt(rand(5)-2);
  const pop=x=>((x&1)+((x>>1)&1));
  const mu=(t,s)=>(t&s)===t?(pop(t^s)%2?-1n:1n):0n;
  const idx=(arr)=>arr.join(",");
  const hist=arr=>{const h=[0,0,0,0];for(const x of arr)h[x]++;return h};
  const vectors=(n,b)=>Array.from({length:b**n},(_,i)=>Array.from({length:n},(_,j)=>Math.floor(i/b**j)%b));
  let comparisons=0,coeffChecks=0,negative=0,nonzero=0;
  function trial(m) {
    const depth=Math.log2(m), R=2;
    const make=()=>({
      leaf:Array.from({length:R},()=>Array.from({length:4},weight)),
      levels:Array.from({length:depth},()=>Array.from({length:R},()=>Array.from({length:R},()=>Array.from({length:R},weight))))
    });
    const row=make(),col=make();
    const A=[rand(4),rand(4)],B=[rand(4),rand(4)],w=[weight(),weight()];
    const V=vectors(m,4);
    function evalTree(T,values,transform) {
      let layer=values.map(s=>Array.from({length:R},(_,a)=>transform?T.leaf[a].reduce((z,v,u)=>z+v*mu(s,u),0n):T.leaf[a][s]));
      for(let d=0;d<depth;d++){
        const next=[];
        for(let i=0;i<layer.length;i+=2)next.push(Array.from({length:R},(_,a)=>{
          let z=0n;for(let b=0;b<R;b++)for(let c=0;c<R;c++)z+=T.levels[d][a][b][c]*layer[i][b]*layer[i+1][c];return z;
        }));
        layer=next;
      }
      return layer[0][0];
    }
    function polynomial(T){
      let layer=Array.from({length:R},(_,a)=>{
        const map=new Map();
        for(let t=0;t<4;t++)map.set(idx(hist([t])),T.leaf[a].reduce((z,v,u)=>z+v*mu(t,u),0n));
        return map;
      });
      for(let d=0;d<depth;d++){
        const next=Array.from({length:R},()=>new Map());
        for(let a=0;a<R;a++)for(let b=0;b<R;b++)for(let c=0;c<R;c++)
          for(const [h,x] of layer[b])for(const [k,y] of layer[c]){
            const key=idx(h.split(",").map((v,i)=>+v+ +k.split(",")[i]));
            next[a].set(key,(next[a].get(key)||0n)+T.levels[d][a][b][c]*x*y);
          }
        layer=next;
      }
      const brute=new Map();
      for(const v of V){const k=idx(hist(v));brute.set(k,(brute.get(k)||0n)+evalTree(T,v,true))}
      for(const [k,v] of brute){if(v!==(layer[0].get(k)||0n))throw Error("coefficient");coeffChecks++;}
      return layer[0];
    }
    const p=polynomial(row),q=polynomial(col);
    const K=Array.from({length:4},(_,t)=>Array.from({length:4},(_,u)=>w.reduce((z,v,b)=>z+(((A[b]&t)===A[b]&&(B[b]&u)===B[b])?v:0n),0n)));
    let compressed=0n;
    for(const [hs,x] of p)for(const [ks,y] of q){
      const h=hs.split(",").map(Number),k=ks.split(",").map(Number);
      let z=x*y;
      for(let t=0;t<4;t++)for(let u=0;u<4;u++)z*=K[t][u]**BigInt(h[t]*k[u]);
      compressed+=z;
    }
    const rows=new Map(V.map(v=>[idx(v),evalTree(row,v,false)])),cols=new Map(V.map(v=>[idx(v),evalTree(col,v,false)]));
    let direct=0n;
    for(let bits=0;bits<2**(m*m);bits++){
      const rv=Array(m).fill(0),cv=Array(m).fill(0);let z=1n;
      for(let i=0;i<m;i++)for(let j=0;j<m;j++){const b=(bits>>(i*m+j))&1;rv[i]|=A[b];cv[j]|=B[b];z*=w[b]}
      direct+=z*rows.get(idx(rv))*cols.get(idx(cv));
    }
    if(direct!==compressed)throw Error("contraction");
    comparisons++;if(direct<0n)negative++;if(direct!==0n)nonzero++;
  }
  for(let i=0;i<80;i++)trial(2);
  for(let i=0;i<8;i++)trial(4);
  function covers(edges){
    let n=0;for(let bits=0;bits<2**edges.length;bits++){let r=0,c=0;edges.forEach(([i,j],k)=>{if((bits>>k)&1){r|=1<<i;c|=1<<j}});if(r===15&&c===15)n++}return n;
  }
  const cycle=Array.from({length:4},(_,i)=>[[i,i],[i,(i+1)%4]]).flat();
  const blocks=Array.from({length:4},(_,i)=>[[i,2*Math.floor(i/2)],[i,2*Math.floor(i/2)+1]]).flat();
  const edgeCovers=[covers(cycle),covers(blocks)];
  if(edgeCovers[0]===edgeCovers[1])throw Error("mask");
  return {comparisons,coeffChecks,negative,nonzero,edgeCovers};
}
console.log(run());
