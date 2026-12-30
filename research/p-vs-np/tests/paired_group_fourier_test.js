// SPDX-License-Identifier: Apache-2.0
// Exact BigInt tests: cyclotomic histogram contraction and shared odd inverse.
function run() {
  let seed=20261230, rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n}, w=()=>BigInt(rnd(7)-3);
  const gcd=(a,b)=>b?gcd(b,a%b):a, mod=(x,m)=>(x%m+m)%m;
  const inv=(a,m)=>{let b=m,x=1n,y=0n;while(b){let q=a/b;[a,b]=[b,a%b];[x,y]=[y,x-q*y]}if(a!==1n)throw Error("inverse");return mod(x,m)};
  const polys={2:[1,1],3:[1,1,1],4:[1,0,1],6:[1,-1,1],12:[1,0,-1,0,1]};
  let cases=0, residues=0, negative=0, nonintegral=0;
  for(const [a,b,M,reps] of [...[2,3,4,6].flatMap(a=>[2,3,4,6].map(b=>[a,b,2,4])),[2,3,4,3],[3,3,4,2]]){
    const l=a*b/gcd(a,b), phi=polys[l].map(BigInt), d=phi.length-1, zero=()=>Array(d).fill(0n);
    const add=(x,y)=>x.map((v,i)=>v+y[i]), scale=(x,k)=>x.map(v=>v*k);
    const reduce=z=>{z=z.slice();for(let i=z.length-1;i>=d;i--)for(let j=0;j<d;j++)z[i-d+j]-=z[i]*phi[j];return Array.from({length:d},(_,i)=>z[i]||0n)};
    const mul=(x,y)=>{let z=Array(2*d-1).fill(0n);for(let i=0;i<d;i++)for(let j=0;j<d;j++)z[i+j]+=x[i]*y[j];return reduce(z)};
    const one=zero();one[0]=1n;
    const roots=Array.from({length:l},(_,i)=>reduce(Array.from({length:i+1},(_,j)=>BigInt(i===j))));
    const root=k=>roots[((k%l)+l)%l], pow=(x,n)=>{let r=one;while(n){if(n%2)r=mul(r,x);x=mul(x,x);n=Math.floor(n/2)}return r};
    function hist(n,k,fn){let ar=Array(n).fill(0);function rec(i){if(i===n){fn(ar);return}for(let j=0;j<k;j++){ar[i]=j;rec(i+1)}}rec(0)}
    for(let rep=0;rep<reps;rep++){
      const W=[w(),w()], A=[rnd(a),rnd(a)], B=[rnd(b),rnd(b)];
      const depth=Math.log2(M), f=Array.from({length:2},()=>Array.from({length:a},w)), g=Array.from({length:2},()=>Array.from({length:b},w));
      const rules=()=>Array.from({length:depth},()=>Array.from({length:2},()=>Array.from({length:4},w)));
      const r=rules(),s=rules();
      function evalTree(xs,fs,rs,q=0,dep=0,lo=0,hi=xs.length){if(hi-lo===1)return fs[q][xs[lo]];let mid=(lo+hi)/2,z=0n;for(let i=0;i<2;i++)for(let j=0;j<2;j++)z+=rs[dep][q][2*i+j]*evalTree(xs,fs,rs,i,dep+1,lo,mid)*evalTree(xs,fs,rs,j,dep+1,mid,hi);return z}
      let Z=0n;
      hist(M*M,2,letters=>{let u=Array(M).fill(0),v=Array(M).fill(0),p=1n;for(let i=0;i<M;i++)for(let j=0;j<M;j++){let e=letters[i*M+j];u[i]=(u[i]+A[e])%a;v[j]=(v[j]+B[e])%b;p*=W[e]}Z+=p*evalTree(u,f,r)*evalTree(v,g,s)});
      if(Z<0n)negative++;
      function histogramPoly(k,fs,rs){
        const hats=fs.map(row=>Array.from({length:k},(_,c)=>row.reduce((z,val,t)=>add(z,scale(root(-c*t*l/k),val)),zero())));
        function rec(dep,q){let out=new Map();const put=(key,val)=>out.set(key,add(out.get(key)||zero(),val));
          if(dep===depth){for(let c=0;c<k;c++){let h=Array(k).fill(0);h[c]=1;put(h.join(","),hats[q][c])}return out}
          const child=[rec(dep+1,0),rec(dep+1,1)];
          for(let i=0;i<2;i++)for(let j=0;j<2;j++)for(const [x,p] of child[i])for(const [y,t] of child[j]){const xx=x.split(",").map(Number),yy=y.split(",").map(Number);put(xx.map((v,c)=>v+yy[c]).join(","),scale(mul(p,t),rs[dep][q][2*i+j]))}
          return out}
        return rec(0,0)}
      const P=histogramPoly(a,f,r),Q=histogramPoly(b,g,s);
      const K=Array.from({length:a},(_,c)=>Array.from({length:b},(_,e)=>W.reduce((z,val,i)=>add(z,scale(root(c*A[i]*l/a+e*B[i]*l/b),val)),zero())));
      let N=zero(), terms=[];const D=BigInt(a*b)**BigInt(M);let odd=D,v=0;while(odd%2n===0n){odd/=2n;v++}
      for(const [x,p] of P)for(const [y,t] of Q){let h=x.split(",").map(Number),i=y.split(",").map(Number),u=mul(p,t);for(let c=0;c<a;c++)for(let e=0;e<b;e++)u=mul(u,pow(K[c][e],h[c]*i[e]));N=add(N,u);terms.push(u[0]);if(u[0]%D!==0n)nonintegral++}
      if(N[0]!==D*Z||N.slice(1).some(x=>x!==0n))throw Error("Fourier exact");
      const T=32, modulus=1n<<BigInt(T+v), multiplier=inv(odd,modulus), R=terms.map(t=>mod(t*multiplier,modulus));
      for(const beta of [1,2,3,7,16,32]){let m=1n<<BigInt(beta+v);if(mod(R.reduce((x,y)=>x+y,0n)-((1n<<BigInt(v))*Z),m)!==0n)throw Error("dyadic residue");residues++}
      cases++;
    }
  }
  return {cases,residues,negative,nonintegral};
}
console.log(run());
