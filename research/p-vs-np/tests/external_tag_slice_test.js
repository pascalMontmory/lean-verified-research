// SPDX-License-Identifier: Apache-2.0
// Exact BigInt tests: local external tag coefficient extraction, Parseval and entropy.
function run() {
  const pow2=n=>1<<n, pop=x=>{let s=0;while(x){s^=1;x&=x-1;}return s}, bits=x=>{let s=0;while(x){s++;x&=x-1;}return s};
  const subs=m=>{let a=[];for(let s=m;;s=(s-1)&m){a.push(s);if(!s)return a.reverse()}};
  const pack=(x,m)=>{let r=0,k=1;for(let i=1;i<=m;i*=2)if(i&m){if(i&x)r|=k;k*=2}return r};
  const sign=x=>pop(x)?-1n:1n;
  const perm=(x,k,nl)=>nl&&k>=3&&((x&3)===3)?x^4:x;
  const gcd=(a,b)=>{while(b){let c=a%b;a=b;b=c}return a};
  const stats={instances:0,quadraticLocalSlices:0,contractionEntries:0,parseval:0,nonzeroTargetSlices:0,entropyExact:0,strictSliceImprovements:0,binaryBases:0};
  const check=(v,msg)=>{if(!v)throw Error(msg)};
  function transform(f,h,m,nl){let N=pow2(h),p=subs(m);return Array.from({length:N},(_,v)=>p.reduce((s,t)=>s+sign(pack(v,m)&perm(pack(t,m),bits(m),nl))*f[(v&~m)|t],0n))}
  function contract(L,R,N){return Array.from({length:N*N},(_,a)=>{let x=a/N|0,y=a%N,s=0n;for(let z=0;z<N;z++)s+=L[x][z]*R[y][z];return s})}
  function transformFactor(F,h,m,nl){let N=pow2(h),cols=Array.from({length:N},(_,z)=>transform(F.map(row=>row[z]),h,m,nl));return Array.from({length:N},(_,x)=>cols.map(c=>c[x]))}
  function transformTensor(T,h,ml,mr,nl,nr){let N=pow2(h), rows=Array.from({length:N},(_,x)=>transform(T.slice(x*N,(x+1)*N),h,mr,nr));let cols=Array.from({length:N},(_,y)=>transform(rows.map(r=>r[y]),h,ml,nl));return Array.from({length:N*N},(_,a)=>cols[a%N][a/N|0])}
  function quad(vals){
    let supp=[];for(let i=0;i<vals.length;i++)if(vals[i])supp.push(i);
    if(!supp.length)return true;
    let a=supp[0],amp=vals[a]<0n?-vals[a]:vals[a], set=new Set(supp.map(i=>i^a)),basis=[], span=[0],seen=new Set(span);
    for(let d of set){if(!seen.has(d)){basis.push(d);let more=span.map(x=>x^d);for(let t of more)seen.add(t);span.push(...more)}}
    if(span.length!==supp.length||span.some(d=>!set.has(d)))return false;
    let p=span.map(d=>{let v=vals[d^a];if(v!==amp&&v!==-amp)throw Error("nonconstant amplitude");return v<0n?1:0});
    for(let i=0;i<span.length;i++){let expected=p[0];for(let j=0;j<basis.length;j++)if(i&(1<<j)){expected^=p[1<<j]^p[0];for(let k=0;k<j;k++)if(i&(1<<k))expected^=p[(1<<j)|(1<<k)]^p[1<<j]^p[1<<k]^p[0]}if(p[i]!==expected)return false}
    return true;
  }
  function test(h,ml,mr,route,mode,nl,nr){
    let N=pow2(h),all=N-1,touch=ml|mr,free=all^touch,U=pow2(bits(free)),lam=subs(all^route),Z=subs(route),terms=[],orig=[],sliced=[];
    let nonlinearCopy=(x)=>((mode===2&&(ml&mr&7)===7)?perm(x,h,true):x);
    if(mode===3){ // genuine cubic phases with Toffoli external masks on both sides
      check(ml===all&&mr===all,"cubic tags");
      let L=Array.from({length:N},(_,x)=>Array.from({length:N},(_,z)=>sign(z&perm(x,h,true))));
      terms.push([L,L]);
    }else{
      let l=Z.length>1?Z[1]:0,m=Z.length>2?Z[2]:l;
      for(let f of lam)for(let j=0;j<(mode===0?1:4);j++){
        let weight=z=>{if(mode===0)return 1n;let a=pop(z&l),b=pop(z&m);return j===0?BigInt(!a):j===1?BigInt(!b):j===2?BigInt(a&&b):-BigInt(!a&&!b)};
        let L=Array.from({length:N},(_,x)=>Array.from({length:N},(_,z)=>(z&~route)||((nonlinearCopy(x)&route)!==z)?0n:weight(z)*sign(f&x)));
        let R=Array.from({length:N},(_,y)=>Array.from({length:N},(_,z)=>(z&~route)||((nonlinearCopy(y)&route)!==z)?0n:sign(f&y)));
        terms.push([L,R]);
      }
    }
    let scale=BigInt(mode===3?N:lam.length),target=Array.from({length:N*N},(_,a)=>(a/N|0)===a%N?scale:0n);
    let sumsq=a=>a.reduce((s,x)=>s+x*x,0n);
    let accum=0n,accumAfter=0n;
    for(let [L,R] of terms){
      let T=contract(L,R,N), Lp=transformFactor(L,h,ml,nl), Rp=transformFactor(R,h,mr,nr), Tp=contract(Lp,Rp,N),want=transformTensor(T,h,ml,mr,nl,nr);
      check(Tp.every((x,i)=>x===want[i]),"local extraction");stats.contractionEntries+=Tp.length;
      let a=sumsq(T),b=sumsq(Tp);check(b===a*BigInt(pow2(bits(ml)+bits(mr))),"parseval");stats.parseval++;
      accum+=a;accumAfter+=b;orig.push(T);sliced.push(Tp);
      for(let fixed of subs(touch))for(let F of [Lp,Rp]){
        let vals=[];for(let x of subs(free))for(let z=0;z<N;z++)vals.push(F[fixed|x][z]);
        check(quad(vals),"local coefficient not quadratic");stats.quadraticLocalSlices++;
      }
    }
    check(target.every((x,i)=>orig.reduce((s,T)=>s+T[i],0n)===x),"target");
    let transformed=transformTensor(target,h,ml,mr,nl,nr),denom=sumsq(target),afterDenom=sumsq(transformed);
    check(afterDenom===denom*BigInt(pow2(bits(ml)+bits(mr))),"target parseval");
    let best=false,strict=false,weightedNum=0n,weightedDen=0n;
    for(let p of subs(touch))for(let q of subs(touch)){
      let c=transformed[p*N+q],ix=[];for(let x of subs(free))for(let y of subs(free)){let i=(p|x)*N+(q|y);ix.push(i);check(transformed[i]===(x===y?c:0n),"target factor")}
      if(!c)continue;
      stats.nonzeroTargetSlices++;
      let ns=sliced.map(T=>ix.reduce((s,i)=>s+T[i]*T[i],0n));
      let ms=sliced.map(T=>subs(free).reduce((s,x)=>s+T[(p|x)*N+(q|x)],0n));
      let sn=ns.reduce((s,x)=>s+x,0n),sd=BigInt(U)*c*c;weightedNum+=sn;weightedDen+=sd;
      if(sn*denom<=accum*sd)best=true;if(sn*denom<accum*sd)strict=true;
      check(ms.reduce((s,x)=>s+x,0n)===BigInt(U)*c,"slice correlation");
      let selected=ms.map((m,j)=>[m<0n?-m:m,ns[j]]).filter(([a])=>a!==0n);
      let A=selected.reduce((s,[a])=>s+a,0n),g=selected.reduce((s,[a])=>gcd(s,a),0n),D=A/g,ex=0n,prod=1n;
      for(let [a,n] of selected){
        let num=BigInt(U)*n,den=a*a;
        check(num%den===0n,"ratio integral");let r=num/den,d=0n;while(r>1n&&r%2n===0n){r/=2n;d++}check(r===1n,"Gauss exponent");
        let p=a/g;ex+=p*d;prod*=p**p;
      }
      check((1n<<ex)*prod*A**(2n*D)<=D**D*(BigInt(U)*sn)**D,"entropy bound exact");
      stats.entropyExact++;
    }
    check(weightedDen===afterDenom&&weightedNum<=accumAfter&&best,"weighted slice existence");
    if(strict)stats.strictSliceImprovements++;
    stats.instances++;
  }
  for(let ml=0;ml<8;ml++)for(let mr=0;mr<8;mr++){
    test(3,ml,mr,ml|mr,0,true,true);
    test(3,ml,mr,ml|mr|1,1,true,false);
  }
  for(let h of [3,4]){
    let all=pow2(h)-1;test(h,all,all,all,2,false,true);test(h,all,all,all,3,true,true);
  }
  // Two different tag bases do not preserve a single common quadratic coefficient.
  check(!quad([1n,1n,1n,0n]),"three-point nonaffine support");
  // Over F2, coefficient extraction by any invertible binary 2x2 matrices
  // has at least one nonzero joint coefficient of the equality tensor.
  let mats=[];for(let a=0;a<16;a++){let m=Array.from({length:4},(_,i)=>(a>>i)&1);if((m[0]*m[3])^(m[1]*m[2]))mats.push(m)}
  for(let l of mats)for(let r of mats){
    let v=[];for(let i=0;i<2;i++)for(let j=0;j<2;j++)v.push((l[2*i]*r[2*j])^(l[2*i+1]*r[2*j+1]));
    check(v.some(Boolean),"binary nonzero slice");stats.binaryBases++;
  }
  return stats;
}
console.log(JSON.stringify(run(), null, 2));
