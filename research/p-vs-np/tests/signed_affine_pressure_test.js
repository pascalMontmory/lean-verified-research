// SPDX-License-Identifier: Apache-2.0
// Exact finite checks; no general circuit lower bound or Lean verification.
function run() {
  const C={fourier:0,correlations:0,repairs:0,repairOutputs:0,identities:0,jensenExact:0,localContractions:0,pinnedFibres:0,crossingEntries:0,sharpExamples:0,parityCounterexample:0};
  const ok=(v,msg)=>{if(!v)throw Error(msg)};
  const ip=(a,b)=>{let x=a&b,p=0;while(x){p^=1;x&=x-1}return p};
  const sgn=(a,b)=>ip(a,b)?-1:1;
  const dim=A=>{let d=Math.log2(A.length);ok(Number.isInteger(d),"dimension");return d};
  const range=n=>Array.from({length:1<<n},(_,i)=>i);
  const sort=A=>[...new Set(A)].sort((a,b)=>a-b);
  const extend=(A,v)=>sort([...A,...A.map(x=>x^v)]);
  const span=A=>A.reduce((s,v)=>extend(s,v),[0]);
  const coset=(W,a)=>sort(W.map(w=>w^a));
  const inter=(A,B)=>A.filter(x=>B.includes(x));
  const eq=(A,B)=>A.length===B.length&&A.every((x,i)=>x===B[i]);
  const orth=(A,n)=>range(n).filter(y=>A.every(x=>!ip(x,y)));
  const atom=(W,a,h,c=1)=>({W,a,h,c,S:coset(W,a)});
  const val=(t,x)=>t.S.includes(x)?t.c*sgn(t.h,x):0;
  const gcd=(a,b)=>b?gcd(b,a%b):a;
  const mul=([a,b],[c,d])=>[a*c+2n*b*d,a*d+b*c];
  const pow=(a,k)=>{let r=[1n,0n];while(k){if(k%2)r=mul(r,a);k=Math.floor(k/2);if(k)a=mul(a,a)}return r};
  const ge=([a,b],z)=>a>=z||(b>=0n&&2n*b*b>=(z-a)*(z-a));
  function allSpaces(n){let out=[[0]],seen=new Set(["0"]);for(let i=0;i<out.length;i++)for(let v=1;v<1<<n;v++){let W=extend(out[i],v),k=W.join(",");if(!seen.has(k)){seen.add(k);out.push(W)}}return out}
  const cache=new Set();
  function repair(n,E,W){
    const key=[n,E.join(","),W.join(",")].join("|");if(cache.has(key))return;cache.add(key);
    const I=inter(E,W),r=dim(W)-dim(I),tau=dim(E)-dim(I);
    let R=W,checks=[];
    for(const l of orth(E,n)){let J=R.filter(x=>!ip(x,l));if(J.length<R.length){checks.push(l);R=J}}
    ok(eq(R,I)&&checks.length===r,"repair checks");
    let J=I,V=[0],basis=[];
    for(const v of E)if(!J.includes(v)){J=extend(J,v);V=extend(V,v);basis.push(v)}
    ok(eq(J,E)&&basis.length===tau,"repair complement");
    const count=new Map();for(const a of R)for(const b of V)count.set(a^b,1+(count.get(a^b)||0));
    for(const x of range(n)){ok((count.get(x)||0)===Number(E.includes(x)),"unique repair");C.repairOutputs++}
    C.repairs++;
  }
  function corr(n,E,t){
    const I=inter(E,t.W),S=inter(E,t.S);
    const actual=E.reduce((s,x)=>s+val(t,x),0);
    const expect=S.length&&I.every(x=>!ip(x,t.h))?t.c*sgn(t.h,S[0])*I.length:0;
    ok(actual===expect,"target correlation");
    // Dual correlation: unnormalised Walsh transform divided by |E|; its average on E^perp equals original average on E.
    const F=orth(E,n),U=orth(t.W,n);
    const dualSum=F.reduce((s,y)=>s+(U.includes(y^t.h)?t.c*t.W.length*sgn(t.a,y^t.h):0),0);
    ok(dualSum===actual*F.length,"dual correlation");
    C.correlations++;
    return actual?{w:Math.abs(actual),d:dim(E)+dim(t.W)-2*dim(I)}:null;
  }
  function identity(n,E,T,K=1){
    for(const x of range(n))ok(T.reduce((s,t)=>s+val(t,x),0)===K*Number(E.includes(x)),"signed identity");
    const cs=T.map(t=>{let z=corr(n,E,t);if(z)repair(n,E,t.W);return z}).filter(Boolean);
    let total=cs.reduce((s,z)=>s+z.w,0);
    ok(total>=K*E.length,"target triangle");
    const g=cs.reduce((s,z)=>gcd(s,z.w),0);
    const weights=cs.map(z=>({w:z.w/g,d:z.d}));
    const W=total/g;
    let a=0n,b=0n,D=0;
    for(const z of weights){let v=BigInt(z.w)*(1n<<BigInt(Math.floor(z.d/2)));if(z.d%2)b+=v;else a+=v;D+=z.w*z.d}
    // (A/W)^(2W) >= 2^(sum_j w_j d_j), tested in Z[sqrt(2)].
    if(W<=512){ok(ge(pow([a,b],2*W),BigInt(W)**BigInt(2*W)*(1n<<BigInt(D))),"exact Jensen");C.jensenExact++}
    C.identities++;
    return {a,b,W,D};
  }
  for(let n=1;n<=3;n++){
    let spaces=allSpaces(n);
    for(const W of spaces){
      let U=orth(W,n),seen=new Set();
      for(const a of range(n)){
        let S=coset(W,a),key=S.join(",");if(seen.has(key))continue;seen.add(key);
        for(const h of range(n)){
          let t=atom(W,a,h);
          for(const y of range(n)){
            let got=range(n).reduce((s,x)=>s+val(t,x)*sgn(x,y),0);
            let want=U.includes(y^h)?W.length*sgn(a,y^h):0;
            ok(got===want,"Walsh transform");C.fourier++;
          }
          for(const E of spaces)corr(n,E,t);
        }
      }
    }
    for(const E of spaces){identity(n,E,[atom(E,0,0)]);for(const W of spaces)repair(n,E,W)}
  }
  let seed=123456789;
  const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
  const randomSpace=n=>span(Array.from({length:rnd(n+1)},()=>rnd(1<<n)));
  for(let n=2;n<=5;n++)for(let j=0;j<180;j++){
    const E=randomSpace(n);let T=[atom(E,0,0,2)];
    // Exact alternative: disjoint split or parent minus sibling, keeping the character.
    for(let k=0;k<8;k++){
      const i=rnd(T.length),t=T[i],v=range(n).find(v=>!t.W.includes(v)),h=range(n).find(h=>t.W.some(w=>ip(h,w)));
      if(k%2&&h!==undefined){const V=t.W.filter(w=>!ip(h,w)),u=t.W.find(w=>ip(h,w));T.splice(i,1,atom(V,t.a,t.h,t.c),atom(V,t.a^u,t.h,t.c))}
      else if(v!==undefined){let P=extend(t.W,v);T.splice(i,1,atom(P,t.a,t.h,t.c),atom(t.W,t.a^v,t.h,-t.c))}
      else if(h!==undefined){const V=t.W.filter(w=>!ip(h,w)),u=t.W.find(w=>ip(h,w));T.splice(i,1,atom(V,t.a,t.h,t.c),atom(V,t.a^u,t.h,t.c))}
    }
    // A genuinely signed zero pair can overlap the target with arbitrary multiplicity.
    for(let k=0;k<3;k++){let W=randomSpace(n),a=rnd(1<<n),h=rnd(1<<n),c=1+rnd(4);T.push(atom(W,a,h,c),atom(W,a,h,-c))}
    identity(n,E,T,2);
  }
  for(let n=1;n<=6;n++){
    // Sharp point partition: A/W=2^(n/2), E[r+tau]=n.
    let E=range(n),T=E.map(a=>atom([0],a,0)),r=identity(n,E,T);
    ok(r.D===n*r.W&&eq(mul([r.a,r.b],[r.a,r.b]).map(Number),[r.W*r.W*2**n,0]),"sharp partition");C.sharpExamples++;
    // One large branch and lexicographic complement: small primal mass, large dual mass.
    E=[0];T=[atom(range(n),0,0)];for(let j=0;j<n;j++){let W=range(n).filter(x=>x%(1<<(j+1))===0);T.push(atom(W,1<<j,0,-1))}
    r=identity(n,E,T);ok(r.D===n*r.W&&r.W===1,"sharp leakage");C.sharpExamples++;
  }
  // Claude's one-bit crossing: target a=b,a'=b'. iota minus alpha, with alpha=(a-b')(a'-b).
  const E=range(4).filter(x=>((x&1)===((x>>2)&1))&&(((x>>1)&1)===((x>>3)&1)));
  const S0=range(4).filter(x=>(x&1)===((x>>1)&1)&&((x>>2)&1)===((x>>3)&1));
  const S1=range(4).filter(x=>(x&1)!==((x>>3)&1)&&((x>>1)&1)!==((x>>2)&1));
  const T=[atom(S0,0,0),atom(coset(S1,S1[0]),S1[0],3,-1)];
  let cr=identity(4,E,T);ok(cr.a===2n*BigInt(cr.W)&&cr.b===0n&&cr.D===2*cr.W,"crossing price");
  for(let n=1;n<=3;n++)for(let x=0;x<16**n;x++){
    let product=1,target=1;for(let i=0;i<n;i++){let z=(x>>(4*i))&15;product*=T.reduce((s,t)=>s+val(t,z),0);target*=Number(E.includes(z))}
    ok(product===target,"repeated crossing");C.crossingEntries++;
  }
  // Local character-affine contractions: 2 bits per external site, 2 shared bits.
  for(let j=0;j<1200;j++){
    let A=atom(randomSpace(4),rnd(16),rnd(16)),B=atom(randomSpace(4),rnd(16),rnd(16));
    let fibres=range(4).map(x=>range(2).filter(z=>A.S.includes((x&3)|(z<<2))&&B.S.includes((x>>2)|(z<<2))));
    let f=range(4).map(x=>fibres[x].reduce((s,z)=>s+val(A,(x&3)|(z<<2))*val(B,(x>>2)|(z<<2)),0));
    const S=range(4).filter(x=>fibres[x].length);
    if(S.length){
      let a=S[0],W=coset(S,a),K=coset(fibres[a],fibres[a][0]);ok(eq(span(W),W)&&eq(span(K),K),"affine projection");
      for(const x of S)ok(eq(coset(K,fibres[x][0]),fibres[x]),"constant kernel");
      if(f.some(Boolean)){const amp=Math.abs(f.find(Boolean));ok(range(4).some(h=>[1,-1].some(c=>range(4).every(x=>f[x]===Number(S.includes(x))*amp*c*sgn(h,x)))),"signed projection")}
      let mask=range(2).find(m=>new Set(K.map(z=>z&m)).size===K.length&&2**(ip(m,1)+ip(m,2))===K.length);
      ok(mask!==undefined,"pin basis");
      for(const x of range(4)){ok(fibres[x].filter(z=>!(z&mask)).length===Number(S.includes(x)),"unique pinned witness");C.pinnedFibres++}
    }else ok(f.every(x=>x===0),"empty");
    C.localContractions++;
  }
  // F2 parity identity cannot be lifted with rational scalar coefficients on the same supports.
  for(const x of range(3)){let count=[0,1,2].filter(j=>!(x&(1<<j))).length;ok(count%2===Number(!ip(x,7)),"parity identity");C.parityCounterexample++}
  for(const x of [3,5,6])ok([0,1,2].filter(j=>!(x&(1<<j))).length===1,"forces coefficient one");
  ok([0,1,2].length!==1,"contradiction at zero");
  return C;
}
console.log(JSON.stringify(run(),null,2));
