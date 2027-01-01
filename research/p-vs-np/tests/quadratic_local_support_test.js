// SPDX-License-Identifier: Apache-2.0
// Exact finite checks of local quadratic-phase support compilation.
function run() {
  const C={networks:0,cyclic:0,nonzero:0,zero:0,strictSupport:0,nonzeroAmplitudes:0,localWitnessChecks:0,externalChecks:0,pinnedOutputs:0,phaseChecks:0,targetGaussChecks:0,counterexamples:0};
  const ok=(v,s)=>{if(!v)throw Error(s)};
  const ip=(a,b)=>{let x=a&b,p=0;while(x){p^=1;x&=x-1}return p};
  const range=n=>Array.from({length:1<<n},(_,i)=>i);
  const sort=A=>[...new Set(A)].sort((a,b)=>a-b);
  const extend=(A,v)=>sort([...A,...A.map(x=>x^v)]);
  const span=A=>A.reduce((s,v)=>extend(s,v),[0]);
  const eq=(A,B)=>A.length===B.length&&A.every((x,i)=>x===B[i]);
  const dim=A=>{let k=Math.log2(A.length);ok(Number.isInteger(k),"non-binary dimension");return k};
  const basis=A=>{let S=[0],B=[];for(const x of A)if(!S.includes(x)){S=extend(S,x);B.push(x)}return B};
  const coset=(A,a)=>sort(A.map(x=>x^a));
  const select=(x,ids)=>ids.reduce((r,j,i)=>r|(((x>>j)&1)<<i),0);
  const sumvec=(B,m)=>B.reduce((v,b,i)=>v^(((m>>i)&1)?b:0),0);
  const allSpaces=n=>{let S=[[0]],seen=new Set(["0"]);for(let i=0;i<S.length;i++)for(let v=1;v<1<<n;v++){let W=extend(S[i],v),k=W.join(",");if(!seen.has(k)){seen.add(k);S.push(W)}}return S};
  let seed=20270101;
  const rnd=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n};
  function form(n){let a=rnd(1<<n),c=rnd(2),pairs=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(rnd(2))pairs.push((1<<i)|(1<<j));return x=>pairs.reduce((v,p)=>v^Number((x&p)===p),c^ip(a,x))}
  function test(net){
    const {V,edges,sites}=net, M=edges.reduce((s,e)=>s+e.b,0);
    const ids=Array.from({length:V},()=>[]),owner=Array(M),starts=[];
    let pos=0;for(const e of edges){starts.push(pos);for(let j=0;j<e.b;j++){ids[e.a].push(pos);ids[e.v].push(pos);owner[pos]=e.a;pos++}}
    const q=(x,z)=>sites.reduce((v,s,i)=>v^s.q(((x>>i)&1)|(select(z,ids[i])<<1)),0);
    const B=(x,z,k)=>q(x,z^k)^q(x,z)^q(0,k)^q(0,0);
    const valid=(x,z)=>sites.every((s,i)=>s.rows.every(([a,c])=>ip(a,((x>>i)&1)|(select(z,ids[i])<<1))===c));
    const homogeneous=z=>sites.every((s,i)=>s.rows.every(([a])=>!ip(a,select(z,ids[i])<<1)));
    const K=range(M).filter(homogeneous);
    const R=K.filter(k=>K.every(t=>!B(0,k,t)));
    const ell=range(M).find(e=>R.every(k=>ip(e,k)===(q(0,k)^q(0,0))));
    ok(ell!==undefined,"extension on radical");
    const dualSpaces=sites.map((s,i)=>span(s.rows.map(([a])=>a>>1)));
    const grads=(x,z)=>sites.map((s,i)=>{
      let y=((x>>i)&1)|(select(z,ids[i])<<1),g=0;
      for(let j=0;j<ids[i].length;j++){let v=1<<(j+1),k=ids[i][j];let h=s.q(y^v)^s.q(y)^s.q(v)^s.q(0);if(owner[k]===i)h^=(ell>>k)&1;g|=h<<j}return g
    });
    let fibres=[],values=[],projection=[];
    for(const x of range(V)){
      let Z=range(M).filter(z=>valid(x,z));
      if(Z.length)projection.push(x);
      let value=Z.reduce((s,z)=>s+(q(x,z)?-1:1),0),F=[];
      for(const z of Z){
        const g=grads(x,z);
        const stationary=K.every(k=>B(x,z,k)===ip(ell,k));
        let found=false;
        for(const u of range(M)){
          const good=sites.every((s,i)=>dualSpaces[i].includes(select(u,ids[i])^g[i]));
          if(good){F.push(z|(u<<M));found=true}
          C.localWitnessChecks++;
        }
        ok(found===stationary,"local multipliers vs global stationary");
      }
      ok(Boolean(F.length)===Boolean(value),"nonzero support");
      fibres.push(F);values.push(value);C.externalChecks++;
    }
    const S=range(V).filter(x=>values[x]);
    if(S.length<projection.length)C.strictSupport++;
    if(S.length){
      C.nonzero++;
      const a=S[0],W=coset(S,a),amp=Math.abs(values[a]);
      ok(eq(span(W),W),"affine output support");
      const k0=fibres[a][0],J=coset(fibres[a],k0);
      ok(eq(span(J),J),"affine witness kernel");
      const mask=range(2*M).find(m=>new Set(J.map(z=>z&m)).size===J.length&&range(2*M).filter(i=>(i&m)===i).length===J.length);
      ok(mask!==undefined,"pin basis");
      for(const x of range(V)){
        if(fibres[x].length)ok(eq(coset(fibres[x],fibres[x][0]),J),"common pinned kernel");
        ok(fibres[x].filter(z=>!(z&mask)).length===Number(S.includes(x)),"unique witness after pin");C.pinnedOutputs++;
      }
      // Fit the external quadratic on an affine basis, then compare every signed output.
      const Wb=basis(W),d=Wb.length,sign=x=>Number(values[x]<0),c=sign(a);
      const lin=Wb.map(w=>sign(a^w)^c),pairs=[];
      for(let i=0;i<d;i++)for(let j=i+1;j<d;j++)pairs.push([i,j,sign(a^Wb[i]^Wb[j])^c^lin[i]^lin[j]]);
      const p=m=>pairs.reduce((s,[i,j,b])=>s^(b&((m>>i)&1)&((m>>j)&1)),lin.reduce((s,b,i)=>s^(b&((m>>i)&1)),c));
      for(const m of range(d)){let x=a^sumvec(Wb,m);ok(Math.abs(values[x])===amp,"constant amplitude");C.nonzeroAmplitudes++;ok(sign(x)===p(m),"quadratic output phase");C.phaseChecks++}
      // Independent exact target correlations: average amplitude is attenuated by dimension deficit and half polar rank.
      for(const E of allSpaces(V)){
        const I=E.filter(x=>W.includes(x)),U=E.filter(x=>S.includes(x)),mu=E.reduce((s,x)=>s+values[x],0);
        if(U.length){const a0=U[0],pol=(u,v)=>sign(a0)^sign(a0^u)^sign(a0^v)^sign(a0^u^v),rad=I.filter(u=>I.every(v=>!pol(u,v))),r=dim(I)-dim(rad);
          ok(r%2===0,"even polar rank");
          const vanish=rad.some(k=>sign(a0^k)!==sign(a0));
          ok(Math.abs(mu)===(vanish?0:amp*I.length/(2**(r/2))),"Gauss correlation");
        }else ok(mu===0,"disjoint target");
        C.targetGaussChecks++;
      }
    }else C.zero++;
    C.networks++;if(edges.length>=V)C.cyclic++;
    return {S,projection,values};
  }
  for(let i=0;i<1500;i++){
    const V=3,edges=[{a:0,v:1,b:1+rnd(2)},{a:1,v:2,b:1}];
    if(i%2)edges.push({a:2,v:0,b:1});
    let sites=Array.from({length:V},(_,v)=>{
      let n=1+edges.filter(e=>e.a===v||e.v===v).reduce((s,e)=>s+e.b,0);
      let witness=rnd(1<<n),rows=Array.from({length:rnd(4)},()=>{let a=rnd(1<<n);return[a,ip(a,witness)^(rnd(8)===0?1:0)]});
      return{rows,q:form(n)}
    });
    test({V,edges,sites});
  }
  // q=xz: ignoring the phase loses the nonzero support.
  let t=test({V:2,edges:[{a:0,v:1,b:1}],sites:[{rows:[],q:y=>(y&1)&((y>>1)&1)},{rows:[],q:y=>0}]});
  ok(t.projection.length===4&&t.S.length===2&&t.values[0]===2&&t.values[1]===0,"cancellation example");C.counterexamples++;
  // q=z: zero polar form alone is not enough; the affine correction ell is essential.
  t=test({V:2,edges:[{a:0,v:1,b:1}],sites:[{rows:[],q:y=>(y>>1)&1},{rows:[],q:y=>0}]});
  ok(t.projection.length===4&&t.S.length===0,"linear radical obstruction");C.counterexamples++;
  return C;
}
console.log(JSON.stringify(run(),null,2));
