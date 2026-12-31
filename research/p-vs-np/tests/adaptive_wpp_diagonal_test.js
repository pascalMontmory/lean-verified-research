// SPDX-License-Identifier: Apache-2.0
// Pascal Montmory research, 2026-12-31. Exact BigInt tests, no dependencies.
function testAdaptiveWPP() {
  let seed=202612312328>>>0;
  const rand=(n)=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
  const check=(b,m)=>{if(!b)throw Error(m)};
  const mod=(a,m)=>(a%m+m)%m;
  const sum=a=>a.reduce((x,y)=>x+y,0n);
  const two=e=>1n<<BigInt(e);
  const split=H=>{let e=0;while(H%2===0){H/=2;e++}return [e,H]};
  function digits(h,t){
    // Random-access digit formula of the prior note, independently checked.
    const H=BigInt(h), out=[0]; if(!t)return [];
    out[0]=1;
    let r=H===1n?0n:mod(-((H+1n)/2n),H);
    for(let j=1;j<t;j++){out.push(Number(r%2n));r=mod(r*((H+1n)/2n),H)}
    let inv=sum(out.map((d,j)=>BigInt(d)*two(j)));
    check(mod(BigInt(h)*inv,two(t))===1n,"inverse");
    return out.map((d,j)=>d?j:-1).filter(j=>j>=0);
  }
  function weightList(H,truth,b){
    const g=[...Array(truth?H:0).fill(1n),1n,-1n,1n,-1n,0n];
    return b?g:[...Array(H).fill(1n),...g.map(x=>-x)];
  }
  function allReduce(a){
    let v=a.slice();
    for(let step=1;step<a.length;step*=2){const old=v;v=old.map((z,i)=>z+old[i^step]);}
    check(v.every(z=>z===a.reduce((p,q)=>p+q,0)),"reduce");
    return v[0];
  }
  let cases=0,traces=0,wrong=0,gapChecks=0,coeffChecks=0,tailCases=0,nontrivialOdd=0,brute=0,wrongUnnormalized=0;
  const normals=[1,2,3,4,5,6,7,10,12,15];
  for(let trial=0;trial<40;trial++){
    const R=trial<8?2:4, J=2, B=trial%2?32:16, D=two(B-1);
    const table=Array.from({length:11},()=>({H:normals[rand(normals.length)],v:rand(7)%2}));
    const offset=rand(11);
    const adr=(a,t,prev)=> (offset+7*a+3*t+5*prev)%11;
    const trueBits=[];
    for(let a=0;a<R;a++){let prev=0;for(let t=0;t<J;t++){prev=table[adr(a,t,prev)].v;trueBits.push(prev)}}
    const coefficient=(mask,tau)=>BigInt(((mask*13+tau*7+trial*3)%7)-3);
    const targetMask=trueBits.reduce((m,b,i)=>m+(b<<i),0);
    let compiled=0n, kept=0n, full=0n, correctTraces=0;
    for(let mask=0;mask<2**(R*J);mask++){
      traces++;
      const groups=[], eSite=Array(R).fill(0);
      for(let a=0;a<R;a++){let prev=0;for(let t=0;t<J;t++){
        const b=(mask>>(a*J+t))&1, {H,v}=table[adr(a,t,prev)], [e,h]=split(H);
        const ws=weightList(H,v,b), g=sum(ws);
        check(g===(v===b?BigInt(H):0n),"gap");gapChecks++;
        groups.push({g,h,H,ws});eSite[a]+=e;prev=b;
      }}
      const E=allReduce(eSite), G=groups.reduce((p,z)=>p*z.g,1n);
      if(mask!==targetMask){check(G===0n,"false trace");wrong++;continue;}
      correctTraces++;check(G>0n,"true trace");
      if(groups.some(z=>z.h>1))nontrivialOdd++;
      if(G!==two(E))wrongUnnormalized++;
      for(let tau=1;tau<B;tau++){
        const c=coefficient(mask,tau);full+=c*two(B-1-tau);
        if(tau+E>=B)continue;
        kept+=c*two(B-1-tau);
        let poly=[1n];
        for(const z of groups){const js=digits(z.h,tau), nxt=Array(poly.length+tau-1).fill(0n);
          for(let k=0;k<poly.length;k++)for(const j of js)nxt[k+j]+=poly[k];
          poly=nxt;
        }
        let contribution=0n;
        for(let k=0;k<poly.length;k++){const shift=tau+E-k;if(shift>0)contribution+=c*G*poly[k]*two(B-1-shift);}
        check(mod(contribution-c*two(B-1-tau),D)===0n,"per-scale normalization");coeffChecks++;compiled+=contribution;
      }
    }
    check(correctTraces===1,"unique correct transcript");check(mod(compiled-kept,D)===0n,"total mod 1");
    if(full!==kept)tailCases++;
    const Emax=2*R*J; // max valuation in the chosen normalizer catalogue
    const cutoff=Math.max(1,B-Emax);
    let tailBound=0n;for(let tau=cutoff;tau<B;tau++)tailBound+=3n*two(B-1-tau);
    check((full-kept<0n?kept-full:full-kept)<=tailBound,"tail");
    cases++;
  }
  // Independent explicit witness-product expansion on smaller examples.
  for(let i=0;i<100;i++){
    const H1=normals[rand(6)], H2=normals[rand(6)], v1=rand(7)%2,v2=rand(7)%2;
    const b1=rand(7)%2,b2=rand(7)%2, tau=1+rand(5), [e1,h1]=split(H1),[e2,h2]=split(H2);
    const E=e1+e2, B=16, D=two(B-1);
    let num=0n;
    for(const a of weightList(H1,v1,b1))for(const b of weightList(H2,v2,b2))
      for(const j of digits(h1,tau))for(const k of digits(h2,tau)){
        const shift=tau+E-j-k;if(shift>0)num+=a*b*two(B-1-shift);
      }
    check(mod(num,D)===(v1===b1&&v2===b2?two(B-1-tau):0n),"explicit signed witnesses");brute++;
  }
  return {cases,traces,wrong,gapChecks,coeffChecks,tailCases,nontrivialOdd,wrongUnnormalized,brute};
}
console.log(testAdaptiveWPP());
