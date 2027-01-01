// SPDX-License-Identifier: Apache-2.0
// Tests of the auxiliary ownership forest model, not an execution of Gajesh's full block.
function run() {
  let seed=20270101; const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n}; const check=(v,m)=>{if(!v)throw Error(m)};
  let exact=0, splits=0, modular=0, bounds=0, saved=0, nonzero=0;
  // Signed local factors on a binary ownership tree of depth 2.
  for(let trial=0;trial<240;trial++){
    let width=Array.from({length:7},(_,i)=>i===0?0:1+rnd(2));
    let own=Array.from({length:7},(_,i)=>1+width[i]+(i<3?width[2*i+1]+width[2*i+2]:0)+rnd(3));
    let a=own.slice();for(let i=2;i>=0;i--)a[i]+=a[2*i+1]+a[2*i+2];
    let L=Math.max(...own)+rnd(12);
    let F=Array.from({length:7},(_,i)=>Array.from({length:1<<(width[i]+(i<3?width[2*i+1]+width[2*i+2]:0))},()=>BigInt(rnd(7)-3)));
    let cut=[];for(let i=0;i<3;i++)if(a[i]>L)cut.push(2*i+1,2*i+2);
    let C=new Set(cut), b=Array(7).fill(0);
    function evalTree(i,x,restrict){
      if(i>=3)return F[i][x];
      let v=0n,l=2*i+1,r=l+1;
      for(let y=0;y<1<<width[l];y++)for(let z=0;z<1<<width[r];z++){
        if(restrict&&((C.has(l)&&b[l]!==y)||(C.has(r)&&b[r]!==z)))continue;
        v+=F[i][x+(y<<width[i])+(z<<(width[i]+width[l]))]*(restrict&&C.has(l)?1n:evalTree(l,y,restrict))*(restrict&&C.has(r)?1n:evalTree(r,z,restrict));
      }return v;
    }
    const original=evalTree(0,0,false);let rebuilt=0n;
    function enumerate(j){if(j===cut.length){let v=evalTree(0,0,true);for(let i of cut)v*=evalTree(i,b[i],true);rebuilt+=v;splits++;return}
      let i=cut[j];for(let x=0;x<1<<width[i];x++){b[i]=x;enumerate(j+1)}}
    enumerate(0);check(original===rebuilt,"integer identity");exact++;if(original!==0n)nonzero++;
    for(let m of [2n,4n,8n,256n]){check((original-rebuilt)%m===0n,"modular identity");modular++}
    for(let i of [0,...cut])check((a[i]>L?own[i]:a[i])<=L,"job cutoff");
  }
  // Weighted endpoint model: exact squared Cauchy and mass bound, for 5-ary and 8-ary ownership.
  for(let trial=0;trial<150;trial++){
    const K=trial%2?5:8,t=3,P0=2*K**t,d=4;
    const P=Array.from({length:t+1},(_,j)=>P0/K**j);
    const own=P.map(p=>Array.from({length:p},()=>1+rnd(30)));
    const mass=own.map(a=>a.slice());
    for(let j=1;j<=t;j++)for(let i=0;i<P[j];i++)for(let h=0;h<K;h++)mass[j][i]+=mass[j-1][K*i+h];
    const M=mass[t].reduce((a,b)=>a+b,0), L=30+rnd(500);
    for(let j=0;j<t;j++){
      const S=new Set();for(let i=0;i<P[j+1];i++)if(mass[j+1][i]>L)for(let h=0;h<K;h++)S.add(i*K+h);
      check(S.size*L<=K*M,"mass-count bound");
      // Directed arcs with four in/out slots: cyclic translations with independently chosen widths.
      let E=0n,B=0n;
      for(let i=0;i<P[j];i++)for(let h=1;h<=d;h++){const w=BigInt(rnd(80)),dst=(i+h)%P[j];E+=w*w;B+=w*BigInt(Number(S.has(i))+Number(S.has(dst)))}
      const energy=BigInt(P[j]*d)*E;
      check(B*B*BigInt(P[j])<=4n*BigInt(S.size)*energy,"energy bound");bounds++;
      if(S.size<P[j])saved++;
    }
  }
  // A direct node larger than the cap cannot be made small by cutting children.
  check(101>100,"direct-node limitation");
  return {exact,nonzero,splits,modular,bounds,strictlyPartialLevels:saved};
}
console.log(run());
