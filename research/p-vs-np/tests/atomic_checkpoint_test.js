function run(){
  function assert(x){if(!x)throw Error("assertion failed")}
  const words=n=>Array.from({length:2**n},(_,i)=>n===0?"":i.toString(2).padStart(n,"0"));
  const templates=[{code:"0",len:1},{code:"10",len:0},{code:"11",len:2}];
  function weight(i,p){return i===0?(p==="0"?-1:1):i===1?-1: p==="00"?0:p==="11"?-1:1}
  function direct(s,c,p,r,ts){
    if(s!==c)return 0;
    let val=0,paths=0;
    function rec(k,word,off,w){
      if(k===r){if(word===s&&off===p.length){val+=w;paths++}return}
      for(let i=0;i<ts.length;i++){let t=ts[i];if(off+t.len<=p.length && s.startsWith(word+t.code))rec(k+1,word+t.code,off+t.len,w*weight(i,p.slice(off,off+t.len)))}
    }
    rec(0,"",0,1);assert(paths<=1);return [val,paths];
  }
  function chunk(s,c,p,r,ts,a,b){
    if(a[0]>b[0]||a[1]>b[1])return [0,false];
    s=s.slice(a[0],b[0]);c=c.slice(a[0],b[0]);p=p.slice(a[1],b[1]);
    if(s!==c)return [0,false];
    let x=0,y=0,w=1;
    for(let k=0;k<r;k++){
      let i=ts.findIndex(t=>s.startsWith(t.code,x));
      if(i<0)return [0,false];
      let t=ts[i];if(y+t.len>p.length)return [0,false];
      w*=weight(i,p.slice(y,y+t.len));x+=t.code.length;y+=t.len;
    }
    return x===s.length&&y===p.length?[w,true]:[0,false];
  }
  let inputs=0,guesses=0,valid=0,zero=0,badCopy=0;
  function check(s,c,p,r,ts){
    let d=direct(s,c,p,r,ts);if(d===0)d=[0,0];
    let sum=0,count=0;
    for(let a=0;a<=s.length;a++)for(let b=0;b<=p.length;b++){
      let x=chunk(s,c,p,1,ts,[0,0],[a,b]),y=chunk(s,c,p,r-1,ts,[a,b],[s.length,p.length]);
      guesses++;if(x[1]&&y[1]){sum+=x[0]*y[0];count++}
    }
    assert(sum===d[0]&&count===d[1]);
    for(let m of [2,4,8,256])assert((sum-d[0])%m===0);
    inputs++;valid+=count;if(count&&sum===0)zero++;if(s!==c)badCopy++;
  }
  for(let r=1;r<=3;r++)for(let l=0;l<=5;l++)for(let s of words(l))for(let q=0;q<=3;q++)for(let p of words(q)){
    check(s,s,p,r,templates);if(l)check(s,(s[0]==="0"?"1":"0")+s.slice(1),p,r,templates);
  }
  for(let r=1;r<=4;r++)for(let p of words(r))check("","",p,r,[{code:"",len:1}]);
  // Explicit cancellation if checkpoint states are not linked: the two chunks
  // can each accept a different copy of the midpoint. Here code 0 and payload
  // length 1 must be consumed exactly once per leaf.
  assert(chunk("00","00","01",1,templates,[0,0],[1,1])[1]);
  assert(chunk("00","00","01",1,templates,[1,1],[2,2])[1]);
  assert(!chunk("00","00","01",1,templates,[0,0],[1,0])[1]);
  // An unlinked midpoint can count an assignment with trailing data twice:
  // first chunk consumes [0,1), second begins at [2,3), skipping a bit.
  assert(chunk("000","000","010",1,templates,[0,0],[1,1])[1]);
  assert(chunk("000","000","010",1,templates,[2,2],[3,3])[1]);
  assert(direct("000","000","010",2,templates)[1]===0);
  console.log({inputs,guesses,valid,zero,badCopy,modular:4*inputs});
}
run();
