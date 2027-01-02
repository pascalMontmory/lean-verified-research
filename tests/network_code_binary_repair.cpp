// SPDX-License-Identifier: Apache-2.0
// Exact certificate of a binary tensor identity, 2027-01-02. C++17.
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <map>
#include <utility>
#include <vector>
using U=uint32_t;
using Edge=std::pair<int,int>;
using Pair=std::array<int,2>;
const int N=15; const std::array<int,3> steps={1,4,6};
const U XM=(1u<<20)-1,YM=(1u<<11)-1;
std::vector<Edge> W,C;
int mul(int a,int b){int p=0;while(b){if(b&1)p^=a;a<<=1;if(a&4)a^=7;b>>=1;}return p;}
int ell(int v){return ((v+N)%N)/5;}
std::array<int,3> local(int v,int a,int b,int c){
    const int inv[4]={0,1,3,2};int s=mul(a^b,inv[ell(v-1)^ell(v-6)]);
    return {c^mul(ell(v+1)^ell(v-4),s),a^mul(ell(v+4)^ell(v-1),s),c^mul(ell(v+6)^ell(v-4),s)};
}
std::array<Pair,11> simulate(const std::array<int,11>&a,U x){
    std::map<Edge,Pair> live,out;for(int j=0;j<11;j++)live[W[j]]={a[j],0};
    for(int v=0;v<N;v++){
        std::array<Pair,3> in;int t=0;
        for(int d:{1,6,4}){Edge e={(v-d+N)%N,d};assert(live.count(e));in[t++]=live.at(e);live.erase(e);}
        auto p=local(v,in[0][0],in[1][0],in[2][0]);auto q=local(v,in[0][1],in[1][1],in[2][1]);
        for(int i=0;i<3;i++){Edge e={v,steps[i]};Pair z={p[i],q[i]};
            for(int j=0;j<20;j++)if(e==C[j]&&(x>>j&1))std::swap(z[0],z[1]);
            (v+steps[i]<N?live:out)[e]=z;}
    }
    assert(live.empty());std::array<Pair,11> z;for(int i=0;i<11;i++)z[i]=out.at(W[i]);return z;
}
int high(U x){assert(x);return 31-__builtin_clz(x);}
std::vector<U> kernel(const std::vector<U>&rows){
    U b[31]={};for(U z:rows)while(z){int k=high(z);if(b[k])z^=b[k];else{b[k]=z;break;}}
    std::vector<U>K;for(int j=0;j<31;j++)if(!b[j]){U z=1u<<j;
        for(int k=0;k<31;k++)if(b[k]&&__builtin_parity(b[k]&z))z^=1u<<k;
        for(U r:rows)assert(!__builtin_parity(r&z));
        K.push_back(z);}return K;
}
// Terms are x-monomial times product of (1+y_i) on the indicated mask.
std::vector<Edge> terms;
int coeff(U z){U x=z&XM,y=z>>20;int f=0;for(auto [m,n]:terms)f^=((x&U(m))==U(m)&&!(y&U(n)));return f;}
int minor11(const std::vector<U>&K,U mask){
    U b[31]={};int r=0;for(U z:K){z&=mask;while(z){int k=high(z);if(b[k])z^=b[k];else{b[k]=z;r++;break;}}}return r==11;
}
std::vector<U> span(const std::vector<U>&K){std::vector<U>Z={0};for(U h:K){size_t n=Z.size();for(size_t i=0;i<n;i++)Z.push_back(Z[i]^h);}return Z;}
int fiber(const std::vector<U>&Z,U shift){int s=0;for(U z:Z)s^=coeff(z^shift);return s;}
U tab[11][11][4][2];
std::vector<U> response_rows(const std::array<int,11>&a){
    std::vector<U>rows;for(int i=0;i<11;i++){
        U u=0,v=0;for(int j=0;j<11;j++){u^=tab[i][j][a[j]][0];v^=tab[i][j][a[j]][1];}
        rows.push_back(u^(U(a[i]&1)<<(20+i)));rows.push_back(v^(U((a[i]>>1)&1)<<(20+i)));}
    return rows;
}
// Independently verify the XOR contradiction for every possible degree-11
// coefficient polynomial with x-degree <= 1. No solver trusted here.
void first_order_obstruction(){
    const U core[]={102741,103701,103789,103801,103985,104341,107285,131089,131329,135169,
        191145,197041,197065,197233,197369,197449,198529,199705,199717,199729,203641,203785,
        204829,204929,205249,205633,205873,208345,208357,208369,208477,208501,210049,245797,
        246337,246649,248149,258049,259969,365909,413012,414932,415061,415508,416084,424084,
        431444,433153,476501,478357,478932,480341,480457,480581,480621,480633,486741,507901,
        507913,509953,514945,568117,633513,641365,644245,644469,644949,647509,720905,720925,
        721025,721345,726356,737329,764573,777265,777601,777793,779317,784385,857429,917060,
        1078953,1097725,1108649,1245200,1600169,1607529,1609385,1615529,1615989,1616105,
        1616489,1616525,1616549,1616561,1616681,1618601,2135373,2310141,2331989,2350077,
        2378061,2382177,2388321};
    int rhs=0,c[11][20]={};for(U w:core){std::array<int,11>a{};for(int i=0;i<11;i++){a[i]=w&3;w>>=2;}
        auto K=kernel(response_rows(a));assert(K.size()==11);rhs^=minor11(K,YM<<20);
        for(int i=0;i<11;i++)for(int e=0;e<20;e++)c[i][e]^=minor11(K,((YM^(1u<<i))<<20)|(1u<<e));}
    assert(rhs==1);for(auto& row:c)for(int z:row)assert(z==0);
    printf("first-order obstruction: %zu kernel constraints XOR to 0=1\n",sizeof(core)/sizeof(core[0]));
}
int main(){
    for(int v=0;v<N;v++)for(int d:steps)if(v+d>=N)W.emplace_back(v,d);else if(d!=1)C.emplace_back(v,d);
    assert(W.size()==11&&C.size()==20);
    terms.emplace_back(0,YM);terms.emplace_back(1u<<19,YM^(1u<<9));
    terms.emplace_back(1u<<0,YM^(1u<<10));terms.emplace_back(1u<<10,YM^(1u<<10));
    for(int i=0;i<11;i++){
        if(i!=9)terms.emplace_back((1u<<9)|(1u<<19),YM^(1u<<9)^(1u<<i));
        if(i!=10)terms.emplace_back((1u<<0)|(1u<<10),YM^(1u<<10)^(1u<<i));}
    assert(terms.size()==24);for(auto [m,n]:terms)assert(__builtin_popcount(m)+__builtin_popcount(n)==11);
    for(U y=0;y<=YM;y++)assert(coeff(y<<20)==(y==0));
    for(int j=0;j<11;j++){
        std::array<int,11>a{};a[j]=1;auto z=simulate(a,0);
        for(int i=0;i<11;i++)assert(z[i][0]==(i==j)&&z[i][1]==0);
        for(int e=0;e<20;e++){auto zz=simulate(a,1u<<e);for(int i=0;i<11;i++){
            assert((zz[i][0]^zz[i][1])==(i==j));int d=zz[i][1];
            for(int a=1;a<4;a++)for(int b=0;b<2;b++)tab[i][j][a][b]|=U((mul(d,a)>>b)&1)<<e;}}}
    first_order_obstruction();
    uint64_t count=0,hist[32]={};int direct=0;
    for(U word=0;word<(1u<<22);word++){
        std::array<int,11>a{};int first=0;U w=word;
        for(int i=0;i<11;i++){a[i]=w&3;w>>=2;if(!first&&a[i])first=a[i];}
        if(word&&first!=1)continue;
        count++;
        auto K=kernel(response_rows(a));hist[K.size()]++;assert(K.size()>=10);
        if(K.size()==11){int p=0;for(auto [m,n]:terms)p^=minor11(K,U(m)|(U(n)<<20));assert(!p);
            if(direct<64){auto Z=span(K);for(U shift:{0u,1u,1u<<20,1u<<30})assert(!fiber(Z,shift));direct++;}}
        if(K.size()==10){assert(word==3145725);auto Z=span(K);assert(!fiber(Z,0));
            for(int i=0;i<31;i++)assert(!fiber(Z,1u<<i));
            // Independently compare causal simulation with the derived response on the whole exceptional kernel.
            for(U z:Z){auto b=simulate(a,z&XM);for(int i=0;i<11;i++){
                assert((b[i][0]^b[i][1])==a[i]);assert((b[i][1]^((z>>(20+i)&1)?a[i]:0))==0);}}}
    }
    assert(count==1398102&&hist[10]==1&&hist[11]==155694&&direct==64);
    uint64_t total=0;int patterns=0,maxsw=0;const int key[4]={0,9,10,19};
    for(U k=0;k<16;k++){U x=0;for(int j=0;j<4;j++)if(k>>j&1)x|=1u<<key[j];
        for(U y=0;y<=YM;y++)if(coeff(x|(y<<20))){patterns++;assert(__builtin_popcount(y)<=2);
            int c[15]={};for(int i=0;i<11;i++)if(y>>i&1)c[W[i].first]++;int e=0;for(int n:c)e+=16*n*n;if(e>maxsw)maxsw=e;}}
    total=uint64_t(patterns)*(1u<<16)-1;
    assert(patterns==156&&total==10223615&&maxsw==64);
    printf("augmentations %llu; kernel dimensions 10: %llu, 11: %llu, >=12: %llu\n",(unsigned long long)count,(unsigned long long)hist[10],(unsigned long long)hist[11],(unsigned long long)(count-hist[10]-hist[11]));
    printf("exact minors: %llu; direct fibers: %d+32; exceptional causal transfers: 1024\n",(unsigned long long)(24*hist[11]),4*direct);
    printf("patterns: %d; terms: %llu; active energy <= %d\n",patterns,(unsigned long long)total,272+maxsw);puts("all assertions passed");
}
