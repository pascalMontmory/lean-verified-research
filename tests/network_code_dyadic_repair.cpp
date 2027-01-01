// SPDX-License-Identifier: Apache-2.0
// Exact finite certificate, 2027-01-02. C++17; no floating point or RNG.
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <map>
#include <set>
#include <utility>
#include <vector>
#include <algorithm>
using U = uint32_t;
using Edge = std::pair<int,int>; // (source, step), including wrap demands
using Pair = std::array<int,2>;  // literal sheet values
const int N=15; const std::array<int,3> steps={1,4,6};
std::vector<Edge> E,W,C;
int mul(int a,int b){int p=0;while(b){if(b&1)p^=a;a<<=1;if(a&4)a^=7;b>>=1;}return p;}
int ell(int v){return ((v+N)%N)/5;}
std::array<int,3> local(int v,int a,int b,int c){
    const int inv[4]={0,1,3,2};int s=mul(a^b,inv[ell(v-1)^ell(v-6)]);
    return {c^mul(ell(v+1)^ell(v-4),s),a^mul(ell(v+4)^ell(v-1),s),c^mul(ell(v+6)^ell(v-4),s)};
}
std::array<Pair,11> simulate(int input, int twist){
    std::map<Edge,Pair> live,out;
    for(int j=0;j<11;j++)live[W[j]]={j==input,0};
    for(int v=0;v<N;v++){
        std::array<Pair,3> in;
        int t=0;for(int d:{1,6,4}){Edge e={(v-d+N)%N,d};assert(live.count(e));in[t++]=live.at(e);live.erase(e);}
        auto p=local(v,in[0][0],in[1][0],in[2][0]);
        auto q=local(v,in[0][1],in[1][1],in[2][1]);
        for(int i=0;i<3;i++){Edge e={v,steps[i]};Pair z={p[i],q[i]};if(twist>=0&&e==C[twist])std::swap(z[0],z[1]);
            (v+steps[i]<N?live:out)[e]=z;}
    }
    assert(live.empty());std::array<Pair,11> result;for(int j=0;j<11;j++)result[j]=out.at(W[j]);return result;
}
struct Leaf{U mask,value,chi;};
const std::vector<Leaf> leaves={
    {271, 0, 862463}, {271, 8, 707535}, {1287, 256, 94262}, {1287, 1280, 700410},
    {263, 4, 212891}, {263, 260, 1007562}, {295, 2, 31286}, {295, 258, 366575},
    {39, 6, 366575}, {355, 34, 388333}, {355, 290, 366575}, {355, 98, 707535},
    {355, 354, 700410}, {271, 1, 997144}, {271, 257, 700410}, {271, 5, 654210},
    {271, 261, 620891}, {283, 9, 31286}, {283, 265, 620891}, {283, 25, 65202},
    {283, 281, 700410}, {263, 3, 956684}, {263, 259, 997589}, {271, 7, 46742},
    {271, 263, 2063}, {15, 15, 620891}
};
int high(U x){assert(x);return 31-__builtin_clz(x);}
U tab[11][11][4][2];
int main(){
    for(int v=0;v<N;v++)for(int d:steps){if(v+d<N){E.emplace_back(v,d);if(d!=1)C.emplace_back(v,d);}else W.emplace_back(v,d);}
    assert(E.size()==34&&W.size()==11&&C.size()==20);
    // D_e from the literal two-sheet causal circuit, not from dual-number algebra.
    for(int j=0;j<11;j++){
        auto z=simulate(j,-1);for(int i=0;i<11;i++)assert(z[i][0]==(i==j)&&z[i][1]==0);
        for(int e=0;e<20;e++){auto zz=simulate(j,e);for(int i=0;i<11;i++){
            assert((zz[i][0]^zz[i][1])==(i==j));int d=zz[i][1];
            for(int a=1;a<4;a++)for(int b=0;b<2;b++)tab[i][j][a][b]|=U((mul(d,a)>>b)&1)<<e;
        }}
    }
    // The leaves partition ALL 11-bit endpoint frequencies. No untested leaf.
    int depth=0;std::vector<U> targets;U allowed_swaps=0;
    for(auto l:leaves){assert(!(l.value&~l.mask));assert(l.chi<(1u<<20));depth=std::max(depth,__builtin_popcount(l.mask));allowed_swaps|=l.mask;targets.push_back(l.chi);}
    std::sort(targets.begin(),targets.end());targets.erase(std::unique(targets.begin(),targets.end()),targets.end());
    for(U y=0;y<2048;y++){int n=0;for(auto l:leaves)n+=(y&l.mask)==l.value;assert(n==1);}
    assert(depth==5&&leaves.size()==26);
    // For each augmentation a, enumerate the image of the dual of the response
    // map only at the selected chi's. Split elimination into chi and lambda.
    // Multiplying nonzero a by F4* does not change this binary dual image.
    std::vector<std::array<uint8_t,2048>> hit(targets.size());
    uint64_t inputs=0;
    for(U word=0;word<(1u<<22);word++){
        int a[11],first=0;U w=word;for(int i=0;i<11;i++){a[i]=w&3;w>>=2;if(!first&&a[i])first=a[i];}
        if(word&&first!=1)continue;
        inputs++;
        U base[20]={},lamb[20]={},nullbase[11]={};
        auto add=[&](U x,U y){while(x){int k=high(x);if(base[k]){x^=base[k];y^=lamb[k];}else{base[k]=x;lamb[k]=y;return;}}
            while(y){int k=high(y);if(nullbase[k])y^=nullbase[k];else{nullbase[k]=y;return;}}};
        for(int i=0;i<11;i++){
            U u=0,v=0;for(int j=0;j<11;j++){u^=tab[i][j][a[j]][0];v^=tab[i][j][a[j]][1];}
            add(u,U(a[i]&1)<<i);add(v,U((a[i]>>1)&1)<<i);
        }
        for(size_t t=0;t<targets.size();t++){
            U x=targets[t],y=0;while(x){int k=high(x);if(!base[k])break;x^=base[k];y^=lamb[k];}if(x)continue;
            U V[2048];int len=1;V[0]=y;for(int k=0;k<11;k++)if(nullbase[k]){for(int j=0;j<len;j++)V[len+j]=V[j]^nullbase[k];len*=2;}
            for(int j=0;j<len;j++)hit[t][V[j]]=1;
        }
    }
    assert(inputs==1398102);
    for(auto l:leaves){size_t t=std::lower_bound(targets.begin(),targets.end(),l.chi)-targets.begin();
        assert(t<targets.size()&&targets[t]==l.chi);for(U y=0;y<2048;y++)if((y&l.mask)==l.value)assert(!hit[t][y]);}
    // Independently check the exact numerator at x=0 using only leaf masks.
    for(U y=0;y<2048;y++){int coeff=0;for(auto l:leaves)if(!(y&~l.mask)){
        int s=__builtin_parity(y&l.value)?-1:1;coeff+=s*(1<<(depth-__builtin_popcount(l.mask)));}
        assert(coeff==(y==0?32:0));}
    // Common physical support: both lift options on off-tree arcs; endpoint
    // exchange at its destination costs 4 bits per swapped F4 demand.
    std::set<Edge> support;int deg[30]={};
    for(auto e:E)for(int s=0;s<2;s++)for(int t=0;t<(e.second==1?1:2);t++)support.emplace(2*e.first+s,2*(e.first+e.second)+(s^t));
    for(int i=0;i<11;i++)if(allowed_swaps>>i&1)support.emplace(2*W[i].first,2*W[i].first+1);
    for(auto e:support){deg[e.first]++;deg[e.second]++;}
    int max_swap_energy=0;for(auto l:leaves){int counts[15]={};for(int i=0;i<11;i++)if(l.mask>>i&1)counts[W[i].first]++;
        int energy=0;for(int x:counts)energy+=16*x*x;max_swap_energy=std::max(max_swap_energy,energy);}
    uint64_t terms=uint64_t(leaves.size())*(1u<<depth)*((1u<<20)-1);
    assert(terms==872414400&&support.size()==114&&*std::max_element(deg,deg+30)==10&&max_swap_energy==112);
    printf("augmentations: %llu normalized, all %u covered\n",(unsigned long long)inputs,1u<<22);
    printf("leaves: %zu, distinct chi: %zu, endpoint frequencies: 2048, missing pairs verified\n",leaves.size(),targets.size());
    printf("dyadic exponent: %d; signed terms: %llu; common support: %zu edges, maximum degree %d\n",depth,(unsigned long long)terms,support.size(),*std::max_element(deg,deg+30));
    printf("energy (active lift + paid swaps): %d + %d = %d\n",68*4,max_swap_energy,68*4+max_swap_energy);
    puts("all assertions passed");
}
