// SPDX-License-Identifier: Apache-2.0
// Projective boundary filters: exact finite checks, not a Lean proof.
#define main previous_certificate_main
#include "network_code_binary_repair.cpp"
#undef main
#include <algorithm>
using V=std::vector<int>;
int pivot(const V& l){for(int i=0;i<int(l.size());++i)if(l[i])return i;assert(false);return -1;}
V unpack(U x,int r){V a(r);for(int& z:a){z=x&3;x>>=2;}return a;}
V add(V a,const V& b){for(size_t i=0;i<a.size();++i)a[i]^=b[i];return a;}
V transform(const V& l,const V& a){int p=pivot(l);V b={a[p]};for(int j=0;j<int(a.size());++j)if(j!=p)b.push_back(a[j]^mul(l[j],a[p]));return b;}
V inverse(const V& l,const V& b){int p=pivot(l),k=1;V a(l.size());a[p]=b[0];for(int j=0;j<int(a.size());++j)if(j!=p)a[j]=b[k++]^mul(l[j],b[0]);return a;}
bool accepted(const V& l,const V& a,const V& b){auto u=transform(l,a),v=transform(l,b);return std::equal(u.begin()+1,u.end(),v.begin()+1);}
std::vector<V> lines(int r){std::vector<V>L;for(U w=1;w<(1u<<(2*r));++w){auto l=unpack(w,r);if(l[pivot(l)]==1)L.push_back(l);}return L;}
void boundary(int r){auto L=lines(r);U n=1u<<(2*r);assert(L.size()==(n-1)/3);uint64_t checks=0;
 for(U u=0;u<n;++u)for(U v=0;v<n;++v){auto a=unpack(u,r),b=unpack(v,r);int count=0;
  for(const auto& l:L){auto x=transform(l,a),y=transform(l,b);assert(inverse(l,x)==a&&inverse(l,y)==b);assert(transform(l,add(a,b))==add(x,y));if(accepted(l,a,b)){++count;for(int j=1;j<r;++j)assert(x[j]==y[j]);}++checks;}
  assert(count==(u==v?int(L.size()):1));assert(count%2==1);
 }printf("r=%d: %zu lines, %llu pair/line checks\n",r,L.size(),(unsigned long long)checks);
}
void initialize(){for(int v=0;v<N;++v)for(int d:steps)if(v+d>=N)W.emplace_back(v,d);else if(d!=1)C.emplace_back(v,d);
 terms={{0,YM},{1u<<19,YM^(1u<<9)},{1u<<0,YM^(1u<<10)},{1u<<10,YM^(1u<<10)}};
 for(int i=0;i<11;++i){if(i!=9)terms.emplace_back((1u<<9)|(1u<<19),YM^(1u<<9)^(1u<<i));if(i!=10)terms.emplace_back((1u<<0)|(1u<<10),YM^(1u<<10)^(1u<<i));}}
void mixed(const std::array<int,11>& A,const std::array<int,11>& B){std::array<int,11>a{};auto L=lines(2);int zero=0;
 for(int i=0;i<11;++i){V u={A[i],B[i]};V l=L[0];if(A[i]||B[i]){int d=u[pivot(u)];const int inv[4]={0,1,3,2};for(int& z:u)z=mul(z,inv[d]);l=u;}else ++zero;
  auto w=transform(l,{A[i],B[i]});assert(w[1]==0);a[i]=w[0];
 }
 std::array<U,20>D{};for(int j=0;j<20;++j){auto w=simulate(a,1u<<j);for(int i=0;i<11;++i){assert((w[i][0]^w[i][1])==a[i]);D[j]|=U(w[i][1])<<(2*i);}}
 std::vector<std::vector<U>> ys(16);const int key[]={0,9,10,19};int pats=0;
 for(U k=0;k<16;++k){U x=0;for(int j=0;j<4;++j)if(k>>j&1)x|=1u<<key[j];for(U y=0;y<=YM;++y)if(coeff(x|(y<<20))){U t=0;for(int i=0;i<11;++i)if(y>>i&1)t|=U(a[i])<<(2*i);ys[k].push_back(t);++pats;}}
 assert(pats==156);std::vector<unsigned char>P(1u<<22);U d=0;uint64_t count=0;
 for(U i=1;i<=XM;++i){d^=D[__builtin_ctz(i)];U x=i^(i>>1),k=0;for(int j=0;j<4;++j)k|=((x>>key[j])&1)<<j;for(U t:ys[k]){P[d^t]^=1;++count;}}
 assert(count==10223615&&P[0]==1);for(U i=1;i<P.size();++i)assert(P[i]==0);
 printf("mixed input: %d zero demands, %llu connected terms; all %zu response parities exact\n",zero,(unsigned long long)count,P.size());}
int main(){boundary(2);boundary(3);initialize();mixed({1,0,0,0,0,0,0,0,3,0,0},{1,0,0,0,0,0,0,1,0,0,0});mixed({1,2,3,0,1,2,3,0,1,2,3},{3,0,1,2,3,0,1,2,3,0,1});puts("all projective checks passed");}
