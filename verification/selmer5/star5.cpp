// Field and marked-line summation, compiled for q in {353, 599, 617}.
// All digits canonical. Degree <=5 and p<=617, so contraction before
// reduction is bounded by 5*616^2 and fits a signed 32-bit integer.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <memory>
#ifdef NDEBUG
#error "This checker requires assertions"
#endif
#include <iostream>
#include "enumerate.hpp"
#include "chord.hpp"

template<int P,int D>
struct Field {
    int a[D]{};
    inline static int neg[D], inv[P], frob[D][D];
    Field(int i=0){ a[0]=i; }
    friend bool operator==(Field x,Field y){
        for(int i=0;i<D;i++) if(x.a[i]!=y.a[i]) return false;
        return true;
    }
    friend bool operator!=(Field x,Field y){return !(x==y);}
    explicit operator bool()const{return *this!=Field();}
    friend Field operator+(Field x,Field y){
        for(int i=0;i<D;i++){
            int v=x.a[i]+y.a[i]; x.a[i]=v>=P?v-P:v;
        }
        return x;
    }
    friend Field operator-(Field x,Field y){
        for(int i=0;i<D;i++){
            int v=x.a[i]-y.a[i]; x.a[i]=v<0?v+P:v;
        }
        return x;
    }
    Field operator-()const{return Field()-*this;}
    friend Field operator*(Field x,Field y){
        int t[2*D-1]{};
        for(int i=0;i<D;i++) for(int j=0;j<D;j++) t[i+j]+=x.a[i]*y.a[j];
        for(int k=2*D-2;k>=D;k--){
            int c=t[k]%P;
            for(int j=0;j<D;j++) t[k-D+j]+=c*neg[j];
        }
        for(int i=0;i<D;i++) x.a[i]=t[i]%P;
        return x;
    }
    Field sigma()const{
        Field r;
        for(int i=0;i<D;i++){
            int t=0;
            for(int j=0;j<D;j++) t+=a[j]*frob[j][i];
            r.a[i]=t%P;
        }
        return r;
    }
    int base()const{
        for(int i=1;i<D;i++) assert(!a[i]);
        return a[0];
    }
    friend Field operator/(Field x,Field y){
        Field z=y.sigma(), product=z;
        for(int i=2;i<D;i++){
            z=z.sigma();
            product=product*z;
        }
        int norm=(product*y).base();
        assert(norm);
        for(int& v:product.a) v=v*inv[norm]%P;
        return x*product;
    }
};

template<int P,int D> void run(){
    using F=Field<P,D>;
    static_assert(sizeof(F)==4*D && alignof(F)==4 && D>=2 && D<=5 && P<=971);
    auto read=[](){int x=-1; std::cin>>x; assert(0<=x && x<P); return x;};
    for(int& v:F::neg) v=read();
    for(auto& row:F::frob) for(int& v:row) v=read();
    F::inv[1]=1;
    for(int i=2;i<P;i++) F::inv[i]=P-(P/i)*F::inv[P%i]%P;
    int T[5][5][5];
    for(auto& m:T) for(auto& r:m) for(int& v:r) v=read();
    F ax=read(), bx=read(), ay=read(), a4=read(), a6=read();
    F forms[6][6][5][5];
    for(int i=0;i<6;i++) for(int j=i+1;j<6;j++)
        for(auto& row:forms[i][j]) for(auto& x:row) for(int& v:x.a) v=read();
    // All ten pivot charts pack into 10*P^6 < 2^64.
    constexpr int capacity = 2*P*P;
    auto keys=std::make_unique<std::uint64_t[]>(capacity);
    int count=0;
    Point<F> sum[5];
    enumerate<P>(T,[&](const int* a,const int* b){
        int i=0,j=0;
        while(i<5 && !a[i]) ++i;
        while(j<5 && !b[j]) ++j;
        assert(i<j && j<5 && a[i]==1 && b[j]==1 && a[j]==0);
        std::uint64_t key=i*(9-i)/2+j-i-1;
        for(int k=0;k<5;k++) if(k!=i && k!=j){
            assert(a[k]>=0 && a[k]<P && b[k]>=0 && b[k]<P);
            key=(key*P+a[k])*P+b[k];
        }
        assert(count<capacity);
        keys[count++]=key;
        // Four projective evaluations independently certify the binary cubic.
        for(int z=0;z<4;z++){
            int u[5];
            for(int k=0;k<5;k++) u[k]=(a[k]+z*b[k])%P;
            long long value=0;
            for(int k=0;k<5;k++) for(int l=0;l<5;l++) for(int r=0;r<5;r++)
                value+=1LL*T[k][l][r]*u[k]*u[l]*u[r];
            assert(value%P==0);
        }
        for(int i=0;i<5;i++){
            auto pt=edge_value(a,b,forms,i,5,ax,bx,ay,a4);
            assert(pt.infinity || pt.y*pt.y==(pt.x*pt.x+a4)*pt.x+a6);
            sum[i]=add(sum[i],pt,a4);
        }
    });
    std::sort(keys.get(),keys.get()+count);
    for(int k=1;k<count;k++) assert(keys[k-1]!=keys[k]);
    std::cout<<count;
    for(auto pt:sum){
        if(pt.infinity) std::cout<<" -1 -1";
        else std::cout<<" "<<pt.x.base()<<" "<<pt.y.base();
    }
    std::cout<<"\n";
}

int main(){
    int p,d;
    std::cin>>p>>d;
    #define TRY(P,D) if(p==P && d==D){run<P,D>();return 0;}
    TRY(353,2) TRY(353,3) TRY(353,5)
    TRY(599,2) TRY(599,3) TRY(599,5)
    TRY(617,2) TRY(617,3) TRY(617,5)
    return 1;
}
