// Build with g++ -O3 -std=c++17 test_enumerate.cpp -o /tmp/test_enumerate
// Default test exhausts all RREFs at 5 and 7. With a prime argument,
// read 125 tensor entries on stdin. Output RREF rows for 5 and 7,
// or just their count for the large test.
#include "enumerate.hpp"
#include <array>
#include <cstdio>
#include <cstdlib>
#include <new>

static unsigned allocations;
void *operator new(std::size_t n) {
    ++allocations;
    if (void *r=std::malloc(n ? n : 1)) return r;
    throw std::bad_alloc();
}
void operator delete(void *r) noexcept { std::free(r); }
void operator delete(void *r, std::size_t) noexcept { std::free(r); }

using Tensor=int[5][5][5];
static unsigned long long encode(const int *a,const int *b,int p) {
    unsigned long long n=0;
    for (int i=0;i<5;++i) n=n*p+a[i];
    for (int i=0;i<5;++i) n=n*p+b[i];
    return n;
}
template<int p> static void check(const Tensor& T) {
    // Index the whole set of RREFs by pivot pair and at most six digits.
    static bool seen[5][5][p*p*p*p*p*p];
    auto mark=[](const int *a,const int *b,bool expected) {
        int i=0,j=0,n=0;
        while (i<5 && !a[i]) ++i;
        while (j<5 && !b[j]) ++j;
        if (i>=j || j>=5 || a[i]!=1 || b[j]!=1 || a[j]) std::abort();
        for (int k=0;k<5;++k) {
            if (a[k]<0 || a[k]>=p || b[k]<0 || b[k]>=p) std::abort();
            if (k>i && k!=j) n=n*p+a[k];
            if (k>j) n=n*p+b[k];
        }
        bool &flag=seen[i][j][n];
        if (flag!=expected) std::abort();
        flag=!flag;
    };
    auto zero=[&](const int *a,const int *b,int x,int y) {
        int v[5],s=0;
        for (int k=0;k<5;++k) v[k]=x*a[k]+y*b[k];
        for (int i=0;i<5;++i) for (int j=0;j<5;++j) for (int k=0;k<5;++k)
            s+=(T[i][j][k]%p)*v[i]*v[j]*v[k];
        return s%p==0;
    };
    for (int repeat=0;repeat<2;++repeat) {
        int count=0;
        unsigned before=allocations;
        enumerate<p>(T,[&](const int *a,const int *b) { mark(a,b,false); ++count; });
        if (before!=allocations) std::abort();
        for (int i=0;i<4;++i) for (int j=i+1;j<5;++j) {
            int len=1;
            for (int m=0;m<7-i-j;++m) len*=p;
            for (int z=0;z<len;++z) {
                int a[5]{},b[5]{},r=z;
                a[i]=b[j]=1;
                for (int k=i+1;k<5;++k) if (k!=j) { a[k]=r%p; r/=p; }
                for (int k=j+1;k<5;++k) { b[k]=r%p; r/=p; }
                if (zero(a,b,1,0) && zero(a,b,0,1) &&
                    zero(a,b,1,1) && zero(a,b,1,-1)) {
                    mark(a,b,true);
                    --count;
                }
            }
        }
        if (count) std::abort();
    }
}
static void suite() {
    for (int seed=0;seed<12;++seed) {
        Tensor T{};
        unsigned state=seed;
        for (int i=0;i<5;++i) for (int j=i;j<5;++j) for (int k=j;k<5;++k) {
            state=state*1664525u+1013904223u;
            int c=seed==0 ? 0 : seed==1 ? int(i==0 && k==0) :
                  seed==2 ? int(i==k) : seed==3 ? int(i==0 && j==1 && k==2) :
                  int(state%101)-50;
            T[i][j][k]=T[i][k][j]=T[j][i][k]=T[j][k][i]=T[k][i][j]=T[k][j][i]=c;
        }
        check<5>(T);
        check<7>(T);
    }
    std::puts("OK");
}
int main(int argc,char **argv) {
    if (argc==1) { suite(); return 0; }
    Tensor T;
    for (auto& a:T) for (auto& b:a) for (auto& c:b)
        if (std::scanf("%d",&c)!=1) return 1;
    int prime=std::atoi(argv[1]);
    auto print=[&](const int *a,const int *b) { std::printf("%llu\n",encode(a,b,prime)); };
    if (prime==5) enumerate<5>(T,print);
    else if (prime==7) enumerate<7>(T,print);
    else if (prime==971) {
        unsigned long long count=0;
        auto before=allocations;
        enumerate<971>(T,[&](const int*,const int*) { ++count; });
        if (before!=allocations) std::abort();
        std::printf("%llu\n",count);
    } else return 1;
}
