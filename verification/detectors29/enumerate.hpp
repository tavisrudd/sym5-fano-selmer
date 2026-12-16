#pragma once

// The input is symmetric, with C(x) = sum T_ijk x_i x_j x_k over F_p.
// Each callback receives two rows of the unique RREF, valid during the call.
// Use signed 64-bit accumulators for contractions (at most 125*(p-1)^4).
namespace fano_lines {
template<int p> constexpr bool prime() {
    for (int i = 2; i*i <= p; ++i) if (p%i == 0) return false;
    return p > 3;
}
template<int p> inline int reduce(long long n) {
    int r = int(n % p);
    return r < 0 ? r+p : r;
}

// Forward differences for a cubic (or a polynomial of smaller degree).
template<int p> struct Differences {
    int f, d1, d2, d3;
    Differences(int a, int b, int c = 0, int d = 0)
        : f(a), d1((b+c+d)%p), d2((2*c+6*d)%p), d3(6*d%p) {}
    static int add(int a, int b) { return a+b >= p ? a+b-p : a+b; }
    void step() { f=add(f,d1); d1=add(d1,d2); d2=add(d2,d3); }
};

struct Row { int x[5]{}; };
inline Row unit(int j) {
    Row v;
    v.x[j]=1;
    return v;
}
template<int p> inline void shift(Row& v, int c, const Row& w) {
    for (int k=0; k<5; ++k) v.x[k]=reduce<p>(v.x[k]+c*w.x[k]);
}

template<int p> struct Field {
    int T[5][5][5], root[p], inv[p];
    explicit Field(const int (&tensor)[5][5][5]) {
        for (int i=0; i<5; ++i) for (int j=0; j<5; ++j) for (int k=0; k<5; ++k)
            T[i][j][k]=reduce<p>(tensor[i][j][k]);
        for (int i=0; i<p; ++i) root[i]=-1;
        for (int i=0; i<p; ++i) root[i*i%p]=i;
        inv[0]=0;
        inv[1]=1;
        for (int i=2; i<p; ++i) inv[i]=p-(p/i)*inv[p%i]%p;
    }
    int tri(const Row& u, const Row& v, const Row& w) const {
        long long sum=0;
        for (int i=0; i<5; ++i) {
            long long s=0;
            for (int j=0; j<5; ++j) {
                int t=0;
                for (int k=0; k<5; ++k) t+=T[i][j][k]*w.x[k];
                s+=1LL*v.x[j]*t;
            }
            sum+=u.x[i]*s;
        }
        return reduce<p>(sum);
    }

    // b = v + x w + y t already satisfies T(a,a,b)=0.
    // Missing variables have zero direction and a singleton range.
    template<class Callback>
    void plane(const Row& a, Row v, Row w, const Row& t, int dim, Callback& cb) const {
        const int nx=dim>=2 ? p : 1;
        const int q=tri(a,t,t);
        if (!q) {
            // Linear in y, including the cases of no solutions or a full fibre.
            Differences<p> L(2*tri(a,v,t)%p,2*tri(a,w,t)%p);
            Differences<p> R(tri(a,v,v),2*tri(a,v,w)%p,tri(a,w,w));
            for (int x=0; x<nx; ++x, L.step(), R.step()) {
                if (!L.f && R.f) continue;
                int y0=L.f ? reduce<p>(-R.f*inv[L.f]) : 0;
                int count=L.f || !dim ? 1 : p;
                for (int y=y0; y<y0+count; ++y) {
                    Row b=v;
                    shift<p>(b,x,w);
                    shift<p>(b,y,t);
                    if (!tri(b,b,b)) cb(a.x,static_cast<const int*>(b.x));
                }
            }
            return;
        }
        // Complete the square by translating v,w along t. Now y^2=D(x).
        shift<p>(v,reduce<p>(-inv[q]*tri(a,v,t)),t);
        shift<p>(w,reduce<p>(-inv[q]*tri(a,w,t)),t);
        const int d0=reduce<p>(-inv[q]*tri(a,v,v));
        const int d1=reduce<p>(-2*inv[q]*tri(a,v,w));
        const int d2=reduce<p>(-inv[q]*tri(a,w,w));
        Differences<p> D(d0,d1,d2);
        // For u=v+xw, C(b) = C(u)+3D*T(u,t,t) + y*(3T(u,u,t)+D*C(t)).
        const int e=tri(v,t,t), f=tri(w,t,t), g=tri(t,t,t);
        Differences<p> A((tri(v,v,v)+3*d0*e)%p,
                         3*(tri(v,v,w)+d1*e+d0*f)%p,
                         3*(tri(v,w,w)+d2*e+d1*f)%p,
                         (tri(w,w,w)+3*d2*f)%p);
        Differences<p> B((3*tri(v,v,t)+d0*g)%p,
                         (6*tri(v,w,t)+d1*g)%p,
                         (3*tri(w,w,t)+d2*g)%p);
        for (int x=0; x<nx; ++x, D.step(), A.step(), B.step()) {
            // The norm is a necessary filter only. Check both roots exactly.
            if ((A.f*A.f-1LL*D.f*B.f*B.f)%p) continue;
            int r=root[D.f];
            if (r<0) continue;
            for (int s=0; s<(r ? 2 : 1); ++s) {
                int y=s ? p-r : r;
                if ((A.f+y*B.f)%p) continue;
                Row b=v;
                shift<p>(b,x,w);
                shift<p>(b,y,t);
                cb(a.x,static_cast<const int*>(b.x));
            }
        }
    }

    template<class Callback>
    void second(const Row& a, int j, Callback& cb) const {
        int G[5], pivot=-1;
        for (int k=j; k<5; ++k) {
            G[k]=tri(a,a,unit(k));
            if (k>j && G[k]) pivot=k;
        }
        if (pivot<0 && G[j]) return;
        Row v=unit(j), free[3];
        int n=0;
        if (pivot>=0) v.x[pivot]=reduce<p>(-G[j]*inv[G[pivot]]);
        for (int k=j+1; k<5; ++k) if (k!=pivot) {
            Row u=unit(k);
            if (pivot>=0) u.x[pivot]=reduce<p>(-G[k]*inv[G[pivot]]);
            free[n++]=u;
        }
        // Three free coordinates occur only for a redundant linear equation.
        for (int z=0; z<(n==3 ? p : 1); ++z) {
            Row base=v;
            if (n==3) shift<p>(base,z,free[2]);
            plane(a,base,free[1],free[0],n,cb);
        }
    }

    template<class Callback>
    void chart(int i, int j, Callback& cb) const {
        int free[3]{}, n=0;
        for (int k=i+1; k<5; ++k) if (k!=j) free[n++]=k;
        Row t=n ? unit(free[0]) : Row{};
        int c3=tri(t,t,t);
        for (int z=0; z<(n>=3 ? p : 1); ++z)
            for (int y=0; y<(n>=2 ? p : 1); ++y) {
                Row a=unit(i);
                if (n>=3) a.x[free[2]]=z;
                if (n>=2) a.x[free[1]]=y;
                Differences<p> C(tri(a,a,a),3*tri(a,a,t)%p,3*tri(a,t,t)%p,c3);
                for (int x=0; x<(n ? p : 1); ++x, C.step()) if (!C.f) {
                    if (n) a.x[free[0]]=x;
                    second(a,j,cb);
                }
            }
    }
};
}

template<int p, class Callback>
void enumerate(const int (&T)[5][5][5], Callback cb) {
    static_assert(p<=4093 && fano_lines::prime<p>(), "prime 5..4093 required");
    static_assert(sizeof(fano_lines::Differences<p>)==16 && alignof(fano_lines::Differences<p>)==4);
    const fano_lines::Field<p> field(T);
    for (int i=0; i<4; ++i) for (int j=i+1; j<5; ++j)
        field.chart(i,j,cb);
}
