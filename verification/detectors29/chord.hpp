#pragma once

#include <cstdlib>

// Short Weierstrass coordinates over the line's field of definition.
template<class F>
struct Point {
    F x = 0, y = 0;
    bool infinity = true;
};

template<class F>
inline Point<F> add(Point<F> a, Point<F> b, F a4) {
    if (a.infinity) return b;
    if (b.infinity) return a;
    F slope = 0;
    if (a.x == b.x) {
        if (a.y != b.y || !a.y) return {};
        slope = (F(3)*a.x*a.x + a4) / (a.y + a.y);
    } else {
        slope = (b.y - a.y) / (b.x - a.x);
    }
    const F x = slope*slope - a.x - b.x;
    return {x, slope*(a.x - x) - a.y, false};
}

namespace chord_detail {

// False means a missing edge. A point at infinity is an available edge.
template<class F>
inline bool chord(const int* first, const int* second, const F (&matrix)[5][5],
                  F ax, F bx, F ay, F a4, Point<F>& result) {
    F low[5] = {0,0,0,0,0}, high[5] = {0,0,0,0,0};
    for (int r = 0; r < 5; ++r) {
        const F u = first[r], z = second[r];
        for (int k = 0; k < 5; ++k) {
            low[k] = low[k] + u*matrix[r][k];
            high[k] = high[k] + z*matrix[r][k];
        }
    }
    const auto& [v,w,q,y,h] = low;
    const auto& [V,W,Q,Y,H] = high;
    const F det = v*W - V*w;
    const F A = q*W - Q*w, B = v*Q - V*q;
    if (det) {
        // Recover the coefficients of q, y, h in the basis v, w.
        // Batch the inverses of det, A and the nonzero chart scale ax.
        const F factor = A ? A*ax : F(1);
        const F inv = F(1)/(det*factor);
        const F scale = inv*factor;
        const F b = B*scale;
        const F c = (y*W - Y*w)*scale, d = (v*Y - V*y)*scale;
        const F e = (h*W - H*w)*scale, f = (v*H - V*h)*scale;
        if (!A) {
            const F xi = b*b;
            result = {ax*xi + bx, ay*(e*xi + f + b*(c*xi + d)), false};
            return true;
        }
        const F a = A*scale, ia = (det*ax)*(det*inv);
        const F iax = (det*A)*inv;
        // Reduce h + q*y modulo (a*xi + b)^2 - xi, then take the chord.
        const F m = e + a*d + c*(ia - b), n = f + b*d - c*b*b*ia;
        const F slope = ay*m*iax;
        const F x = slope*slope - (bx + bx) + ax*((b + b) - ia)*ia;
        result = {x, -slope*(x - bx) - ay*n, false};
        return true;
    }
    if (A) {
        const F scale = F(1)/A;
        const F xi = -B*scale;
        const F mean = ((q*H - Q*h) + (y*W - Y*w)*xi)*scale;
        const Point<F> p{ax*xi + bx, ay*mean, false};
        result = mean ? add(p, p, a4) : Point<F>{};
        return true;
    }
    if (!B) return false;
    result = {};
    return true;
}

} // namespace chord_detail

template<class F>
inline Point<F> edge_value(const int* a, const int* b,
                           const F (&forms)[6][6][5][5],
                           int i, int j, F ax, F bx, F ay, F a4) {
    const auto oriented = [&](int u, int v, Point<F>& point) {
        const auto& form = u < v ? forms[u][v] : forms[v][u];
        if (!chord_detail::chord(a, b, form, ax, bx, ay, a4, point))
            return false;
        if (u > v && !point.infinity) point.y = -point.y;
        return true;
    };
    Point<F> point;
    if (i == j || oriented(i, j, point)) return point;

    // Ordered breadth-first search gives the first shortest simple path
    // in lexicographic order, as in the reference permutation search.
    int queue[6] = {i};
    unsigned seen = 1u << i;
    Point<F> sum[6];
    int tail = 1;
    for (int head = 0; head < tail; ++head) {
        const int u = queue[head];
        for (int v = 0; v < 6; ++v) {
            if ((seen & (1u << v)) || (u == i && v == j)) continue;
            if (!oriented(u, v, point)) continue;
            sum[v] = add(sum[u], point, a4);
            if (v == j) return sum[v];
            seen |= 1u << v;
            queue[tail++] = v;
        }
    }
    std::abort(); // No path between the requested marked vertices.
}
