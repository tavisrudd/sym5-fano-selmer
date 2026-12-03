"""Local intersection multiplicities on the Fano surface S by power series.

At a point L of S (a line over a finite field F) the surface is parametrized by two local
parameters s1, s2 (implicit function theorem on the four cubic equations of the Grassmannian
chart).  Each edge map is computed as a point of B over A = F[[s1, s2]] / m^N from the two
conic incidences, using only symmetric functions of the incidences (trace, norm, divided
differences in A[lam]/(quad)), so ramified incidences need no square roots.  A divisor
"phi = target" (phi = f_b - kappa f_a or phi = f_k) has the local equation u = (uniformizer of
B at the target) o phi.  The multiplicity is dim_F A/(u1, u2), computed with a local standard
basis; the truncation is certified by dim(I + m^(N-1)) = dim(I + m^N).
"""
from sage.all import PolynomialRing, matrix, vector, EllipticCurve


class Local:
    def __init__(self, F, N, a4):
        self.F, self.N, self.a4 = F, N, F(a4)
        self.S = PolynomialRing(F, "s1,s2")
        self.s = self.S.gens()
        E = EllipticCurve(F, [self.a4, 0])
        fg = E.formal_group()
        law = fg.group_law(2 * N + 3)   # power series in t1, t2
        self.law = {tuple(mon): F(c) for mon, c in law.dict().items()}

    # ---- truncated power series in s1, s2
    def tr(self, f):
        f = self.S(f)
        return self.S({e: c for e, c in f.dict().items() if sum(e) < self.N})

    def mul(self, f, g):
        return self.tr(f * g)

    def res(self, f):
        return self.S(f).constant_coefficient()

    def unit(self, f):
        return self.res(f) != 0

    def inv(self, u):
        u0 = self.res(u)
        assert u0 != 0, "not a unit"
        r = self.tr(u * u0**-1) - 1
        out, pw = self.S.one(), self.S.one()
        for _ in range(1, self.N):
            pw = self.mul(pw, -r)
            out += pw
        return self.tr(out * u0**-1)

    # ---- A' = A[lam]/(lam^2 - al lam - be); elements (c0, c1) = c0 + c1 lam
    def q_mul(self, x, y, al, be):
        a0, a1 = x
        b0, b1 = y
        t = self.mul(a1, b1)
        return (self.tr(self.mul(a0, b0) + self.mul(t, be)),
                self.tr(self.mul(a0, b1) + self.mul(a1, b0) + self.mul(t, al)))

    def q_tr(self, x, al):
        return self.tr(2 * x[0] + self.mul(x[1], al))

    def q_nm(self, x, al, be):
        return self.tr(self.mul(x[0], x[0]) + self.mul(self.mul(x[0], x[1]), al)
                       - self.mul(self.mul(x[1], x[1]), be))

    def q_unit(self, x, al, be):
        return self.unit(self.q_nm(x, al, be))

    def q_inv(self, x, al, be):
        n = self.inv(self.q_nm(x, al, be))
        conj = (self.tr(x[0] + self.mul(x[1], al)), -x[1])
        return (self.mul(conj[0], n), self.mul(conj[1], n))

    # ---- points of B over A: ("aff", x, y) or ("O", z) with z = -x/y in m
    def w_of_z(self, z):
        """w = -1/y as a power series in z near O (w = z^3 + a4 z w^2)."""
        w = self.S.zero()
        for _ in range(self.N):
            w = self.tr(self.mul(self.mul(z, z), z) + self.a4 * self.mul(z, self.mul(w, w)))
        return w

    def fg(self, z1, z2):
        out = self.S.zero()
        pw1 = [self.S.one()]
        pw2 = [self.S.one()]
        D = max(i + j for i, j in self.law)
        for k in range(D):
            pw1.append(self.mul(pw1[-1], z1))
            pw2.append(self.mul(pw2[-1], z2))
        for (i, j), c in self.law.items():
            out += c * self.mul(pw1[i], pw2[j])
        return self.tr(out)

    def neg(self, P):
        return ("aff", P[1], -P[2]) if P[0] == "aff" else ("O", -P[1])

    def kap(self, P, k):
        """kappa(x, y) = (-x, k y), k^2 = -1."""
        return ("aff", -P[1], k * P[2]) if P[0] == "aff" else ("O", self.tr(-P[1] * self.F(k)**-1))

    def to_zw(self, P):
        if P[0] == "O":
            return P[1], self.w_of_z(P[1])
        _, x, y = P
        assert self.unit(y), "2-torsion residue"
        iy = self.inv(y)
        return self.tr(-self.mul(x, iy)), self.tr(-iy)

    def add(self, P, Q):
        a = self.a4
        if P[0] == "O" and Q[0] == "O":
            return ("O", self.fg(P[1], Q[1]))
        if P[0] == "aff" and Q[0] == "aff" and (self.res(P[1]) != self.res(Q[1])
                                                 or self.res(P[2]) != -self.res(Q[2])):
            _, x1, y1 = P
            _, x2, y2 = Q
            if self.unit(y1 + y2):
                m = self.mul(self.tr(self.mul(x1, x1) + self.mul(x1, x2) + self.mul(x2, x2) + a),
                             self.inv(y1 + y2))
            else:
                m = self.mul(y1 - y2, self.inv(x1 - x2))
            x3 = self.tr(self.mul(m, m) - x1 - x2)
            c = self.tr(y1 - self.mul(m, x1))
            return ("aff", x3, self.tr(-(self.mul(m, x3) + c)))
        z1, w1 = self.to_zw(P)
        z2, w2 = self.to_zw(Q)
        assert self.unit(z1 - z2), "zw chord degenerate"
        mu = self.mul(w1 - w2, self.inv(z1 - z2))
        nu = self.tr(w1 - self.mul(mu, z1))
        z3 = self.tr(-self.mul(2 * a * self.mul(mu, nu), self.inv(1 + a * self.mul(mu, mu))) - z1 - z2)
        w3 = self.tr(self.mul(mu, z3) + nu)
        zs, ws = -z3, -w3
        if self.unit(ws):
            iw = self.inv(ws)
            return ("aff", self.mul(zs, iw), self.tr(-iw))
        assert self.res(zs) == 0
        return ("O", zs)

    def same(self, P, Q):
        return P == Q

    def stars(self, rows, markings, chart):
        """Star values f_0..f_4 (f_5 = O) from every edge whose incidence sum is computable;
        every further edge must agree (power-series identity mod m^N)."""
        edges = {}
        for (i, j), forms in sorted(markings.items()):
            try:
                edges[i, j] = self.edge_sum(rows, forms, chart)
            except (NotImplementedError, AssertionError, ArithmeticError, ZeroDivisionError):
                continue
        off = {5: ("O", self.S.zero())}
        for _ in range(6):
            for (i, j), val in edges.items():
                if j in off and i not in off:
                    off[i] = self.add(off[j], val)
                if i in off and j not in off:
                    off[j] = self.add(off[i], self.neg(val))
        assert len(off) == 6, "star maps not reached"
        checked = 0
        for (i, j), val in edges.items():
            assert self.same(self.add(off[j], val), off[i]), ("edge disagreement", i, j)
            checked += 1
        return [off[k] for k in range(5)], sorted(edges), checked

    # ---- the incidence sum of one edge
    def edge_sum(self, rows, forms, chart):
        """rows: two A-valued 5-vectors spanning the line; forms: 5x5 edge forms."""
        xs, xc, ys = [self.F(c) for c in chart]
        r0, r1 = list(rows[0]), list(rows[1])
        f = forms.change_ring(self.F)

        def lin(r):
            return [self.tr(sum(r[k] * f[k, j] for k in range(5))) for j in range(5)]
        for c in [0] + list(range(1, 40)):
            rr0 = [self.tr(r0[k] + c * r1[k]) for k in range(5)]
            A0, A1 = lin(rr0), lin(r1)
            v, w, q, yf, h = [(A1[j], A0[j]) for j in range(5)]   # value = A1 + lam*A0
            Q2 = self.tr(self.mul(q[1], q[1]) - self.mul(v[1], w[1]))
            if self.unit(Q2):
                break
        else:
            raise ArithmeticError("no chart with incidences at finite lam")
        Q1 = self.tr(2 * self.mul(q[0], q[1]) - self.mul(v[0], w[1]) - self.mul(v[1], w[0]))
        Q0 = self.tr(self.mul(q[0], q[0]) - self.mul(v[0], w[0]))
        iQ2 = self.inv(Q2)
        al, be = self.tr(-self.mul(Q1, iQ2)), self.tr(-self.mul(Q0, iQ2))
        M = lambda x, y: self.q_mul(x, y, al, be)  # noqa: E731
        add2 = lambda x, y: (self.tr(x[0] + y[0]), self.tr(x[1] + y[1]))  # noqa: E731
        sc = lambda x, c: (self.tr(x[0] * c), self.tr(x[1] * c))  # noqa: E731
        Tr = lambda x: self.q_tr(x, al)  # noqa: E731
        Nm = lambda x: self.q_nm(x, al, be)  # noqa: E731
        a = self.a4
        if self.q_unit(w, al, be):
            iw = self.q_inv(w, al, be)
            X = M(add2(sc(v, xs), sc(w, xc)), iw)
            Y = M(M(sc(add2(M(h, w), M(q, yf)), ys), iw), iw)
            if self.unit(Tr(Y)):
                m = self.mul(self.tr(self.mul(Tr(X), Tr(X)) - Nm(X) + a), self.inv(Tr(Y)))
            elif self.unit(X[1]):
                m = self.mul(Y[1], self.inv(X[1]))
            else:
                # incidences P and -P: sum near O, chord in the zw chart
                iY = self.q_inv(Y, al, be)
                Z = sc(M(X, iY), -1)
                W = sc(iY, -1)
                return self._zw_chord(Z, W, Tr)
            c = self.tr(Tr(Y) - self.mul(m, Tr(X))) * self.F(2)**-1
            x3 = self.tr(self.mul(m, m) - Tr(X))
            return ("aff", x3, self.tr(-(self.mul(m, x3) + c)))
        if self.q_unit(v, al, be) and self.q_unit(add2(M(h, q), M(yf, v)), al, be):
            den = self.q_inv(sc(M(v, add2(M(h, q), M(yf, v))), ys), al, be)
            num = M(add2(sc(M(v, v), xs), sc(M(q, q), xc)), q)
            Z = sc(M(num, den), -1)
            W = sc(M(M(M(q, q), q), den), -1)
            if self.unit(Z[1]):
                return self._zw_chord(Z, W, Tr)
            # both incidences at O: formal group law through power sums
            e2 = Nm(Z)
            pk = [self.tr(2 * self.S.one()), Tr(Z)]
            Zk = Z
            D = max(i + j for i, j in self.law)
            for _ in range(2, D + 1):
                Zk = M(Zk, Z)
                pk.append(Tr(Zk))
            e2k = [self.S.one()]
            for _ in range(D):
                e2k.append(self.mul(e2k[-1], e2))
            out = self.S.zero()
            for (i, j), c in self.law.items():
                if i > j:
                    out += c * self.mul(e2k[j], pk[i - j])
                elif i == j:
                    out += c * e2k[i]
            # residue check: both incidences at O
            assert self.res(Tr(Z)) == 0 and self.res(e2) == 0, "double incidence not at O"
            return ("O", self.tr(out))
        raise NotImplementedError("edge chart")

    def _zw_chord(self, Z, W, Tr):
        a = self.a4
        mu = self.mul(W[1], self.inv(Z[1]))
        nu = self.tr(W[0] - self.mul(mu, Z[0]))
        z3 = self.tr(-self.mul(2 * a * self.mul(mu, nu), self.inv(1 + a * self.mul(mu, mu))) - Tr(Z))
        w3 = self.tr(self.mul(mu, z3) + nu)
        zs, ws = -z3, -w3
        if self.unit(ws):
            iw = self.inv(ws)
            return ("aff", self.mul(zs, iw), self.tr(-iw))
        assert self.res(zs) == 0
        return ("O", zs)

    # ---- local equations and multiplicity
    def uniformizer(self, P, target):
        if target.is_zero():
            assert P[0] == "O"
            return P[1]
        assert P[0] == "aff"
        tx, ty = target.xy()
        if ty != 0:
            u = self.tr(P[1] - tx)
        else:
            u = P[2]
        assert self.res(u) == 0, "point not on the divisor"
        return u

    def multiplicity(self, u1, u2):
        Rl = PolynomialRing(self.F, "s1,s2", order="negdegrevlex")
        out = []
        for n in (self.N - 1, self.N):
            gens = [Rl(u1), Rl(u2)] + [Rl(self.s[0]**i * self.s[1]**(n - i)) for i in range(n + 1)]
            out.append(Rl.ideal(gens).vector_space_dimension())
        return out[1], out[0] == out[1]


def parametrize(loc, line, basis, t6, triples):
    """Power-series parametrization of S at the line; returns two A-valued rows of the line."""
    F = loc.F
    line = line.change_ring(F)
    piv = next((i, j) for i in range(5) for j in range(i + 1, 5) if line.matrix_from_columns([i, j]).det())
    line = line.matrix_from_columns(list(piv)).inverse() * line
    free = [k for k in range(5) if k not in piv]
    T = PolynomialRing(F, ["t%d" % k for k in range(6)])
    t = T.gens()
    rowsT = [[T(0)] * 5, [T(0)] * 5]
    rowsT[0][piv[0]] = rowsT[1][piv[1]] = T(1)
    for n, k in enumerate(free):
        rowsT[0][k] = t[n]
        rowsT[1][k] = t[3 + n]
    t0 = [line[0, k] for k in free] + [line[1, k] for k in free]
    lam, mu = PolynomialRing(T, "lam,mu").gens()
    pt = (vector([lam, mu]) * matrix(T, rowsT)) * basis.change_ring(T)
    cubic = sum(c**3 for c in pt) + t6 * sum(pt[i] * pt[j] * pt[k] for i, j, k in triples)
    eqs = [T(cubic.coefficient({lam: 3 - e, mu: e})) for e in range(4)]
    assert all(e(*t0) == 0 for e in eqs)
    J = matrix(F, [[e.derivative(x)(*t0) for x in t] for e in eqs])
    assert J.rank() == 4, "S singular?"
    pair = next((i, j) for i in range(6) for j in range(i + 1, 6)
                if J.matrix_from_columns([k for k in range(6) if k not in (i, j)]).det())
    dep = [k for k in range(6) if k not in pair]
    Jinv = J.matrix_from_columns(dep).inverse()
    vals = [loc.S(c) for c in t0]
    vals[pair[0]] += loc.s[0]
    vals[pair[1]] += loc.s[1]
    for _ in range(loc.N + 1):
        r = vector(loc.S, [loc.tr(e(*vals)) for e in eqs])
        corr = Jinv * r
        for n, k in enumerate(dep):
            vals[k] = loc.tr(vals[k] - corr[n])
    assert all(loc.tr(e(*vals)) == 0 for e in eqs)
    rows = [[loc.tr(c(*vals)) for c in rowsT[0]], [loc.tr(c(*vals)) for c in rowsT[1]]]
    return rows
