"""Multiplication matrices of R/I from a reduced grevlex Groebner basis, by Singular kbase and
reduce called through libSingular with the basis declared a standard basis (no recomputation)."""
from sage.all import matrix, vector
from sage.libs.singular.function import singular_function

_kbase = singular_function("kbase")
_reduce = singular_function("reduce")


def multiplication_matrices(R, gb):
    K = R.base_ring()
    assert R.ideal([g.lm() for g in gb]).dimension() <= 0, "positive-dimensional system"
    G = R.ideal(gb)
    att = {G: {"isSB": 1}}
    basis = list(_kbase(G, attributes=att))
    basis.sort()
    N = len(basis)
    index = {m: i for i, m in enumerate(basis)}
    mats = []
    for x in R.gens():
        prods = [x * b for b in basis]
        nfs = _reduce(R.ideal(prods), G, attributes=att) if prods else []
        Mx = matrix(K, N, N)
        for col, f in enumerate(nfs):
            for c, m in zip(f.coefficients(), f.monomials()):
                Mx[index[m], col] = c
        mats.append(Mx)
    unit = vector(K, [K(1) if m == 1 else K(0) for m in basis])
    return basis, mats, unit
