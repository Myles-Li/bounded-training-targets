"""Exact finite audit of the read ceiling via the transpositions themselves.

Only Python standard library. No Eberlein formula, Johnson recursion or
higher-degree envelope. All comparisons below use integers or fractions.
Run with assertions enabled.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import comb


@lru_cache(None)
def radial(n, w):
    """Return normalized projector rows, indexed by half Hamming distance.

    The reference vertex has ones on the first w positions. Interpolate a
    spectral projector by applying a polynomial in the swap Laplacian to the
    impulse there. Translating the impulse visits every vertex.
    """
    width = min(w, n-w)
    size = comb(n, w)
    val = [k*(n+1-k) for k in range(width+1)]
    counts = [0]*(width+1)
    row = [None]*(width+1)
    for a in combinations(range(n), w):
        v = [int(i in a) for i in range(n)]
        t = sum(v[w:])
        counts[t] += 1
        q = [0]*(width+1)
        for i, j in combinations(range(n), 2):
            v[i], v[j] = v[j], v[i]
            q[t] += 1
            q[sum(v[w:])] -= 1
            v[i], v[j] = v[j], v[i]
        if row[t] is None:
            row[t] = q
        assert row[t] == q

    def lap(u):
        return [sum(a*b for a, b in zip(q, u)) for q in row]

    impulse = [F(1)] + [F(0)]*width
    total = [F(0)]*(width+1)
    basis = []
    for k, x in enumerate(val):
        u = impulse[:]
        for y in val:
            if x != y:
                u = [(a-y*b)/(x-y) for a, b in zip(lap(u), u)]
        assert lap(u) == [x*z for z in u]
        assert u[0]*size == comb(n, k)-(comb(n, k-1) if k else 0)
        total = [a+b for a, b in zip(total, u)]
        basis.append([z/u[0] for z in u])
    assert total == impulse
    return basis, counts


def restricted(row, length, ones):
    """Restrict to a leaf with the given unread slice.

    Expand the restricted kernel in the unread slice's orthogonal projectors.
    Each eigenvalue is for the kernel divided by the leaf size. Reconstruction
    at every distance checks the entire matrix by permutation symmetry.
    """
    local, mass = radial(length, ones)
    size = sum(mass)
    out = []
    reconstructed = [F(0)]*len(mass)
    for vec in local:
        eig = sum(m*a*b for m, a, b in zip(mass, row, vec))/size
        assert eig >= 0
        scale = sum(m*a*a for m, a in zip(mass, vec))
        reconstructed = [a+eig*size*b/scale for a, b in zip(reconstructed, vec)]
        out.append(eig)
    assert reconstructed == row[:len(mass)]
    return out


def audit(n):
    m = n//2
    whole, _ = radial(n, m)
    assert whole[1] == [F(n-4*t, n) for t in range(m+1)]
    no_message = max(max(restricted(v, n, m)) for v in whole[1:])
    assert no_message == (F(1, 2) if n == 4 else F(1, n-1))
    leaves = blocks = strict = 0
    for r in range(1, n):
        ell = n-r
        exp = F(0)
        for j in range(max(0, m-ell), min(r, m)+1):
            leaves += 1
            w = m-j
            size = comb(ell, w)
            # Centroid computed from coordinate inclusion counts.
            positive = comb(ell-1, w-1) if w else 0
            z = (r+ell*F(2*positive-size, size)**2)/n
            exp += z*comb(r, j)*size/comb(n, m)
            for k, v in enumerate(whole[1:], 1):
                eig = restricted(v, ell, w)
                blocks += 1
                if k == 1:
                    assert eig[0] == z
                if n >= 6:
                    assert max(eig) <= z
                if n >= 8 and r >= 2 and size > 1:
                    assert all(a < z for h, a in enumerate(eig) if (k, h) != (1, 0))
                    strict += 1
        assert exp == F(r, n-1)
    print(f"n={n}, no-message maximum={no_message}, leaf types={leaves}, "
          f"restricted kernels={blocks}, strict tests={strict}")


if __name__ == "__main__":
    for n in (4, 6, 8, 10, 12):
        audit(n)

