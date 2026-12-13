"""Finite examples for the paper. Uses only integers and exact fractions.

All printed decimals are verified by enclosing both endpoints of an interval
strictly inside the requested rounding bin. Assertions must be enabled.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product, combinations
from math import ceil, isqrt


def log_bounds(x):
    """Bounds on ln(x), x >= 1, by a series in (x-1)/(x+1)."""
    assert x >= 1
    t = F(x-1, x+1)
    n = 36
    lo = 2*sum(t**(2*k+1)/(2*k+1) for k in range(n))
    return lo, lo+2*t**(2*n+1)/((2*n+1)*(1-t*t))


LN2 = log_bounds(2)


def bits(x):
    a, b = log_bounds(x)
    return a/LN2[1], b/LN2[0]


def check_round(lo, hi, text):
    unit = F(1, 10**len(text.split(".")[1]))
    assert F(text)-unit/2 < lo <= hi < F(text)+unit/2, text


def examples():
    for n, b, q, e, labels in [
            (100, 1, 2, F(1, 2), ("33.562", "35.376", "34.017")),
            (100, 1, 1, F(4, 5), ("-4.003", "2.736", "6.492"))]:
        scale = n*(1-e*e)/(q+b)
        d = 10**18
        a = isqrt(int((1-e*e)*d*d))
        lower, upper = F(a, d), F(a+1, d)
        assert lower**2 <= 1-e*e < upper**2
        old = bits(1+e/upper)[0], bits(1+e/lower)[1]
        new = bits(1+e)
        assert old[0] > new[1]
        for k, (lo, hi) in enumerate([old, new]):
            check_round(scale*(q-hi), scale*(q-lo), labels[k])
        check_round(scale*(q-1+1/(4*LN2[1])), scale*(q-1+1/(4*LN2[0])), labels[2])
        print(f"r={n}, b={b}, q={q}, epsilon={e}:", *labels)


def rank2(a, b, c, d):
    return 2 if a*d != b*c else int(any((a, b, c, d)))


def determinants():
    count = 0
    for b, q in [(1, 1), (2, 2)]:
        m, t = 1 << (b+q), 1 << b
        for Z in product(range(-2, 3), repeat=4):
            r = rank2(*Z)
            for G in product(range(-1, 2), repeat=4):
                # Work with the cleared matrix t*B.
                A = tuple(z+m*g for z, g in zip(Z, G))
                s = rank2(*A)
                det = abs(A[0]*A[3]-A[1]*A[2])
                minor = det if s == 2 else max(map(abs, A)) if s else 1
                assert minor and minor*m**r % m**s == 0
                F2 = sum(x*x for x in A)
                S2 = 2*t*(A[0]+A[3])-F2
                assert S2 <= t*t*s
                assert F2+2*S2 <= 4*t*t*s
                assert (S2+F2)**2 <= 4*s*F2*t*t
                if S2 > 0:
                    assert (q+b)*r*t*t >= (q-1+1/(4*LN2[0]))*S2
                count += 1
    print(count, "small dyadic decompositions checked for divisibility and projection bounds.")


def mul(x, y, d, modulus):
    z = 0
    while y:
        if y & 1:
            z ^= x
        y >>= 1
        x <<= 1
        if x & d:
            x ^= modulus
    return z


def cover(counts, eta):
    """Fractional optimum by sorting. Also check the integral optimum."""
    target = (1-eta)*sum(counts)
    mass = 0
    for j, c in enumerate(sorted(counts, reverse=True)):
        if mass+c >= target:
            cost = j+F(target-mass, c)
            break
        mass += c
    for k in range(len(counts)+1):
        if any(sum(t) >= target for t in combinations(counts, k)):
            assert k == ceil(cost)
            break
    return cost


def fields():
    for d, poly, sizes, text in [
            (4, 7, {1: 2, 2: 1}, "1.500000"),
            (8, 11, {1: 1, 2: 3, 3: 3}, "2.733459"),
            (16, 19, {3: 4, 4: 5, 5: 4, 6: 2}, "3.867537")]:
        table = [[mul(x, y, d, poly) for y in range(d)] for x in range(d)]
        inv = [0] + [table[x].index(1) for x in range(1, d)]
        active = range(1, d, 2)
        c = Counter(table[x][y] for x, y in product(active, repeat=2))
        assert set(c) == set(range(1, d))
        assert dict(Counter(c.values())) == sizes
        for w in range(1, d):
            k = sum(1-2*((x ^ table[w][inv[x]]) & 1) for x in range(1, d))
            assert 4*c[w] == d+1+k
        total = sum(c.values())
        assert total == (d//2)**2
        # H = log2(total) - sum_w (c[w]/total) * log2(c[w]).
        m = total.bit_length()-1
        assert 2**m == total
        bounds = [m-sum(F(v, total)*bits(v)[j] for v in c.values()) for j in [1, 0]]
        check_round(*bounds, text)
        K = cover(tuple(c.values()), F(1, 4))
        if d == 8:
            assert K == F(9, 2)
        print(f"d={d}, rank={len(c)}, Shannon rate={text} bits, K(1/4)={K}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    examples()
    determinants()
    fields()
