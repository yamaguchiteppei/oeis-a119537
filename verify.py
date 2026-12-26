"""Exact checks for the note (standard library only).

    python3 verify.py

Integer determinants use fraction-free (Bareiss) elimination; ranks are exact.
"""
from fractions import Fraction
from itertools import combinations_with_replacement
from math import gcd, prod


def denumerants(parts, size):
    """b(0..size-1): number of partitions into the given parts."""
    b = [1] + [0] * (size - 1)
    for a in parts:
        for m in range(a, size):
            b[m] += b[m - a]
    return b


def matrix(parts, n):
    b = denumerants(parts, n * n)
    return [b[n * i:n * i + n] for i in range(n)]


def det(rows):
    m, sign, prev = [r[:] for r in rows], 1, 1
    n = len(m)
    for k in range(n - 1):
        if m[k][k] == 0:
            swap = next((i for i in range(k + 1, n) if m[i][k]), None)
            if swap is None:
                return 0
            m[k], m[swap], sign = m[swap], m[k], -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                m[i][j] = (m[i][j] * m[k][k] - m[i][k] * m[k][j]) // prev
        prev = m[k][k]
    return sign * m[-1][-1]


def rank(rows):
    m, r = [[Fraction(v) for v in row] for row in rows], 0
    for col in range(len(m[0])):
        piv = next((i for i in range(r, len(m)) if m[i][col]), None)
        if piv is None:
            continue
        m[r], m[piv] = m[piv], m[r]
        for i in range(r + 1, len(m)):
            if m[i][col]:
                f = m[i][col] / m[r][col]
                m[i] = [x - f * y for x, y in zip(m[i], m[r])]
        r += 1
    return r


def predicted_rank(parts, n):
    """Sum over distinct values z^n of the largest pole order among such poles z.

    A root of unity z = exp(2 pi i t) is stored as the fraction t in [0, 1).
    """
    poles = {}
    for a in parts:
        for k in range(a):
            t = Fraction(k, a)
            poles[t] = poles.get(t, 0) + 1
    best = {}
    for t, order in poles.items():
        key = t * n % 1
        best[key] = max(best.get(key, 0), order)
    return sum(best.values())


def main():
    data = [1, 0, -3, -3, 0, -54, 343]
    got = [det(matrix((1, 2, 5), n)) for n in range(1, 31)]
    assert got == data + [0] * 23
    print("A119537: a(1..30) match; a(n) = 0 for 8 <= n <= 30")

    sets = cases = 0
    for k in range(1, 5):
        for parts in combinations_with_replacement(range(1, 8), k):
            s = sum(parts)
            if s > 12:
                continue
            sets += 1
            for n in range(s, s + 5):
                assert rank(matrix(parts, n)) == predicted_rank(parts, n), (parts, n)
                cases += 1
            assert (det(matrix(parts, s)) != 0) == (gcd(s, prod(parts)) == 1), parts
            assert all(det(matrix(parts, n)) == 0 for n in range(s + 1, s + 5)), parts
    print(f"General theorem: {sets} multisets of parts, {cases} (parts, n) cases, all agree")


if __name__ == "__main__":
    main()
