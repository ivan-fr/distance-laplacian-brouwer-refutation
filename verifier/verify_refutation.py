#!/usr/bin/env python3
"""
Standalone read-only verifier for the infinite-family refutation of the
distance Laplacian analog of Brouwer's conjecture (Zhou, Wang, & Chai, 2025)
and its distance signless Laplacian counterpart.

Checks:
  1. Exact Fraction orthogonality, positivity, and Rayleigh-quotient sum excess
     for all 16 small-order integer vector certificates (zero floating point).
  2. Exact integer Schur-Horn diagonal lower bounds and closed-form cubic
     polynomials on P_n (9 <= n <= 200), B_n (10 <= n <= 200), and L_n (10 <= n <= 200).
  3. 100-digit mpmath eigenvalue cross-checks for all benchmark small cases.
"""

from fractions import Fraction
import math
import sys

try:
    import mpmath
except ImportError:
    mpmath = None


def path_dist(n):
    return [[abs(i - j) for j in range(n)] for i in range(n)]


def broom_dist(n):
    d = [[0] * n for _ in range(n)]
    for i in range(n - 1):
        for j in range(n - 1):
            d[i][j] = abs(i - j)
    d[0][n - 1] = d[n - 1][0] = 2
    for j in range(1, n - 1):
        d[j][n - 1] = d[n - 1][j] = j
    return d


def lollipop_dist(n):
    d = broom_dist(n)
    d[0][n - 1] = d[n - 1][0] = 1
    return d


def ds22_dist():
    return [
        [0, 1, 1, 1, 2, 2],
        [1, 0, 2, 2, 1, 1],
        [1, 2, 0, 2, 3, 3],
        [1, 2, 2, 0, 3, 3],
        [2, 1, 3, 3, 0, 2],
        [2, 1, 3, 3, 2, 0],
    ]


def wiener_index(d):
    s = sum(sum(row) for row in d)
    assert s % 2 == 0
    return s // 2


def dist_laplacian(d, signless=False):
    n = len(d)
    tr = [sum(row) for row in d]
    m = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i == j:
                m[i][j] = tr[i]
            else:
                m[i][j] = d[i][j] if signless else -d[i][j]
    return m


def verify_rayleigh_cert(name, d, r, vecs, signless=False):
    n = len(d)
    assert len(vecs) == r
    w = wiener_index(d)
    rhs = w + math.comb(r + 2, 3)
    mat = dist_laplacian(d, signless=signless)

    # Exact orthogonality and positivity over Z
    for k in range(r):
        norm2 = sum(x * x for x in vecs[k])
        assert norm2 > 0, f"{name}: zero vector {k}"
        for l in range(k + 1, r):
            dot = sum(vecs[k][i] * vecs[l][i] for i in range(n))
            assert dot == 0, f"{name}: vectors {k} and {l} not orthogonal (dot={dot})"

    # Exact rational Rayleigh sum over Q
    ray_sum = Fraction(0)
    for v in vecs:
        num = sum(v[i] * mat[i][j] * v[j] for i in range(n) for j in range(n))
        den = sum(x * x for x in v)
        ray_sum += Fraction(num, den)

    assert ray_sum > rhs, f"{name}: Rayleigh sum {ray_sum} <= {rhs}"

    mp_note = ""
    if mpmath is not None:
        mpmath.mp.dps = 100
        mp_m = mpmath.matrix([[mpmath.mpf(mat[i][j]) for j in range(n)] for i in range(n)])
        eigs = sorted([mpmath.re(x) for x in mpmath.eigsy(mp_m, eigvals_only=True)], reverse=True)
        top_sum = sum(eigs[:r])
        assert top_sum >= mpmath.mpf(ray_sum.numerator) / mpmath.mpf(ray_sum.denominator) - mpmath.mpf("1e-90")
        assert top_sum > rhs
        mp_note = f" | mpmath(100d) top_sum={mpmath.nstr(top_sum, 14)}, excess={mpmath.nstr(top_sum - rhs, 10)}"

    print(
        f"[PASS] {name:14s}: n={n:2d}, r={r}, W={w:3d}, RHS={rhs:3d}, "
        f"Rayleigh={str(ray_sum):>9s} ({float(ray_sum):.4f}) > {rhs}{mp_note}"
    )


def verify_small_cases():
    print("=== 1. Exact Integer-Vector Ky Fan Certificates (17 Small Cases) ===")
    certs = [
        ("P_4 (D^L)", path_dist(4), 2, False, [[-1, 0, 0, 1], [-1, 1, 1, -1]]),
        ("P_5 (D^L)", path_dist(5), 3, False, [[1, 0, 0, 0, -1], [0, 1, 0, -1, 0], [1, 0, -2, 0, 1]]),
        ("P_6 (D^L)", path_dist(6), 4, False, [
            [1, 1, 0, 0, -1, -1], [1, -1, -1, -1, -1, 1],
            [-1, 1, 0, 0, -1, 1], [0, -1, 1, 1, -1, 0],
        ]),
        ("P_7 (D^L)", path_dist(7), 4, False, [
            [-1, -1, 0, 0, 0, 1, 1], [1, 0, 0, 0, 0, 0, 1],
            [-1, 1, 0, 0, 0, -1, 1], [0, -1, 1, 1, 1, -1, 0],
        ]),
        ("P_8 (D^L)", path_dist(8), 5, False, [
            [-1, -1, 0, 0, 0, 0, 1, 1], [1, 0, 0, 0, 0, 0, 0, 1],
            [-1, 1, 0, 0, 0, 0, -1, 1], [0, 1, -1, -1, -1, -1, 1, 0],
            [0, 0, 1, 0, 0, -1, 0, 0],
        ]),
        ("DS(2,2) (D^L)", ds22_dist(), 3, False, [
            [0, 0, 1, -1, 0, 0], [0, 0, 0, 0, 1, -1], [0, 0, 1, 1, -1, -1],
        ]),
        ("B_5 (D^L)", broom_dist(5), 3, False, [
            [1, 0, 0, -2, 1], [-1, 0, 0, 0, 1], [-1, 0, 2, -1, -1],
        ]),
        ("B_6 (D^L)", broom_dist(6), 4, False, [
            [1, 0, 0, 0, -2, 1], [1, 0, 0, 0, 0, -1],
            [-1, 0, 1, 1, -1, -1], [-4, 15, 9, -21, -4, -4],
        ]),
        ("B_7 (D^L)", broom_dist(7), 4, False, [
            [-1, 0, 0, 0, 1, 1, -1], [1, 0, 0, 0, 0, 0, -1],
            [-1, 0, 0, 2, 1, -3, -1], [9, -16, -16, -10, 23, -5, 9],
        ]),
        ("B_8 (D^L)", broom_dist(8), 5, False, [
            [1, 0, 0, 0, 0, -1, -1, 1], [1, 0, 0, 0, -2, -1, 3, 1],
            [1, 0, 0, 0, 0, 0, 0, -1], [-9, 16, 16, 16, 10, -23, 5, -9],
            [-3, 31, -2, -2, -26, 7, -13, -3],
        ]),
        ("B_9 (D^L)", broom_dist(9), 6, False, [
            [1, 0, 0, 0, 0, 0, -1, -1, 1], [1, 0, 0, 0, 0, -2, -1, 3, 1],
            [-1, 0, 0, 0, 0, 0, 0, 0, 1], [-9, 16, 16, 16, 16, 10, -23, 5, -9],
            [-12, -132, -17, -17, -17, 90, -69, 45, -12], [2, 119, -78, -78, -78, 82, -37, 41, 2],
        ]),
        ("L_6 (D^L)", lollipop_dist(6), 4, False, [
            [1, 0, 0, 0, -2, 1], [1, 0, -1, -1, 1, 1],
            [-1, 0, 0, 0, 0, 1], [4, -15, -9, 21, 4, 4],
        ]),
        ("L_7 (D^L)", lollipop_dist(7), 4, False, [
            [-1, 0, 0, 0, 1, 1, -1], [1, 0, 0, -2, -1, 3, 1],
            [-1, 0, 0, 0, 0, 0, 1], [9, -16, -16, -10, 23, -5, 9],
        ]),
        ("L_8 (D^L)", lollipop_dist(8), 5, False, [
            [1, 0, 0, 0, 0, -1, -1, 1], [1, 0, 0, 0, -2, -1, 3, 1],
            [-1, 0, 0, 0, 0, 0, 0, 1], [-9, 16, 16, 16, 10, -23, 5, -9],
            [3, -31, 2, 2, 26, -7, 13, 3],
        ]),
        ("L_9 (D^L)", lollipop_dist(9), 6, False, [
            [1, 0, 0, 0, 0, 0, -1, -1, 1], [1, 0, 0, 0, 0, -2, -1, 3, 1],
            [-1, 0, 0, 0, 0, 0, 0, 0, 1], [-9, 16, 16, 16, 16, 10, -23, 5, -9],
            [12, 132, 17, 17, 17, -90, 69, -45, 12], [2, 119, -78, -78, -78, 82, -37, 41, 2],
        ]),
        ("B_6 (D^Q)", broom_dist(6), 3, True, [
            [-1, -1, -1, -1, -2, -1], [1, 0, 0, 2, -2, 1], [1, 0, 0, 0, 0, -1],
        ]),
        ("L_6 (D^Q)", lollipop_dist(6), 3, True, [
            [-1, -1, -1, -1, -1, -1], [0, 0, 0, 1, -1, 0], [-1, 0, 0, 0, 0, 1],
        ]),
    ]
    for name, d, r, signless, vecs in certs:
        verify_rayleigh_cert(name, d, r, vecs, signless=signless)


def verify_asymptotic_families():
    print("\n=== 2. Exact Schur-Horn Diagonal Lower Bounds (n = 9 .. 200) ===")
    for n in range(9, 201):
        m = n // 3
        r = 2 * m
        # Path P_n
        tr_p = [i * (i + 1) // 2 + (n - 1 - i) * (n - i) // 2 for i in range(n)]
        w_p = (n - 1) * n * (n + 1) // 6
        s_p = sum(tr_p[:m]) + sum(tr_p[n - m :])
        diff_p = s_p - (w_p + math.comb(r + 2, 3))
        assert diff_p > 0, f"Path failed at n={n}"
        assert 162 * diff_p >= 5 * n ** 3 - 72 * n ** 2

        if n >= 10:
            # Broom B_n
            tr_b = [
                (i * (i + 1) + (n - 2 - i) * (n - 1 - i)) // 2 + (2 if i == 0 else i)
                for i in range(n - 1)
            ] + [(n - 2) * (n - 1) // 2 + 2]
            w_b = (n ** 3 - 7 * n + 18) // 6
            idx = [n - 1] + list(range(0, m - 1)) + list(range(n - 1 - m, n - 1))
            assert len(set(idx)) == r
            s_b = sum(tr_b[v] for v in idx)
            diff_b = s_b - (w_b + math.comb(r + 2, 3))
            assert diff_b > 0, f"Broom failed at n={n}"
            assert 162 * diff_b >= 5 * n ** 3 - 96 * n ** 2

            # Lollipop L_n
            tr_l = list(tr_b)
            tr_l[0] -= 1
            tr_l[n - 1] -= 1
            w_l = w_b - 1
            if n == 11:
                idx_l = [10, 0, 1, 6, 7, 8, 9]
                diff_l = sum(tr_l[v] for v in idx_l) - (w_l + math.comb(9, 3))
                assert diff_l == 5
            else:
                s_l = sum(tr_l[v] for v in idx)
                diff_l = s_l - (w_l + math.comb(r + 2, 3))
                assert diff_l > 0, f"Lollipop failed at n={n}"
                if n >= 12:
                    assert 162 * diff_l >= 5 * n ** 3 - 108 * n ** 2

    print("[PASS] Verified exact Schur-Horn diagonal strict violations & cubic bounds for all n in [9, 200] (paths) and [10, 200] (brooms & lollipops).")


def main():
    verify_small_cases()
    verify_asymptotic_families()
    print("\nALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
