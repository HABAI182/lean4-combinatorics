#!/usr/bin/env python3
"""
Independent verification script for all constructive formulas in paper/main.tex,
checking 1-to-1 consistency with:
  - AutoMath.OpenDiscovery.Constructive   (T_{3q}, 11 <= q < 500)
  - AutoMath.OpenDiscovery.Constructive5  (T_{5q}, 7 <= q < 500)
  - AutoMath.OpenDiscovery.ConstructivePQ (T_{pq}, 7 <= p < q < 150)
  - AutoMath.OpenDiscovery.Sporadic       (T_15, T_21)
"""

import math
import sys


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


# ---------------------------------------------------------------------------
# Universal zig-zag walk T3 and closed-form orbit P
# ---------------------------------------------------------------------------

def T3(k: int, x: int) -> int:
    if x <= k:
        if 2 * x < k:
            return k - x
        elif x == (k + 1) // 2:
            return x + k
        else:
            return k + 1 - x
    elif 2 * x <= 3 * k:
        return 3 * k + 1 - x
    elif x < 2 * k:
        return 3 * k - x
    else:
        return 0


def P(k: int, t: int) -> int:
    if t <= k:
        return t // 2 if t % 2 == 0 else k - t // 2
    else:
        u = 2 * k - t
        return 2 * k - u // 2 if u % 2 == 0 else k + 1 + u // 2


# ---------------------------------------------------------------------------
# Family T_{3q} (Constructive.lean)
# ---------------------------------------------------------------------------

def neg_arc_3(k: int, flip: bool, v: int) -> int:
    q = 2 * k + 1
    r0 = q % 3
    if flip and 3 * v + r0 + 6 == q:
        return r0 + 6
    elif 3 * v <= k:
        return q - 3 * v
    else:
        return 2 * q - 3 * v


def G3(k: int, flip: bool, x: int) -> int:
    if x <= k:
        if 2 * x < k:
            return 3 * (k - 2 * x)
        elif x == (k + 1) // 2:
            return k - 1
        else:
            return neg_arc_3(k, flip, 2 * x - (k + 1))
    elif 2 * x <= 3 * k:
        return 3 * (3 * k + 1 - 2 * x)
    elif x < 2 * k:
        return neg_arc_3(k, flip, 2 * x - 3 * k)
    else:
        return 2 * k + 4


def t_step(k: int) -> dict[int, int]:
    q = 2 * k + 1
    r0 = q % 3
    return {0: q, 1: r0, 2: r0 + 3}


# ---------------------------------------------------------------------------
# Family T_{5q} (Constructive5.lean)
# ---------------------------------------------------------------------------

def neg_arc_5(k: int, v: int) -> int:
    q = 2 * k + 1
    if 5 * v < q:
        return q - 5 * v
    elif 5 * v < 2 * q:
        return 2 * q - 5 * v
    else:
        return 3 * q - 5 * v


def G5(k: int, e: bool, x: int) -> int:
    if x <= k:
        if 2 * x < k:
            return 5 * (k - 2 * x)
        elif x == (k + 1) // 2:
            return (3 * k - 1) if e else (k - 2)
        else:
            return neg_arc_5(k, 2 * x - (k + 1))
    elif 2 * x <= 3 * k:
        return 5 * (3 * k + 1 - 2 * x)
    elif x < 2 * k:
        return neg_arc_5(k, 2 * x - 3 * k)
    else:
        return 2 * k + 6


def s_arc(k: int) -> dict[int, int]:
    return {
        0: 3 * k + 4,
        1: 2 * k + 1,
        2: 2 * k + 11,
        3: 4 * k - 3,
        4: 4 * k + 2,
    }


# ---------------------------------------------------------------------------
# Unified Family T_{pq}, 7 <= p < q (ConstructivePQ.lean)
# ---------------------------------------------------------------------------

def neg_arc_L(m: int, k: int, v: int) -> int:
    return (2 * k + 1) - ((2 * m + 1) * v) % (2 * k + 1)


def GL(m: int, k: int, e: bool, x: int) -> int:
    if x <= k:
        if 2 * x < k:
            return (2 * m + 1) * (k - 2 * x)
        elif x == (k + 1) // 2:
            return (3 * k - m + 1) if e else (k - m)
        else:
            return neg_arc_L(m, k, 2 * x - (k + 1))
    elif 2 * x <= 3 * k:
        return (2 * m + 1) * (3 * k + 1 - 2 * x)
    elif x < 2 * k:
        return neg_arc_L(m, k, 2 * x - 3 * k)
    else:
        return (2 * k + 1) + (2 * m + 1)


def neg_arc_S(m: int, k: int, v: int) -> int:
    return 2 * (2 * k + 1) + ((2 * m + 1) - ((v + 2) * (2 * k + 1)) % (2 * m + 1))


def r_jump_m(m: int, k: int) -> int:
    return ((m - 2) * (2 * k + 1)) % (2 * m + 1)


def GS(m: int, k: int, f: bool, y: int) -> int:
    if y <= m:
        if 2 * y < m:
            return (2 * k + 1) * (m - 2 * y)
        elif y == (m + 1) // 2:
            base = 2 * (2 * k + 1) + r_jump_m(m, k)
            return (base - (2 * m + 1)) if f else base
        else:
            return neg_arc_S(m, k, 2 * y - (m + 1))
    elif 2 * y <= 3 * m:
        return (2 * k + 1) * (3 * m + 1 - 2 * y)
    elif y < 2 * m:
        return neg_arc_S(m, k, 2 * y - 3 * m)
    else:
        return 2 * (2 * k + 1) + ((2 * m + 1) - (2 * k + 1) % (2 * m + 1))


# ---------------------------------------------------------------------------
# Verification helpers
# ---------------------------------------------------------------------------

def check_full_ham_cycle(n: int, d: int, step_by_mod: dict[int, int]) -> None:
    seen = set()
    cur = 0
    for _ in range(n):
        assert cur not in seen, f"Premature repeat at {cur} for n={n}, d={d}"
        seen.add(cur)
        s = step_by_mod[cur % d]
        assert 1 <= s <= (n - 1) // 2
        cur = (cur + s) % n
    assert cur == 0 and len(seen) == n


def verify_T3_walk(k: int) -> None:
    q = 2 * k + 1
    cur = 0
    visited = []
    for t in range(q):
        assert cur == P(k, t)
        visited.append(cur)
        cur = T3(k, cur)
    assert cur == 0 and set(visited) == set(range(q))


def verify_T3q(q: int) -> None:
    k = (q - 1) // 2
    n = 3 * q
    lim = (n - 1) // 2
    r0 = q % 3
    verify_T3_walk(k)

    ts = t_step(k)
    t_vals = list(ts.values())
    assert len(set(t_vals)) == 3 and all(1 <= v <= lim for v in t_vals)
    assert math.gcd(sum(t_vals), n) == 3

    s_false = sum(G3(k, False, x) for x in range(q))
    if k in (5, 6):
        assert s_false % 3 != 0
        chosen_flip = False
    else:
        s_true = sum(G3(k, True, x) for x in range(q))
        assert s_false == s_true + q
        chosen_flip = False if s_false % 3 != 0 else True

    vals = [G3(k, chosen_flip, x) for x in range(q)]
    assert all(1 <= v <= lim for v in vals)
    assert len(set(vals)) == q
    assert set(vals).isdisjoint(set(t_vals))
    for x in range(q):
        assert (vals[x] + 3 * x) % q == (3 * T3(k, x)) % q
    covered = set(vals) | set(t_vals)
    for a in range(1, lim + 1):
        if math.gcd(a, n) > 1:
            assert a in covered
    assert math.gcd(sum(vals), n) == q
    if q <= 47:
        check_full_ham_cycle(n, q, {(3 * x) % q: vals[x] for x in range(q)})
        check_full_ham_cycle(n, 3, ts)


def verify_T5q(q: int) -> None:
    k = (q - 1) // 2
    n = 5 * q
    lim = (n - 1) // 2
    verify_T3_walk(k)

    sa = s_arc(k)
    s_vals = list(sa.values())
    assert len(set(s_vals)) == 5 and all(q <= v <= lim and v % 5 != 0 for v in s_vals)
    step_5 = {(q * y) % 5: sa[y] for y in range(5)}
    cur = 0
    orb = []
    for _ in range(5):
        orb.append(cur)
        cur = (cur + step_5[cur]) % 5
    assert cur == 0 and set(orb) == {0, 1, 2, 3, 4}
    assert sum(s_vals) == 15 * (k + 1) and math.gcd(sum(s_vals), n) == 5

    s_false = sum(G5(k, False, x) for x in range(q))
    s_true = sum(G5(k, True, x) for x in range(q))
    assert s_true == s_false + q
    chosen_e = False if s_false % 5 != 0 else True

    vals = [G5(k, chosen_e, x) for x in range(q)]
    assert all(1 <= v <= lim for v in vals)
    assert len(set(vals)) == q
    assert set(vals).isdisjoint(set(s_vals))
    for x in range(q):
        assert (vals[x] + 5 * x) % q == (5 * T3(k, x)) % q
    covered = set(vals) | set(s_vals)
    for a in range(1, lim + 1):
        if math.gcd(a, n) > 1:
            assert a in covered
    assert math.gcd(sum(vals), n) == q
    if q <= 47:
        check_full_ham_cycle(n, q, {(5 * x) % q: vals[x] for x in range(q)})
        check_full_ham_cycle(n, 5, step_5)


def verify_Tpq(p: int, q: int) -> None:
    m = (p - 1) // 2
    k = (q - 1) // 2
    n = p * q
    lim = (n - 1) // 2

    sfL = sum(GL(m, k, False, x) for x in range(q))
    stL = sum(GL(m, k, True, x) for x in range(q))
    assert stL == sfL + q
    e = False if sfL % p != 0 else True
    valsL = [GL(m, k, e, x) for x in range(q)]
    assert all(1 <= v <= lim for v in valsL)
    assert len(set(valsL)) == q
    for x in range(q):
        assert (valsL[x] + p * x) % q == (p * T3(k, x)) % q
    assert math.gcd(sum(valsL), n) == q

    sfS = sum(GS(m, k, False, y) for y in range(p))
    stS = sum(GS(m, k, True, y) for y in range(p))
    assert sfS == stS + p
    f = False if sfS % q != 0 else True
    valsS = [GS(m, k, f, y) for y in range(p)]
    assert all(1 <= v <= lim for v in valsS)
    assert len(set(valsS)) == p
    for y in range(p):
        assert (valsS[y] + q * y) % p == (q * T3(m, y)) % p
    assert math.gcd(sum(valsS), n) == p

    assert set(valsL).isdisjoint(set(valsS))
    cov = set(valsL) | set(valsS)
    for a in range(1, lim + 1):
        if math.gcd(a, n) > 1:
            assert a in cov

    if p <= 19 and q <= 31:
        check_full_ham_cycle(n, q, {(p * x) % q: valsL[x] for x in range(q)})
        check_full_ham_cycle(n, p, {(q * y) % p: valsS[y] for y in range(p)})


def verify_sporadic_claims() -> None:
    assert [a for a in range(1, 8) if a % 3 == 2] == [2, 5]
    assert [a for a in range(1, 11) if a % 3 == 1 and a != 7] == [1, 4, 10]
    assert sum(range(1, 11)) == 55 and 55 % 7 == 6
    for s1, s2 in [(1, 4), (1, 10), (4, 10)]:
        assert (s1 + s2) % 7 != 6
    assert (7 + 4 + 10) % 21 == 0


def main() -> int:
    verify_sporadic_claims()

    primes_3q = [q for q in range(11, 500) if is_prime(q)]
    for q in primes_3q:
        verify_T3q(q)

    primes_5q = [q for q in range(7, 500) if is_prime(q)]
    for q in primes_5q:
        verify_T5q(q)

    primes_pq = [p for p in range(7, 150) if is_prime(p)]
    pq_count = 0
    for i, p in enumerate(primes_pq):
        for q in primes_pq[i + 1 :]:
            verify_Tpq(p, q)
            pq_count += 1

    print(
        f"ALL CHECKS PASSED: sporadic T_15/T_21 OK; "
        f"T_{{3q}} verified for all {len(primes_3q)} primes (11 <= q < 500); "
        f"T_{{5q}} verified for all {len(primes_5q)} primes (7 <= q < 500); "
        f"T_{{pq}} verified for all {pq_count} prime pairs (7 <= p < q < 150)."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
