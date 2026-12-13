#!/usr/bin/env python3
"""
Independent verification script for all constructive formulas in paper/main.tex,
checking 1-to-1 consistency with AutoMath.OpenDiscovery.{Constructive,Constructive5}
for every odd prime q < 500 (both T_{3q} and T_{5q}).

Verifies:
  1. T_3 zig-zag walk forms a single (2k+1)-cycle matching closed-form orbit P(k, t).
  2. T_{3q} (q prime, 11 <= q < 500):
     - Large block G(k, flip, x) and small block tStep(k, r) lie in [1, 3k+1].
     - Congruence G(k, flip, x) + 3x == 3 * T3(k, x) (mod q).
     - Strict modular interval ordering in residue classes 0, r0, -r0 (mod 3).
     - Injectivity of G and tStep, disjointness between G and tStep.
     - Coverage of all multiples of 3 (3, 6, ..., 3k) and q.
     - Choice of flip in {False, True} achieving gcd(sum G, 3q) = q,
       with explicit check that q in {11, 13} works with flip = False.
     - Full Hamilton cycle check on ZMod (3q) (for small primes q <= 47).
  3. T_{5q} (q prime, 7 <= q < 500):
     - Large block G5(k, e, x) and small block sArc(k, y) lie in [1, 5k+2].
     - Congruence G5(k, e, x) + 5x == 5 * T3(k, x) (mod q).
     - Injectivity of G5 and sArc, disjointness between G5 and sArc.
     - Coverage of all multiples of 5 (5, 10, ..., 5k) and q, 2q.
     - Small block 5-cycle in ZMod 5 and exact sum 15*(k+1) with gcd = 5.
     - Unified flip e in {False, True} achieving gcd(sum G5, 5q) = q for all k >= 3.
     - Full Hamilton cycle check on ZMod (5q) (for small primes q <= 47).
  4. Sporadic T_15 and T_21 sanity check (confirming paper Section 3 claims).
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
# Zig-zag walk T3 and closed-form orbit P (exact match with Constructive.lean)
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
# Family T_{3q} (exact match with Constructive.lean and paper Section 4)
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
# Family T_{5q} (exact match with Constructive5.lean and paper Section 5)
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


def check_full_ham_cycle(n: int, d: int, step_by_mod: dict[int, int]) -> None:
    """Verify x -> (x + step_by_mod[x % d]) % n is a single n-cycle on ZMod n."""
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
        assert cur == P(k, t), f"Orbit mismatch at k={k}, t={t}: {cur} != {P(k, t)}"
        visited.append(cur)
        cur = T3(k, cur)
    assert cur == 0, f"T3 did not return to 0 at k={k}"
    assert set(visited) == set(range(q)), f"T3 not surjective at k={k}"


def verify_T3q(q: int) -> None:
    k = (q - 1) // 2
    n = 3 * q
    m = (n - 1) // 2
    assert m == 3 * k + 1
    r0 = q % 3
    assert r0 in (1, 2)

    verify_T3_walk(k)

    # Small block checks
    ts = t_step(k)
    t_vals = list(ts.values())
    assert len(set(t_vals)) == 3
    assert all(1 <= v <= m for v in t_vals)
    # Check 3-cycle on ZMod 3
    cur = 0
    orb = []
    for _ in range(3):
        orb.append(cur)
        cur = (cur + ts[cur]) % 3
    assert cur == 0 and set(orb) == {0, 1, 2}
    S3 = sum(t_vals)
    assert S3 == q + 2 * r0 + 3
    assert math.gcd(S3, n) == 3

    # Check both flip = False and flip = True (flip = True only needed for k >= 8)
    s_false = sum(G3(k, False, x) for x in range(q))
    if k in (5, 6):  # q = 11, 13
        assert s_false % 3 != 0, f"Expected flip=False to work for q={q}"
        chosen_flip = False
    else:
        assert k >= 8
        s_true = sum(G3(k, True, x) for x in range(q))
        assert s_false == s_true + q, f"Flip shift failed for q={q}: {s_false} vs {s_true}"
        chosen_flip = False if s_false % 3 != 0 else True

    vals = [G3(k, chosen_flip, x) for x in range(q)]
    # 1. Range
    assert all(1 <= v <= m for v in vals), f"T3q range fail q={q}"
    # 2. Congruence G(x) + 3x == 3 * T3(x) (mod q)
    for x in range(q):
        assert (vals[x] + 3 * x) % q == (3 * T3(k, x)) % q, f"T3q congr fail q={q}, x={x}"
    # 3. Injectivity
    assert len(set(vals)) == q, f"T3q injectivity fail q={q}"
    # 4. Disjointness from small block
    assert set(vals).isdisjoint(set(t_vals)), f"T3q disjoint fail q={q}"
    # 5. Coverage of all non-units in [1, 3k+1]
    covered = set(vals) | set(t_vals)
    for a in range(1, m + 1):
        if math.gcd(a, n) > 1:
            assert a in covered, f"T3q non-unit {a} uncovered for q={q}"
    # 6. Modular interval ordering check (matches paper Section 4 proof!)
    cls_r0 = sorted(v for v in vals if v % 3 == r0)
    assert all(v > r0 + 3 for v in cls_r0)
    assert q not in cls_r0
    cls_neg = sorted(v for v in vals if v % 3 == (3 - r0) % 3)
    assert cls_neg[0] == k - 1
    if len(cls_neg) > 1:
        assert cls_neg[1] >= k + 5
    # 7. Sum gcd
    Sq = sum(vals)
    assert Sq % q == 0 and Sq % 3 != 0
    assert math.gcd(Sq, n) == q

    # 8. Direct Hamilton cycle verification on ZMod (3q) for small primes
    if q <= 47:
        step_q = {(3 * x) % q: vals[x] for x in range(q)}
        check_full_ham_cycle(n, q, step_q)
        check_full_ham_cycle(n, 3, ts)


def verify_T5q(q: int) -> None:
    k = (q - 1) // 2
    n = 5 * q
    m = (n - 1) // 2
    assert m == 5 * k + 2
    assert q % 5 != 0

    verify_T3_walk(k)

    # Small block checks
    sa = s_arc(k)
    s_vals = list(sa.values())
    assert len(set(s_vals)) == 5, f"T5q small block dup q={q}"
    assert all(1 <= v <= m for v in s_vals), f"T5q small block range q={q}"
    assert all(v >= q for v in s_vals), f"Expected all small block arcs >= q for q={q}"
    assert all(v % 5 != 0 for v in s_vals), f"Expected no multiple of 5 in small block for q={q}"
    # Check 5-cycle in ZMod 5 using coordinates r = q * y (mod 5)
    step_5 = {(q * y) % 5: sa[y] for y in range(5)}
    cur = 0
    orb = []
    for _ in range(5):
        orb.append(cur)
        cur = (cur + step_5[cur]) % 5
    assert cur == 0 and set(orb) == {0, 1, 2, 3, 4}
    S5 = sum(s_vals)
    assert S5 == 15 * (k + 1)
    assert math.gcd(S5, n) == 5

    # Unified flip check for ALL k >= 3
    s_false = sum(G5(k, False, x) for x in range(q))
    s_true = sum(G5(k, True, x) for x in range(q))
    assert s_true == s_false + q
    chosen_e = False if s_false % 5 != 0 else True

    vals = [G5(k, chosen_e, x) for x in range(q)]
    # 1. Range
    assert all(1 <= v <= m for v in vals), f"T5q range fail q={q}"
    # 2. Congruence G5(x) + 5x == 5 * T3(x) (mod q)
    for x in range(q):
        assert (vals[x] + 5 * x) % q == (5 * T3(k, x)) % q, f"T5q congr fail q={q}, x={x}"
    # 3. Injectivity
    assert len(set(vals)) == q, f"T5q injectivity fail q={q}"
    # 4. Disjointness from small block
    assert set(vals).isdisjoint(set(s_vals)), f"T5q disjoint fail q={q}"
    # 5. Coverage of all non-units in [1, 5k+2]
    covered = set(vals) | set(s_vals)
    for a in range(1, m + 1):
        if math.gcd(a, n) > 1:
            assert a in covered, f"T5q non-unit {a} uncovered for q={q}"
    # 6. Sum gcd
    Sq = sum(vals)
    assert Sq % q == 0 and Sq % 5 != 0
    assert math.gcd(Sq, n) == q

    # 7. Direct Hamilton cycle verification on ZMod (5q) for small primes
    if q <= 47:
        step_q = {(5 * x) % q: vals[x] for x in range(q)}
        check_full_ham_cycle(n, q, step_q)
        check_full_ham_cycle(n, 5, step_5)


def verify_sporadic_claims() -> None:
    # T_15: {1..7} cap (3Z + 2) = {2, 5} has size 2 < 3
    assert [a for a in range(1, 8) if a % 3 == 2] == [2, 5]
    # T_21: {1..10} cap (3Z + 1) \ {7} = {1, 4, 10}
    cands = [a for a in range(1, 11) if a % 3 == 1 and a != 7]
    assert cands == [1, 4, 10]
    assert sum(range(1, 11)) == 55 and 55 % 7 == 6
    pairs = [(1, 4), (1, 10), (4, 10)]
    for s1, s2 in pairs:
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

    print(
        f"ALL CHECKS PASSED: sporadic T_15/T_21 OK; "
        f"T_{{3q}} verified for all {len(primes_3q)} primes 11 <= q < 500 "
        f"(q={primes_3q[0]}..{primes_3q[-1]}); "
        f"T_{{5q}} verified for all {len(primes_5q)} primes 7 <= q < 500 "
        f"(q={primes_5q[0]}..{primes_5q[-1]})."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
