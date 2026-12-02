"""wcs_check.py -- independent check of the computational claims in
"A fifth starting sequence for weakly consecutive sequences".

For every k <= KMAX (default 1500) it
  * enumerates all WCS of length k by the slice recursion (Prop. 8),
    cross-checked against a brute-force search from the raw definition
    for k <= BRUTE_MAX;
  * checks the enumeration against Table 2 of Garrison-Seiler-Knowles;
  * builds C(k) from SS1-SS5 by closure under the three rules and checks
    that it equals the set of WCS (Conjecture 6);
  * checks the uniqueness clause (|C(k)| = number of formal rule
    applications) and lists where it fails;
  * lists the k where SS1-SS4 alone fail and checks each time that exactly
    the SS5 family is missing;
  * checks the three bulleted claims of Theorem 7
    (GSK Conjectures 5.2, 5.3, 5.4);
  * writes N(k) to N_values.csv.
Exits with status 1 if any result differs from the paper.

Usage: python3 wcs_check.py [KMAX]      (pure stdlib)
"""
import sys, itertools, time
from collections import defaultdict

KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 1500

def sieve(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** .5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return s
ISP = sieve(4 * KMAX + 10)
PRIMES = [i for i in range(len(ISP)) if ISP[i]]

# ---------- enumeration via Prop 8 ----------
WCS = {1: [(1,)]}            # length -> list of tuples (sigma(1..k))
INDEX = {}                   # length -> dict (j, v) -> list of tau with tau[j]==v

def build_index(q):
    d = defaultdict(list)
    for t in WCS[q]:
        for j, v in enumerate(t):
            d[(j, v)].append(t)
    INDEX[q] = d

def enumerate_wcs(k):
    small = [p for p in PRIMES if 2 * p <= k]
    big = [p for p in PRIMES if k < 2 * p <= 2 * k]
    val = [0] * (k + 1)       # val[pos]
    pos = [0] * (k + 1)       # pos[val]
    out = []

    def place_big():
        free = [i for i in range(1, k + 1) if val[i] == 0]
        # primes in (k/2, k] plus value 1
        def rec(idx, free):
            if idx == len(big):
                assert len(free) == 1
                i = free[0]
                val[i] = 1
                out.append(tuple(val[1:]))
                val[i] = 0
                return
            q = big[idx]
            for i in free:
                if k - q + 1 <= i <= q:
                    val[i] = q
                    rec(idx + 1, [f for f in free if f != i])
                    val[i] = 0
        if len(free) == len(big) + 1:
            rec(0, free)

    def rec(pi):
        if pi == len(small):
            place_big(); return
        p = small[pi]
        q = k // p
        # residue fixed if some multiple already placed
        fixed = None
        for m in range(1, q + 1):
            if pos[p * m]:
                fixed = (pos[p * m], m); break
        if fixed:
            r = (fixed[0] - 1) % p + 1
            cands = [r]
        else:
            cands = range(1, p + 1)
        for r in cands:
            C = list(range(r, k + 1, p))
            if len(C) != q:
                continue
            if fixed:
                j0 = C.index(fixed[0])
                taus = INDEX[q].get((j0, fixed[1]), [])
            else:
                taus = WCS[q]
            for t in taus:
                ok = True; newly = []
                for j, c in enumerate(C):
                    v = p * t[j]
                    if val[c] == 0 and pos[v] == 0:
                        val[c] = v; pos[v] = c; newly.append(c)
                    elif val[c] != v or pos[v] != c:
                        ok = False; break
                if ok:
                    rec(pi + 1)
                for c in newly:
                    pos[val[c]] = 0; val[c] = 0
    rec(0)
    return out

# ---------- brute force from the raw definition ----------
def is_wcs_def(s):
    k = len(s)
    for i in range(k):
        for m in range(1, k + 1):
            if s[i] % m == 0:
                for j in range(i % m, k, m):
                    if s[j] % m:
                        return False
    return True

def brute(k):
    res = []
    s = [0] * k; used = [False] * (k + 1)
    def ok_partial(n):  # positions 0..n-1 filled; check pairs involving n-1
        i = n - 1; v = s[i]
        for j in range(n):
            d = abs(i - j)
            for a, b in ((v, s[j]), (s[j], v)):
                # m | a and m | d  =>  m | b
                for m in range(2, k + 1):
                    if a % m == 0 and d % m == 0 and b % m:
                        return False
        return True
    def rec(n):
        if n == k:
            res.append(tuple(s)); return
        for v in range(1, k + 1):
            if not used[v]:
                s[n] = v; used[v] = True
                if ok_partial(n + 1): rec(n + 1)
                used[v] = False
    rec(0)
    return res

# ---------- starting sequences and rules ----------
def ss1(k): return tuple(range(1, k + 1))
def ss2(k):
    return tuple(list(range(2, k + 1)) + [1]) if ISP[k + 1] else None
def ss3(k):
    out = []
    for p in ([k // 2] if k % 2 == 0 else []) + ([(k - 1) // 2] if k % 2 else []):
        if p >= 2 and ISP[p] and ISP[p + 2]:
            s = list(range(1, k + 1))
            s[1], s[2*p - 1] = s[2*p - 1], s[1]
            s[p - 1], s[p + 1] = s[p + 1], s[p - 1]
            out.append(tuple(s))
    return out
def ss4(k):
    if k % 2 == 0: return None
    p = (k + 1) // 2
    if not (ISP[p] and ISP[p + 2] and ISP[2*p + 1]): return None
    s = [0] * (k + 1)
    for i in range(1, k + 1): s[i] = i + 2
    s[k] = 1; s[k - 1] = 2; s[p] = p; s[p - 2] = p + 2
    return tuple(s[1:])
def ss5(k):
    if k % 2: return None
    p = k // 2
    if not (p >= 3 and ISP[p] and ISP[p + 2] and ISP[2*p + 1]): return None
    s = [0] * (k + 1)
    for i in range(1, k + 1): s[i] = i + 1
    s[1] = 2*p; s[p - 1] = p + 2; s[p + 1] = p; s[2*p - 1] = 2; s[2*p] = 1
    return tuple(s[1:])

def pp_swaps(k):
    out = []
    for p in PRIMES:
        if p > k: break
        c = 1
        while p ** c <= k:
            if k < p ** c + p ** (c - 1):
                out.append((p ** c, p ** (c - 1)))
            c += 1
    return out

def swapvals(s, a, b):
    return tuple(b if x == a else a if x == b else x for x in s)

def closure(k, start, from_ss4):
    """BFS over (sequence, set of rules applied). Rules: ('pp',a,b), ('tw',q), ('rev',)."""
    pps = pp_swaps(k)
    tws = [q for q in range(1, k - 1) if ISP[q] and ISP[q + 2] and q > -(-k // 2) and q + 2 <= k] if from_ss4 else []
    def applicable(s):
        rules = [('rev',)] + [('pp', a, b) for a, b in pps]
        for q in tws:
            # values still in SS4 positions: sigma(q-2)=q, sigma(q)=q+2
            if s[q - 3] == q and s[q - 1] == q + 2:
                rules.append(('tw', q))
            elif s[q - 3] == q + 2 and s[q - 1] == q:   # undoing the swap
                rules.append(('tw', q))
        return rules
    def apply(s, r):
        if r[0] == 'rev': return s[::-1]
        if r[0] == 'pp': return swapvals(s, r[1], r[2])
        return swapvals(s, r[1], r[1] + 2)
    seen = {frozenset(): start}
    stack = [frozenset()]
    order_dep = False
    while stack:
        R = stack.pop(); s = seen[R]
        for r in applicable(s):
            R2 = R ^ {r}
            s2 = apply(s, r)
            if R2 in seen:
                if seen[R2] != s2: order_dep = True
            else:
                seen[R2] = s2; stack.append(R2)
    return seen, order_dep

def is_pow2(n): return n > 0 and n & (n - 1) == 0

# ---------- expected values (from the paper and GSK Table 2) ----------
GSK_TABLE2 = [1,2,2,4,4,4,4,4,8,16,16,4,4,2,2,8,8,8,8,4,12,16,16,2,4,4,8,16,16,8,
              8,8,8,16,16,8,8,4,4,8,8,8,8,4,4,8,8,2,4,4,4,8,8,4,4,2,6,8,8,4,
              4,2,2,4,4,8,8,4,4,8,8,8,8,4,4,4,4,8,8,4,40,32,32,8,8,8,8,16,16,8,
              8,8,8,8,8,8,8,4,4,8]
EXPECTED_SS4_FAILS = [22, 58, 82, 358, 382, 478, 562, 838, 862, 1282, 1318]
EXPECTED_UNIQ_FAILS = [1, 2, 3, 4, 5, 6, 7, 9, 10, 11]
BRUTE_MAX = 16

def special(k):  # k = 2p-1 with p, p+2, 2p+1 prime
    p = (k + 1) // 2
    return k % 2 == 1 and ISP[p] and ISP[p + 2] and ISP[2 * p + 1]

def main():
    t0 = time.time()
    WCS.clear(); WCS[1] = [(1,)]; build_index(1)
    N = {1: 1}
    ss4_fails, uniq_fails = [], [1]   # k = 1: SS1 = SS2 and reversal is trivial
    problems = []
    for k in range(2, KMAX + 1):
        W = enumerate_wcs(k)
        Wset = set(W)
        if len(Wset) != len(W): problems.append(f'k={k}: duplicate in enumeration')
        N[k] = len(W)
        if 2 * k <= KMAX: WCS[k] = W; build_index(k)
        if k <= BRUTE_MAX and set(brute(k)) != Wset:
            problems.append(f'k={k}: enumeration differs from brute force')
        if k <= len(GSK_TABLE2) and N[k] != GSK_TABLE2[k - 1]:
            problems.append(f'k={k}: N={N[k]} but GSK Table 2 says {GSK_TABLE2[k-1]}')
        # C4(k) and C(k)
        starts4 = [(ss1(k), False)]
        if ss2(k): starts4.append((ss2(k), False))
        starts4 += [(s, False) for s in ss3(k)]
        if ss4(k): starts4.append((ss4(k), True))
        starts5 = starts4 + ([(ss5(k), False)] if ss5(k) else [])
        def build(starts):
            seqs, formal, odep = set(), 0, False
            for s, f in starts:
                seen, od = closure(k, s, f)
                odep |= od; formal += len(seen); seqs |= set(seen.values())
            return seqs, formal, odep
        C4, _, _ = build(starts4)
        C, formal, odep = build(starts5)
        if odep: problems.append(f'k={k}: a rule set gives different sequences in different orders')
        if C != Wset: problems.append(f'k={k}: C(k) != set of WCS (Conjecture 6 fails)')
        if C4 != Wset:
            ss4_fails.append(k)
            fam5 = set(closure(k, ss5(k), False)[0].values()) if ss5(k) else set()
            if Wset - C4 != fam5:
                problems.append(f'k={k}: SS1-SS4 miss something other than the SS5 family')
        if formal != len(C): uniq_fails.append(k)
        # Theorem 7 bullets
        for s in W:
            if s[0] != 1 and s[-1] != 1:
                problems.append(f'k={k}: Conj 5.2 fails for {s}'); break
            if any(2 * v < k and not (i <= v or i >= k - v + 1) for i, v in enumerate(s, 1)):
                problems.append(f'k={k}: Conj 5.3 fails for {s}'); break
        if special(k):
            if not any(is_pow2(a) and is_pow2(N[k] - a) for a in range(1, N[k])):
                problems.append(f'k={k}: N={N[k]} is not a sum of two powers of 2')
        elif not is_pow2(N[k]):
            problems.append(f'k={k}: N={N[k]} is not a power of 2')
        if k % 100 == 0:
            print(f'k={k}  {time.time() - t0:.0f}s', flush=True)
    exp_ss4 = [k for k in EXPECTED_SS4_FAILS if k <= KMAX]
    if ss4_fails != exp_ss4:
        problems.append(f'SS1-SS4 fail at {ss4_fails}, paper says {exp_ss4}')
    if uniq_fails != [k for k in EXPECTED_UNIQ_FAILS if k <= KMAX]:
        problems.append(f'uniqueness fails at {uniq_fails}, paper says {EXPECTED_UNIQ_FAILS}')
    with open('N_values.csv', 'w') as f:
        f.write('k,N\n')
        for k in sorted(N): f.write(f'{k},{N[k]}\n')
    print(f'\nk <= {KMAX}: {sum(N.values())} WCS enumerated in {time.time() - t0:.0f}s')
    print('SS1-SS4 fail at:', ss4_fails)
    print('uniqueness fails at:', uniq_fails)
    print('wrote N_values.csv')
    if problems:
        print('\nFAIL'); print('\n'.join(problems)); sys.exit(1)
    print('\nPASS: all claims of Theorem 7 and Remark 9 confirmed')

if __name__ == '__main__':
    main()
