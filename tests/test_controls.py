"""Independent 55-digit Decimal cross-checks and negative controls for verify.py."""
import copy
import math
import random
import subprocess
import sys
from decimal import Decimal, getcontext
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
import verify as m

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

getcontext().prec = 55


def dlog(num, den):
    return (Decimal(num) / Decimal(den)).ln()


def check_directed_logs():
    rng = random.Random(20261214)
    pairs = [
        (1, 1), (2, 1), (1, 2), (3, 2), (2, 3),
        (10**19, 10**19 - 1), (10**19 - 1, 10**19),
        (1, 10**38), (10**38, 1), (1, 10**16), (10**16, 1),
        (4096, 4097), (4097, 4096), (8191, 4096), (4096, 8191),
        (2**60 - 1, 1), (1, 2**60 - 1),
    ]
    for _ in range(300):
        pairs.append((rng.randint(1, 10**25), rng.randint(1, 10**25)))
    for a, b in pairs:
        exact = dlog(a, b) * Decimal(m.UNIT)
        assert Decimal(m.log_lo(a, b)) <= exact
        assert Decimal(m.quicklog(a, b)) <= exact
    print(f"[PASS] 55-digit directed-log audit ({len(pairs)} pairs)")


def check_eq13_exact(rows):
    checked = 0
    min_margin = Decimal("1e9")
    for ridx, row in enumerate(rows):
        lo, hi, nodes, P, V, mixes, tags, mask, mode, kap, r0, A, C = row
        v = Q(r0, 10**10)
        rho = Decimal(r0) / Decimal(10**10)
        tvec = [None, rho, rho, Decimal(1) - Decimal(2) * rho]
        psi = [Decimal(0), Decimal(1) / Decimal(4), Decimal(1) / Decimal(4), Decimal(-3) / Decimal(4)]
        if mode == "L":
            B_d = Decimal(3112) / Decimal(3964)
            a_d = Decimal(0)
            goods = (0,)
        else:
            B_d = Decimal(778) / Decimal(1000)
            a_d = Decimal(36) / Decimal(1000)
            goods = (0, 1)
        kap_d = Decimal(kap) / Decimal(10**6)
        for good in goods:
            vec, F, Bi, Ti, Ni = m.factors(V, mode, good, A, C, v, kap)
            one, two, three = F[:3]
            beta_d = B_d - Decimal(2) * a_d * Decimal(good)
            AI = Decimal(A[good]) / Decimal(m.TICKS)
            CI = Decimal(C[good]) / Decimal(m.TICKS)
            idxs = [j for j in range(len(V)) if (not good) or mask[j]]
            sample = idxs[:5] + idxs[-5:] if len(idxs) > 10 else idxs
            for j in sample:
                for k in sample:
                    if k > j or mask[j] * mask[k] != good:
                        continue
                    x, y, z, t = vec[j]
                    p, q, r, s = vec[k]
                    tag = m.upper_exp(m.ceildiv(Bi * tags[j] * tags[k] * m.UNIT, Ti * m.M * m.M))
                    common = tag * one
                    last = tag * (two * (t * (q + r) + (y + z) * s) + three * t * s)
                    w_code = [
                        Decimal(x * p) / Decimal(m.D2),
                        Decimal(m.ceildiv(y * q * common, m.D2)) / Decimal(m.D2),
                        Decimal(m.ceildiv(y * r * common, m.D2)) / Decimal(m.D2),
                        Decimal(m.ceildiv(z * q * common, m.D2)) / Decimal(m.D2),
                        Decimal(m.ceildiv(z * r * common, m.D2)) / Decimal(m.D2),
                        Decimal(m.ceildiv(last, m.D2)) / Decimal(m.D2),
                    ]
                    xv = [Decimal(u) / Decimal(m.M) for u in V[j]]
                    yv = [Decimal(u) / Decimal(m.M) for u in V[k]]
                    sj = Decimal(tags[j]) / Decimal(m.M)
                    sk = Decimal(tags[k]) / Decimal(m.M)
                    if mode == "L":
                        k0_true = xv[0] * yv[0]
                        def kdf(d, f):
                            return xv[d] * yv[f] * (sj * sk).exp()
                    else:
                        k0_true = xv[0] * yv[0] * ((-Decimal(2) * a_d / B_d) * AI.ln()).exp()
                        def kdf(d, f):
                            ind = Decimal(1) if (d in (1, 2) and f in (1, 2)) else Decimal(0)
                            num = (
                                B_d * (xv[d] * yv[f]).ln()
                                + B_d * sj * sk
                                + kap_d * Decimal(good) * psi[d] * psi[f]
                                - Decimal(2) * a_d * CI.ln()
                                - (a_d / Decimal(2)) * ind * (AI / CI).ln()
                                - Decimal(2) * a_d * Decimal(good) * (tvec[d] * tvec[f]).ln()
                            )
                            return (num / beta_d).exp()
                    w_true = [
                        k0_true,
                        kdf(1, 1), kdf(1, 2), kdf(2, 1), kdf(2, 2),
                        kdf(1, 3) + kdf(2, 3) + kdf(3, 1) + kdf(3, 2) + kdf(3, 3),
                    ]
                    for wc, wt in zip(w_code, w_true):
                        assert wc >= wt, (ridx, mode, good, j, k, wc, wt)
                        rel = (wc - wt) / wt
                        if rel < min_margin:
                            min_margin = rel
                    checked += 1
    print(f"[PASS] 55-digit eq. (13) upper-bound audit ({checked} pairs, min_rel_margin=+{min_margin:.3e})")


def check_eq12_independent(rows):
    def hb_f(x):
        return 0.0 if x <= 0.0 or x >= 1.0 else -x * math.log(x) - (1 - x) * math.log(1 - x)

    total = 0
    min_slack = 1e9
    for ridx, row in enumerate(rows):
        L, U, nodes, P, V, mixes, tags, mask, mode, kap, r0, A, C = row
        lo, hi = L / 1e12, U / 1e12
        c = 0.991 if mode == "L" else 1.0
        b = 0.778 / c
        dstar = (3 * 0.778 - 1) / c
        xs = [u / 1e13 for u in nodes]
        hs = [hb_f(u) for u in xs]
        errs = [0.0] * len(xs)
        for j in range(len(xs) - 1):
            x, y = xs[j], xs[j + 1]
            slope = (hs[j + 1] - hs[j]) / (y - x)
            t_star = 1.0 / (1.0 + math.exp(slope))
            g = hb_f(t_star) - (hs[j] + slope * (t_star - x))
            errs[j] = max(errs[j], g)
            errs[j + 1] = max(errs[j + 1], g)
        a, f, gp = [[z / 1e16 for z in vals] for vals in P]
        assert min(a + f + gp) >= 0.0
        both = [v for p, i, j, k in V for v in ([p, i, j, k], [p, j, i, k])]
        for idx, (i, j) in enumerate(combinations_with_replacement(range(len(xs)), 2)):
            mix = mixes[idx]
            assert len({mask[k // 2] for k in mix[::2]}) == 1
            vec = [sum(both[k][z] * w for k, w in zip(mix[::2], mix[1::2])) / 1e32 for z in range(4)]
            x, y = xs[i], xs[j]
            probs = [x * y, x * (1 - y), (1 - x) * y, (1 - x) * (1 - y)]
            logs = sum(pr * math.log(v) for pr, v in zip(probs, vec) if pr > 0)
            C_ij = a[i] * (y - 0.599989) + f[i] * (hs[j] + errs[j] - lo) + gp[i] * (hi - hs[j])
            C_ji = a[j] * (x - 0.599989) + f[j] * (hs[i] + errs[i] - lo) + gp[j] * (hi - hs[i])
            lhs = 2 * b * logs + 0.5 * dstar * (hs[i] + hs[j]) - 0.5 * (4 * b - dstar) * (errs[i] + errs[j]) - C_ij - C_ji
            req = 2e-7 * hi / c
            slack = (lhs - req) / hi
            if slack < min_slack:
                min_slack = slack
            assert lhs >= req - 1e-13, (ridx, i, j, lhs, req)
            total += 1
    print(f"[PASS] Independent eq. (12) price check ({total} node pairs, min_rel_slack=+{min_slack:.3e})")


def expect_fail(fn, label):
    try:
        fn()
    except AssertionError:
        return
    raise RuntimeError(f"Negative control FAILED to reject: {label}")


def check_negative_controls(rows):
    # 1. Partial selected=set() returns 0 (not full pair count)
    assert m.tablecheck(rows[0], selected=set()) == 0

    # 2. Corrupted price (negative price)
    r = copy.deepcopy(rows[0])
    r[3][0][0] = -1
    expect_fail(lambda: m.checkrow(r, check=False), "negative price")

    # 3. Corrupted primary vector (inflated vertex entry fails check6)
    r = copy.deepcopy(rows[63])
    r[4][0][3] = int(r[4][0][3] * 1.5)
    expect_fail(lambda: m.tablecheck(r, selected={(0, 0)}), "inflated primary vector")

    # 4. Corrupted tag (inflated tag fails check6)
    r = copy.deepcopy(rows[0])
    r[6][0] = 2 * 10**16
    expect_fail(lambda: m.tablecheck(r, selected={(0, 0)}), "inflated tag")

    # 5. Corrupted secondary vector (violates C0*C1 < 1 or special self-test)
    r = copy.deepcopy(rows[63])
    r[12][1] = int(r[12][1] * 1.1)
    expect_fail(lambda: m.tablecheck(r, selected=set()), "inflated secondary C1")

    # 6. Corrupted mixture (mixing two distinct flags in H row)
    r = copy.deepcopy(rows[63])
    i0 = r[7].index(0)
    i1 = r[7].index(1)
    r[5][0] = [2 * i0, m.M // 2, 2 * i1, m.M - m.M // 2]
    expect_fail(lambda: m.checkrow(r, check=False), "mixed flags in single mixture")

    # 7. Running verify.py with -O must fail
    proc = subprocess.run([sys.executable, "-B", "-O", str(ROOT / "verify.py")], capture_output=True, text=True)
    assert proc.returncode != 0 and "Assertions must be enabled" in proc.stderr
    print("[PASS] All 7 negative controls rejected as required")


def main():
    rows = m.load_rows()
    assert len(rows) == 64
    check_directed_logs()
    check_eq13_exact(rows)
    check_eq12_independent(rows)
    check_negative_controls(rows)
    print("ALL INDEPENDENT CONTROLS PASS")


if __name__ == "__main__":
    main()
