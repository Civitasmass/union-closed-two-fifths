#!/usr/bin/env python3
"""Generate Lean 4 BandV4 certificate modules C6V4/CertGroup0..11.lean + C6V4/CertCover.lean from c6_v4_rows.json.gz."""
import argparse
import gzip
import json
import math
import os
from pathlib import Path

UNIT = 10**21
DEN = 10**19
G = 10**13
M = 10**16
TICKS = 10**12
RHO_DEN = 10**10
S_GRID = 5999890000000


def h_float(x: float) -> float:
    return -x * math.log(x) - (1.0 - x) * math.log1p(-x) if 0.0 < x < 1.0 else 0.0


def reduced_log(a: int, b: int) -> int:
    u, v = a - b, a + b
    p = UNIT * u // v
    total = 0
    for j in range(1, 50, 2):
        total += 2 * (p // j)
        p = p * u * u // (v * v)
    return total


LOG2 = reduced_log(2, 1)


def log_lo(a: int, b: int) -> int:
    assert a > 0 and b > 0
    k = a.bit_length() - b.bit_length()
    a <<= max(0, -k)
    b <<= max(0, k)
    if a < b:
        a *= 2
        k -= 1
    assert b <= a <= 2 * b
    return reduced_log(a, b) + k * LOG2 + min(0, k) * 150


def hb_lo(x: int, n: int) -> int:
    if x == 0 or x == n:
        return 0
    return x * log_lo(n, x) + (n - x) * log_lo(n, n - x)


def products(R):
    n = sum(R)
    a, b, c, d = [R[0] + x for x in R[1:5]]
    e, f, g, h = n - a, n - b, n - c, n - d
    return (a * b * c * d, a * f * g * h, e * b * g * h, e * f * c * h, e * f * g * d, e * f * g * h)


def compute_secondary_witnesses(A, C, r0):
    a0, a1 = A
    c0, c1 = C
    assert a0**8 + c0**8 <= TICKS**8
    assert 0 < 2 * r0 < RHO_DEN and a0 > 0 and a1 > 0 and c0 > 0 and c1 > 0
    assert c0 * c1 <= TICKS**2
    D_sec = RHO_DEN + r0
    Dm = TICKS * TICKS * D_sec
    wm = [a0 * a1 * D_sec, c0 * c1 * r0, c0 * c1 * r0, 1, 1, c0 * c1 * (RHO_DEN - r0)]
    Ds = Dm * D_sec
    ws = [
        a1 * a1 * D_sec * D_sec,
        c1 * c1 * r0 * r0,
        c1 * c1 * r0 * r0,
        c1 * c1 * r0 * r0,
        c1 * c1 * r0 * r0,
        c1 * c1 * (RHO_DEN - r0) * (RHO_DEN + 3 * r0),
    ]
    out = []
    for w, D in [(wm, Dm), (ws, Ds)]:
        rho = [max(1, x * DEN // D) for x in w]
        for _ in range(250):
            g = products(rho)
            rho = [max(1, round((x / D) * (b**0.25))) for x, b in zip(w, g)]
            s = sum(rho)
            rho = [max(1, a * DEN // s) for a in rho]
        g = products(rho)
        assert all(x**4 * p <= (r * D) ** 4 for x, r, p in zip(w, rho, g)), (A, C, r0, w, rho)
        out.append(rho)
    return out[0], out[1]


def build_band_dict(row):
    lo, hi, nodes, Pr, V, mixes, tags, mask, mode, kap, r0, A, C = row
    isH = mode == "H"
    K = len(nodes)
    eLo = [hb_lo(x, G) for x in nodes]
    tangents = []
    err = [0] * K
    for j in range(K - 1):
        x, y = nodes[j], nodes[j + 1]
        t = round(M / (1.0 + math.exp((h_float(y / G) - h_float(x / G)) * G / (y - x))))
        assert 0 < t < M
        tangents.append(t)
        lt = log_lo(t, M)
        lmt = log_lo(M - t, M)
        g1 = -x * lt - (G - x) * lmt - eLo[j]
        g2 = -y * lt - (G - y) * lmt - eLo[j + 1]
        assert g1 >= 0 and g2 >= 0
        if g1 > err[j]:
            err[j] = g1
        if g2 > err[j + 1]:
            err[j + 1] = g2
    if isH:
        secMix, secSpec = compute_secondary_witnesses(A, C, r0)
    else:
        secMix, secSpec = [], []

    uniq_tags = sorted(set(tags))
    tag_map = {t: i for i, t in enumerate(uniq_tags)}
    tag_idx = [tag_map[t] for t in tags]

    mix_start = [0]
    mix_k = []
    mix_w = []
    for mx in mixes:
        for pos in range(0, len(mx), 2):
            mix_k.append(mx[pos])
            mix_w.append(mx[pos + 1])
        mix_start.append(len(mix_k))

    return {
        "lo": lo,
        "hi": hi,
        "isH": isH,
        "kap": kap,
        "r0": r0,
        "A0": A[0],
        "A1": A[1],
        "C0": C[0],
        "C1": C[1],
        "secRhoMix": secMix,
        "secRhoSpec": secSpec,
        "nodes": nodes,
        "tangents": tangents,
        "err": err,
        "priceA": Pr[0],
        "priceF": Pr[1],
        "priceG": Pr[2],
        "v0": [v[0] for v in V],
        "v1": [v[1] for v in V],
        "v2": [v[2] for v in V],
        "v3": [v[3] for v in V],
        "mask": [bool(m) for m in mask],
        "uniqTags": uniq_tags,
        "tagIdx": tag_idx,
        "mixStart": mix_start,
        "mixK": mix_k,
        "mixW": mix_w,
    }


def fmt_str(vals, is_bool=False):
    if not vals:
        return '""'
    if is_bool:
        s = "".join("1" if x else "0" for x in vals)
    else:
        s = ",".join(str(x) for x in vals)
    return '"' + s + '"'


def fmt_band_def(idx: int, b: dict) -> str:
    return "\n".join(
        [
            f"def band{idx} : BandV4 := mkBandV4",
            f"  {b['lo']} {b['hi']} {'true' if b['isH'] else 'false'} {b['kap']} {b['r0']} {b['A0']} {b['A1']} {b['C0']} {b['C1']}",
            f"  {fmt_str(b['secRhoMix'])}",
            f"  {fmt_str(b['secRhoSpec'])}",
            f"  {fmt_str(b['nodes'])}",
            f"  {fmt_str(b['tangents'])}",
            f"  {fmt_str(b['err'])}",
            f"  {fmt_str(b['priceA'])}",
            f"  {fmt_str(b['priceF'])}",
            f"  {fmt_str(b['priceG'])}",
            f"  {fmt_str(b['v0'])}",
            f"  {fmt_str(b['v1'])}",
            f"  {fmt_str(b['v2'])}",
            f"  {fmt_str(b['v3'])}",
            f"  {fmt_str(b['mask'], is_bool=True)}",
            f"  {fmt_str(b['uniqTags'])}",
            f"  {fmt_str(b['tagIdx'])}",
            f"  {fmt_str(b['mixStart'])}",
            f"  {fmt_str(b['mixK'])}",
            f"  {fmt_str(b['mixW'])}",
        ]
    )


def emit_bench(rows, out_path: Path, indices):
    parts = [
        "import C6V4Exec",
        "",
        "open C6V4",
        "",
    ]
    for idx in indices:
        b = build_band_dict(rows[idx])
        parts.append(fmt_band_def(idx, b))
        parts.append("")
        parts.append(f"theorem bench_band{idx}_ok : checkBandV4 logTab4096 band{idx} = true := by native_decide")
        parts.append("")
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text("\n".join(parts))
    print(f"Wrote benchmark file {out_path} for bands {indices}")


def balanced_partition(weights, k):
    """Exact DP min-max contiguous partition of `weights` into `k` non-empty ranges `(lo, hi)`."""
    n = len(weights)
    pref = [0] * (n + 1)
    for i, w in enumerate(weights):
        pref[i + 1] = pref[i] + w
    INF = 10**30
    dp = [[INF] * (n + 1) for _ in range(k + 1)]
    split = [[0] * (n + 1) for _ in range(k + 1)]
    dp[0][0] = 0
    for g in range(1, k + 1):
        for i in range(g, n + 1):
            for j in range(g - 1, i):
                cost = max(dp[g - 1][j], pref[i] - pref[j])
                if cost < dp[g][i]:
                    dp[g][i] = cost
                    split[g][i] = j
    ranges = []
    cur = n
    for g in range(k, 0, -1):
        prev = split[g][cur]
        ranges.append((prev, cur))
        cur = prev
    ranges.reverse()
    return ranges


def emit_groups(rows, out_dir: Path, n_groups: int = 12):
    assert len(rows) == 64
    all_bs = [build_band_dict(r) for r in rows]
    for i in range(len(all_bs) - 1):
        assert all_bs[i]["hi"] == all_bs[i + 1]["lo"], (i, all_bs[i]["hi"], all_bs[i + 1]["lo"])
    weights = [
        (len(b["v0"]) * (len(b["v0"]) + 1) // 2) * (3 if b["isH"] else 1)
        for b in all_bs
    ]
    ranges = balanced_partition(weights, n_groups)

    group_bounds = []
    for g, (lo_idx, hi_idx) in enumerate(ranges):
        bs = all_bs[lo_idx:hi_idx]
        w_sum = sum(weights[lo_idx:hi_idx])
        lines = [
            "/-",
            "Copyright (c) 2026 Jing Qian. All rights reserved.",
            "Released under MIT license as described in the file LICENSE.",
            "-/",
            "module",
            "",
            "public import C6V4.BandVerify",
            "public meta import C6V4Exec",
            "",
            f"/-! Auto-generated BandV4 certificate group {g} (bands {lo_idx}..{hi_idx - 1}, {w_sum:,} vertex pairs).",
            "Contains `native_decide` exclusively for executing the pure-integer `checkBandV4` verifier.",
            "-/",
            "",
            "@[expose] public section",
            "",
            "namespace C6V4",
            "",
        ]
        for k, b in enumerate(bs):
            idx = lo_idx + k
            lines.append(fmt_band_def(idx, b))
            lines.append("")
            lines.append(
                f"theorem band{idx}_ok : checkBandV4 logTab4096 band{idx} = true := by native_decide"
            )
            lines.append("")

        g_lo = bs[0]["lo"]
        g_hi = bs[-1]["hi"]
        group_bounds.append((g, g_lo, g_hi))
        lines.append(
            f"theorem group{g}_sound {{n : ℕ}} (μ : FinDist (Word n)) (i : Fin n)"
        )
        lines.append("    (hm : s_v4 ≤ (μ.map (fun w => w i)).p false)")
        lines.append(f"    (hlo : ({g_lo} : ℝ) / (TICKS_V4 : ℝ) ≤ e_site μ i)")
        lines.append(f"    (hhi : e_site μ i ≤ ({g_hi} : ℝ) / (TICKS_V4 : ℝ)) :")
        lines.append("    delta_v4 * e_site μ i ≤ S_site_v4 μ i := by")
        indent = "  "
        for k in range(len(bs) - 1):
            idx = lo_idx + k
            mid = bs[k]["hi"]
            lines.append(f"{indent}by_cases h{k} : e_site μ i ≤ ({mid} : ℝ) / (TICKS_V4 : ℝ)")
            lines.append(
                f"{indent}· exact bandV4_sound band{idx} band{idx}_ok μ i hm hlo h{k}"
            )
            lines.append(f"{indent}· have hlo : ({mid} : ℝ) / (TICKS_V4 : ℝ) ≤ e_site μ i := le_of_not_ge h{k}")
            indent += "  "
        last_idx = hi_idx - 1
        lines.append(f"{indent}exact bandV4_sound band{last_idx} band{last_idx}_ok μ i hm hlo hhi")
        lines.append("")
        lines.append("end C6V4")
        lines.append("")
        out_file = out_dir / f"CertGroup{g}.lean"
        out_file.write_text("\n".join(lines))
        print(
            f"Wrote {out_file} (bands {lo_idx}..{hi_idx - 1}, {w_sum:,} pairs, [{g_lo}, {g_hi}], {len(lines)} lines)"
        )

    # Pure-kernel stitching across all groups (zero native_decide)
    cov_lines = [
        "/-",
        "Copyright (c) 2026 Jing Qian. All rights reserved.",
        "Released under MIT license as described in the file LICENSE.",
        "-/",
        "module",
        "",
    ]
    for g in range(n_groups):
        cov_lines.append(f"public import C6V4.CertGroup{g}")
    cov_lines += [
        "",
        f"/-! Pure-kernel cover theorem stitching all {n_groups} certificate groups across the 64 bands. -/",
        "",
        "@[expose] public section",
        "",
        "namespace C6V4",
        "",
        f"theorem all_bands_v4_sound {{n : ℕ}} (μ : FinDist (Word n)) (i : Fin n)",
        "    (hm : s_v4 ≤ (μ.map (fun w => w i)).p false)",
        f"    (hlo : ({group_bounds[0][1]} : ℝ) / (TICKS_V4 : ℝ) ≤ e_site μ i)",
        f"    (hhi : e_site μ i ≤ ({group_bounds[-1][2]} : ℝ) / (TICKS_V4 : ℝ)) :",
        "    delta_v4 * e_site μ i ≤ S_site_v4 μ i := by",
    ]
    indent = "  "
    for g in range(n_groups - 1):
        mid = group_bounds[g][2]
        assert mid == group_bounds[g + 1][1]
        cov_lines.append(f"{indent}by_cases hg{g} : e_site μ i ≤ ({mid} : ℝ) / (TICKS_V4 : ℝ)")
        cov_lines.append(f"{indent}· exact group{g}_sound μ i hm hlo hg{g}")
        cov_lines.append(f"{indent}· have hlo : ({mid} : ℝ) / (TICKS_V4 : ℝ) ≤ e_site μ i := le_of_not_ge hg{g}")
        indent += "  "
    cov_lines.append(f"{indent}exact group{n_groups - 1}_sound μ i hm hlo hhi")
    cov_lines += ["", "end C6V4", ""]
    cov_file = out_dir / "CertCover.lean"
    cov_file.write_text("\n".join(cov_lines))
    print(f"Wrote {cov_file} covering [{group_bounds[0][1]}, {group_bounds[-1][2]}] across {n_groups} groups")


def main():
    lean_dir = Path(__file__).resolve().parents[1]
    ap = argparse.ArgumentParser()
    ap.add_argument(
        "--cert",
        default=str(lean_dir.parent / "cert" / "c6_v4_rows.json.gz"),
    )
    ap.add_argument("--bench", nargs="*", type=int, help="Emit benchmark file for band indices")
    ap.add_argument("--bench-out", default=str(lean_dir / "BenchCheck.lean"))
    ap.add_argument("--emit", action="store_true", help="Emit C6V4/CertGroup0..11.lean + C6V4/CertCover.lean")
    ap.add_argument("--groups", type=int, default=12)
    ap.add_argument("--out-dir", default=str(lean_dir / "C6V4"))
    args = ap.parse_args()

    rows = json.load(gzip.open(args.cert))
    if args.bench:
        emit_bench(rows, Path(args.bench_out), args.bench)
    if args.emit:
        emit_groups(rows, Path(args.out_dir), n_groups=args.groups)


if __name__ == "__main__":
    main()
