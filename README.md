# Union-closed sets conjecture: $C_6 > \frac{2}{5}$

[![Hexagon](https://img.shields.io/badge/Hexagon-2612.02008v1-2563eb)](https://hexagonmath.org/2612.02008v1)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25186499.svg)](https://doi.org/10.5281/zenodo.25186499)

For every finite union-closed family $\mathcal{F}$ with nonempty union, some element lies in at least a $C_6$ fraction of the sets in $\mathcal{F}$ (`teorth/optimizationproblems`, constant `6a`).

This repository contains the self-contained proof (`PROOF.md` and the published 12-page AMS preprint [hexagon:2612.02008v1](https://hexagonmath.org/2612.02008v1), local copy in `paper/union_closed_two_fifths.pdf`), pinned pure-integer witness file (`cert/c6_v4_rows.json.gz`), standalone Python 3.9+ exact verifier (`verify.py`), independent high-precision + negative-control test suite (`tests/test_controls.py`), and a full Lean `4.36.0` formalization (`lean/`, with all mathematical arguments proved in Lean's kernel and `native_decide` strictly isolated to the 64 pure-integer band checks) certifying

$$C_6 \ge \frac{3556098190011}{8890000000000} > 0.4000110449 > \frac{2}{5}.$$

No external preprints, numerical libraries, or previously certified bounds are used as premises.

Prior lower bounds:
- `0.38880` — Yaoran Yang and Yutong Zhang (`hexagon:2612.01098v1`, 10 Dec 2026)
- `0.3828852549667978*` — Simone Costa and Ankan Sadhu (`[CS2026]`, [arXiv:2610.02295](https://arxiv.org/abs/2610.02295))
- `1531541/4000000 = 0.38288525*` — Yunjiang Jiang (`[Jia2026]`, [arXiv:2609.08291](https://arxiv.org/abs/2609.08291))
- `0.38271` — Jingbo Liu (`[L2023]`, [arXiv:2306.08824](https://arxiv.org/abs/2306.08824))
- `(3 - sqrt(5))/2 ≈ 0.381966` — Alweiss–Huang–Sellke, Chase–Lovett, Pebody, Sawin (2022)
- `0.01` — Justin Gilmer (`[G2022]`, [arXiv:2211.09055](https://arxiv.org/abs/2211.09055))

## Method

For independent binary words $X, Y$ of omission probability at least $s = 0.599989$, form the first receipt $Z = X \cup Y$, draw two conditionally independent posterior pairs $(A, A')$ given the full word $Z$, pick one arm from each to obtain an exchangeable pair $P$ with cross-union $U = P_1 \cup P_2$, and then perform a second posterior resampling given the full word $U$ to obtain a second cross-union $V$. With exact weights $b = 0.778$, $\alpha = 0.036$, and $\delta = 2 \times 10^{-7}$, we prove the global word inequality

$$(1 - \alpha) H(U) + \alpha H(V) + b H(Z) \ge (1 + b + \delta) H(X).$$

Even though the arms of $P$ are correlated, $H(U) + H(V) \ge \sum_i (2h_{2,i} + w_{2,i} - j_{2,i})$ cancels $2H(P)$ exactly and recovers part of the first cross-union's conditioning slack (`PROOF.md`, §2). The sitewise reduction combines:
1. Per-site history-transfer lifting (`PROOF.md`, §4, eq. (7)) attaching independent private copies of first-stage history given each return's prefix and bit, without assuming conditional independence between the two histories.
2. A second-stage dual inequality with generic and special reference vectors (`PROOF.md`, §5, eqs. (8)–(9)).
3. Two conditional-square PSD features and two-coefficient $\ell^{B/\beta}$ Minkowski vertex mixing (`PROOF.md`, §§6–7, eqs. (11)–(15)).
4. Exact $1/2$ conditional-tail KL contraction and dyadic concave endpoint certification (`PROOF.md`, §8, eqs. (16)–(17)).

Product amplification with an empty-set coin upgrades the frequency threshold $1 - s = 0.400011$ to $(1-s)(1+b+\delta)/(1+b) = 3556098190011/8890000000000$ (`PROOF.md`, §1). Section 11 also certifies exact method-specific obstructions for these weights (`0.40001230` averaged transfer, `0.400039` iid one-bit, `0.40229` local two-table relaxation) and a global masking counterexample to prescribed-order positive causal pairs at $2/5$.

Search, implementation, proof drafting, Lean 4 formalization, and internal double-blind cross-family verification were carried out with AI assistance (OpenAI Codex, Anthropic Claude, Google Antigravity) under the direction and review of Jing Qian (`Civitasmass`). A companion pure-kernel (zero `native_decide`) Lean 4 formalization of $C_6 \ge 39/100$ is available in [Civitasmass/union-closed-39-100](https://github.com/Civitasmass/union-closed-39-100).

## Lean 4 Formalization (`lean/`)

The [`lean/`](lean/) subdirectory provides a complete Lean `4.36.0` + Mathlib `v4.36.0` formalization of both `union_closed_two_fifths_exact` ($C_6 \ge 3556098190011/8890000000000$) and `union_closed_two_fifths` ($C_6 \ge 2/5$), stated directly using only standard Mathlib types (`Finset`, `ℝ`, `Finset.card`, `Finset.filter`).

- **Pure-kernel mathematics**: all mathematical theorems — entropy, two-stage posterior resampling, low-entropy cutoff, barycentric refinement, secondary-stage certification, history-transfer lifting, two-exponent duality, directed integer logarithm soundness, band checker soundness, and tensor-power amplification — are proved in Lean's kernel with zero `sorry` (outside `lean/Challenge.lean`), zero `Float`, zero `@[extern]`/`@[implemented_by]`, zero `partial`/`unsafe`, and zero `set_option`.
- **Isolated `native_decide`**: execution of the 64 integer band checks (3,412,087 vertex pairs) uses `native_decide` exclusively in `lean/C6V4/CertGroup0.lean`–`CertGroup11.lean`, running the pure-`Init` precompiled integer checker `lean/C6V4Exec.lean`.
- **Reproduce**:
  ```bash
  cd lean
  lake exe cache get
  ./verify.sh
  ```
  See [`lean/README.md`](lean/README.md) for layout and exact axiom checks.

## Verification

Python 3.9+ standard library only, no network:

```bash
shasum -a 256 -c SHA256SUMS
python3 -B verify.py
python3 -B tests/test_controls.py
```

`verify.py` refuses `-O` / `PYTHONOPTIMIZE` (`RuntimeError: Assertions must be enabled`), checks the SHA-256 of `cert/c6_v4_rows.json.gz` (and its decompressed JSON), and performs all proof acceptance steps in exact integer and rational arithmetic with outward-rounded directed logarithms (`UNIT = 10^21`). Recorded runs are in `logs/`.

## Checksums and certificate summary

- `cert/c6_v4_rows.json.gz` SHA-256: `27d0e59f14335cdd9de9b8fddb8549d75a5ab748939c0d7ecb05077c3acdf815`
- Decompressed JSON (`5,187,408` bytes) SHA-256: `911ad6c175f84f952ba76326c0a5a40f8e3ad61483a3d0d5f62a829dc3e878b6`
- `verify.py` SHA-256: `cbacdc5e1c7ca634a00498b03dd8358bef90087f1f38ed238ddea865d5ee99f5`
- Entropy bands: `64` contiguous bands (`43` type `L`, `21` type `H`) covering $[10^{-10}, 0.674] \supset [10^{-10}, h(s)]$
- Node-pair price inequalities: `125,830`
- Unordered vertex pairs certified: `3,412,087`
- Independent full-word audit: all `4,943` labelled union-closed families on $n = 4$ (`12,622,300` two-stage atoms) plus `31` nonclosed adversaries (`15,226` atoms) and exact 4-bit product calibration

## License

MIT
