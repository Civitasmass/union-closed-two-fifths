# Union-Closed Sets Conjecture Lower Bound: $C_6 \ge \frac{3556098190011}{8890000000000} > \frac{2}{5}$

Lean 4 formalization of the two-stage posterior resampling + history-transfer lifting proof establishing

$$C_6 \ge \frac{3556098190011}{8890000000000} \approx 0.4000110449956 > \frac{2}{5}$$

for Frankl's union-closed sets conjecture: every finite union-closed family $\mathcal{F}$ of finite sets containing at least one nonempty set has an element $x$ appearing in at least $\frac{3556098190011}{8890000000000} |\mathcal{F}| > \frac{2}{5} |\mathcal{F}|$ sets of $\mathcal{F}$.

This formalizes the complete mathematical argument of [union-closed-two-fifths](https://github.com/Civitasmass/union-closed-two-fifths) in Lean `4.36.0` + Mathlib `v4.36.0`. For a strictly pure-kernel (zero `native_decide`) formalization of the companion bound $C_6 \ge 39/100$, see [union-closed-39-100](https://github.com/Civitasmass/union-closed-39-100).

## Main Theorems (Lean 4)

Stated in [Challenge.lean](Challenge.lean) and [Verify.lean](Verify.lean) using only standard Mathlib types (`Finset`, `ℝ`, `Finset.card`, `Finset.filter`), and proved in [Solution.lean](Solution.lean) via [C6V4/Main.lean](C6V4/Main.lean):

```lean
theorem union_closed_two_fifths_exact
    {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (hclosed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hne : ∃ A ∈ F, A.Nonempty) :
    ∃ x : α, (3556098190011 : ℝ) / 8890000000000 * (F.card : ℝ) ≤
      ((F.filter (fun A => x ∈ A)).card : ℝ)

theorem union_closed_two_fifths
    {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (hclosed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hne : ∃ A ∈ F, A.Nonempty) :
    ∃ x : α, (2 : ℝ) / 5 * (F.card : ℝ) ≤ ((F.filter (fun A => x ∈ A)).card : ℝ)
```

## Trust Boundary

All mathematical theorems — finite entropy, two-stage posterior resampling, low-entropy cutoff, barycentric grid refinement, secondary-stage variational certification, history-transfer lifting, two-exponent variational duality, directed integer logarithm soundness, band checker soundness, and tensor-power amplification — are proved entirely inside Lean's kernel (`C6V4/DirectedLog.lean`, `Entropy.lean`, `TwoStage.lean`, `LowEntropy.lean`, `Refinement.lean`, `Secondary.lean`, `Transfer.lean`, `TwoExponent.lean`, `BandVerify.lean`, `Amplify.lean`, `CertCover.lean`, `Main.lean`).

Because the 64-band certificate involves 3,412,087 vertex pairs with dyadic segment-tree verification, execution of the 64 boolean band checks `checkBandV4 logTab4096 band{0..63} = true` uses `native_decide`, strictly isolated to the 64 theorem lines in `C6V4/CertGroup0.lean`–`C6V4/CertGroup11.lean`:

- **Checker implementation (`C6V4Exec.lean`)**: pure `Init` only (zero Mathlib imports), strictly total integer arithmetic (`Nat`, `Int`, `UInt64`, `Int64`), precompiled to native code (`precompileModules = true`). All untrusted numerical proposals (`upperExpInt`, `proposeStep`) are separated from the verified checking inequalities (`quicklogLoWith`, `segmentInt`, `checkGrid`, `checkRowPrices`, `checkSecondary`, `checkPassWith`), whose soundness is proved in the pure kernel (`C6V4/BandVerify.lean`).
- **Forbidden constructs**: zero `sorry` (outside `Challenge.lean` stubs), zero `admit`, zero `axiom`, zero `Float`, zero `@[extern]`, zero `@[implemented_by]`, zero `partial`, zero `unsafe`, zero `opaque`, zero `set_option`.
- **Axioms (`Verify.lean`)**: under Lean `4.36.0`, `#print axioms` reports strictly `[propext, Classical.choice, Quot.sound]` together with the 64 explicit per-band `native_decide` axioms `_private.C6V4.CertGroup*.0.C6V4.band{0..63}_ok._native.native_decide.ax_1_1` — confirming that zero other unverified axioms appear anywhere in the proof.

## Verification

```bash
lake exe cache get
./verify.sh
```

`verify.sh` performs four checks:
1. Scans `C6V4Exec.lean`, `C6V4/`, `C6V4.lean`, `Solution.lean`, and `Verify.lean` for forbidden constructs (`sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern`, `ofReduceBool`, `trustCompiler`, `opaque`, `partial`, `set_option`, `Float`).
2. Confirms `native_decide` appears nowhere outside `C6V4/CertGroup0..11.lean`, and occurs for exactly the 64 band checks.
3. Clears compiled artifacts and rebuilds `C6V4Exec`, `C6V4`, `Challenge`, and `Solution` cleanly via `lake build C6V4Exec C6V4 Challenge Solution`.
4. Runs `lake env lean Verify.lean` to type-check the standalone Mathlib-only statements and confirm exact `#print axioms` output.

## Repository Layout

| Path | Lines | Contents |
|---|---:|---|
| [C6V4Exec.lean](C6V4Exec.lean) | 980 | Pure-`Init` precompiled integer checker (`quicklogLoWith`, `segmentInt`, `check6Tree`, `checkBandV4`) |
| [C6V4/DirectedLog.lean](C6V4/DirectedLog.lean) | 891 | Soundness of 4096-table directed integer logs (`logLo`, `quicklogLoWith`, `hbLo`, `hbHi`, `binaryPenaltyFast`) |
| [C6V4/Entropy.lean](C6V4/Entropy.lean) | 789 | Finite distributions, entropy, conditional entropy, chain rule, grouped log-sum inequality |
| [C6V4/TwoStage.lean](C6V4/TwoStage.lean) | 1,263 | Two-stage posterior resampling (`stage1Dist`, `selectedPair`, `stage2Dist`) and global accounting `two_stage_sum_S_le` |
| [C6V4/LowEntropy.lean](C6V4/LowEntropy.lean) | 519 | Analytic low-entropy cutoff `low_entropy_site_bound_v4` ($e_i \le 10^{-10}$) and `binEnt s_v4 ≤ 0.674` |
| [C6V4/Refinement.lean](C6V4/Refinement.lean) | 1,319 | Barycentric grid refinement and mode-L / mode-H site bounds |
| [C6V4/Secondary.lean](C6V4/Secondary.lean) | 1,460 | Secondary-stage six-cell variational bounds (`SecParams`, `PredBound`) |
| [C6V4/Transfer.lean](C6V4/Transfer.lean) | 1,525 | History-transfer lifting (`kCellL`, `kCellH`, exponential tag mixing) |
| [C6V4/TwoExponent.lean](C6V4/TwoExponent.lean) | 2,524 | Two-exponent variational duality (`TwoExpPred ↔ TwoExpTable`), shortcut, and `check6_core_sound` |
| [C6V4/BandVerify.lean](C6V4/BandVerify.lean) | 2,254 | Pure-kernel soundness of `checkSecondary`, `checkGrid`, `checkRowPrices`, `checkPassWith`, and `bandV4_sound` |
| [C6V4/Amplify.lean](C6V4/Amplify.lean) | 490 | Tensor-power amplification `union_closed_of_word_ineq` to union-closed families |
| [C6V4/CertGroup0.lean](C6V4/CertGroup0.lean)–[CertGroup11.lean](C6V4/CertGroup11.lean) | 1,928 | 12 load-balanced groups containing the 64 bands and isolated `native_decide` checks |
| [C6V4/CertCover.lean](C6V4/CertCover.lean) | 66 | Pure-kernel stitching across all 12 groups covering $[10^{-10}, 0.674]$ |
| [C6V4/Main.lean](C6V4/Main.lean) | 97 | Main assembly proving `union_closed_two_fifths_exact` and `union_closed_two_fifths` |
| [C6V4.lean](C6V4.lean), [Challenge.lean](Challenge.lean), [Solution.lean](Solution.lean), [Verify.lean](Verify.lean) | 113 | Top-level library root, standalone statements, proved solution, and axiom check |
| [scripts/emit_v4_certs.py](scripts/emit_v4_certs.py) | 380 | Deterministic generator producing `CertGroup0..11.lean` and `CertCover.lean` from `c6_v4_rows.json.gz` |
| [verify.sh](verify.sh) | 80 | End-to-end clean verification script |

## Author and AI Disclosure

Author: Jing Qian (`Civitasmass`).

Prepared with AI assistance (mathematical exploration, certificate construction, and Lean 4 formalization); all statements and verification outputs were directed and checked by the author.
