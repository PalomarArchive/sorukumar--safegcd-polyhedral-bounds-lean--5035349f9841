# Polyhedral Extremal-Norm Bounds for Constant-Time and Reversible Modular Inversion (Lean 4)

A complete Lean 4 (`v4.35.0` + Mathlib) formalization proving ten polyhedral extremal-norm and antinorm worst-case iteration bounds across four constant-time and reversible modular inversion algorithms, with concrete instantiations for 256-bit (`secp256k1`) and 521-bit (`P-521`) prime fields.

## Headline Comparison (`secp256k1` 256-Bit & `P-521` 521-Bit)

| Algorithm | Contraction / Growth Rate | Asymptotic Cost (steps/bit) | 256-Bit (`secp256k1`) | 521-Bit (`P-521`) | Prior Bounds (Universal / 256-Bit Coq / Empirical) | Status |
|---|---|---|---|---|---|---|
| Standard `divsteps` (Bernstein–Yang 2019) | $\alpha_{\mathrm{div}} = \big(\frac{561 + \sqrt{249185}}{2^{15}}\big)^{1/14}$ | $2.828340$ (exact $\delta=1$ return-cycle max) | **`725` steps** (odd $f \le 2^{256}$) | **`1474` steps** (odd $f \le 2^{521}$) | Universal: `741`/`1505` (BY19 $\lfloor 49b/34 \rfloor$, $b=\log_2(f^2+4g^2)$); Coq 256-bit: **`724`** ([O'Connor](https://github.com/sipa/safegcd-bounds/tree/master/coq)); Empirical ($M \le 2^{6606}$): `724`/`1474` (Wuille) | **Machine-checked Lean 4 all-$M$ bound** improving BY19 (`-16`/`-31`; `725` is +1 vs. 256-bit Coq `724`) + certified 521-bit `1474` |
| Half-delta `hddivsteps` (Wuille) | $\alpha_{\mathrm{hd}} = 3701 / 5000 = 0.7402$ | $2.304079$ (compact outer) | **`591` steps** (odd $f \le 2^{256}$) | **`1201` steps** (odd $f \le 2^{521}$) | Pen-and-paper all-$M$: `591`/`1201` (`genproofhd.md`); Coq 256-bit: **`590`** ([O'Connor](https://github.com/sipa/safegcd-bounds/tree/master/coq)) | **Machine-checked Lean 4 all-$M$ proof** (52-vertex integer polytope; matches `genproofhd.md`, extending beyond 256-bit Coq `590`) |
| Fused divide-by-4 `divstep2` (Brent–Kung / BY19 §8.6 variant) | $\Phi_{k+1} \le \frac{1}{2}\Phi_k$ (weighted box) | **$2.000000$ (exact minimax)** | **`511` steps** (exact over odd $f < 2^{256}$; upper bound at $p_{\mathrm{secp256k1}}$) | **`1041` steps** (exact over odd $f < 2^{521}$; upper bound at P-521) | Brent–Kung (1985) Alg. PM / BY19 §8.6 `pmdivstep` | **Exact two-sided `2n - 1` minimax theorem** (zero gap over $f < 2^n$, all $n \ge 1$) |
| Reversible Proos–Zalka EEA (`arXiv:2607.13816` App. A.1) | $\lambda_{\mathrm{eea}} = (2 + \sqrt{3})^{1/3}$ | $1.578973$ weight/bit ($N = 4W$ model) | **`W ≤ 404`** (Lean; $N = 4W \le 1616$ under model, tight over $p < 2^{256}$) | **`W ≤ 823`** (Lean; $N = 4W \le 3292$ under model) | `W ≤ 405` (`N ≤ 1620`, `arXiv:2607.13816`) | **Formalized + tightened** to `W ≤ 404`, attained by a coprime pair below $p_{\mathrm{secp256k1}}$ |

## Summary of Compared Theorems (`Challenge.lean` / `Solution.lean`)

| # | Lean Declaration (`Solution.lean`) | Formalized Statement |
|---|---|---|
| 1 | `SafeGCD.divstep_jsr_upper_bound` | **Return-Cycle Spectral-Radius Upper Bound (`divsteps`):** For every nonempty branch word `w : List Bool` starting and ending at $\delta = 1$ in the linear relaxation `divstepWord`, every complex eigenvalue $\mu$ of `(divstepWord 1 w).2` satisfies $\|\mu\| \le \alpha_{\mathrm{div}}^{|w|}$, where $\alpha_{\mathrm{div}} = ((561 + \sqrt{249185})/2^{15})^{1/14}$. Proved via an exact centrally symmetric 22/24-vertex algebraic invariant polytope $(H_1, H_0)$ over $\mathbb{Z}[r]/(r^{28} - 561 r^{14} + 16384)$. |
| 2 | `SafeGCD.divstep_jsr_lower_bound` | **14-Cycle Lower Bound (`divsteps`, BY19 §F.1):** Formalizes the 14-step branch word (`ESEESASASESASA`) returning to $\delta = 1$ with a nonzero real eigenvector attaining exact eigenvalue $\alpha_{\mathrm{div}}^{14}$. Together with Theorem 1, this proves that the maximal per-step spectral radius over $\delta = 1$ return cycles of the linear relaxation equals $\alpha_{\mathrm{div}}$ (answering the open question in Wuille's `sipa/safegcd-bounds` README). |
| 3 | `SafeGCD.divstep_universal_termination` | **Universal All-$M$ `divsteps` Termination & Correctness:** For every $M \ge 1$ and integers $f, g$ with $\mathrm{Odd}(f)$ and $0 \le g \le f \le M$, if either $\frac{1204}{1000} M \alpha_{\mathrm{div}}^k < 1$ or ($\mathrm{Even}(k)$ and $\frac{1018}{1000} M \alpha_{\mathrm{div}}^k < 1$), then $k$ iterations of `divstep` from $(1, f, g)$ terminate with $g_k = 0$ and $|f_k| = \gcd(f, g)$. |
| 4 | `SafeGCD.divstep_secp256k1_and_p521` | **Concrete `divsteps` Bounds:** For all odd $f$ and $0 \le g \le f \le 2^{256}$, `725` iterations of `divstep` terminate with $g_{725} = 0$ and $|f_{725}| = \gcd(f, g)$ (`-16` vs. BY19's universal `741`; `1` step above O'Connor's 256-bit Coq bound `724`); for all odd $f$ and $0 \le g \le f \le 2^{521}$, `1474` iterations suffice (`-31` vs. BY19's `1505`, matching Wuille's empirical `1474` via even-step parity $\delta_{1474} \equiv 1 \pmod 2$). |
| 5 | `SafeGCD.hddivstep_universal_termination` | **Universal All-$M$ `hddivsteps` Termination & Correctness:** For every $M \ge 1$, odd $f$, $0 \le g \le f \le M$, and $k$ satisfying $\frac{1102}{1000} M (3701/5000)^k < 1$, $k$ iterations of integer-scaled `hddivstep` from $(1, f, g)$ terminate with $g_k = 0$ and $|f_k| = \gcd(f, g)$. Machine-checked in Lean 4 via a compact 52-vertex exact-integer invariant polytope pair $(H_{1/2}, H_{-1/2})$. |
| 6 | `SafeGCD.hddivstep_secp256k1_and_p521` | **Concrete `hddivsteps` Bounds:** For all odd $f$ and $0 \le g \le f \le 2^{256}$, `591` iterations suffice (reproducing `genproofhd.md`'s closed form; `1` step above O'Connor's 256-bit Coq bound `590`); for all odd $f$ and $0 \le g \le f \le 2^{521}$, `1201` iterations suffice (reproducing `genproofhd.md`'s `1201`). |
| 7 | `SafeGCD.divstep2_exact_minimax` | **Exact Two-Sided Minimax `2n - 1` Bound for Fused Divide-by-4 `divstep2`:** For every $n \ge 1$, `2n - 1` iterations of `divstep2` (a fused divide-by-4 variant of Brent–Kung 1985 Algorithm PM / BY19 §8.6 `pmdivstep`) from $(0, f, g)$ terminate with $g = 0$ and $|f| = \gcd(f, g)$ for all odd $f$ and $0 \le g \le f < 2^n$ (`511` for 256-bit, `1041` for 521-bit), and there exist valid inputs still nonzero after `2n - 2` iterations. |
| 8 | `SafeGCD.eea_bitWeight_polyhedral_upper_bound` | **4-Row Polyhedral Antinorm Bound for Reversible Quantum EEA (`arXiv:2607.13816`, App. A.1):** Stated for all $p, x \in \mathbb{N}$ with $1 \le x$ and $2x < p$ (not only prime $p$), $2 \lambda_{\mathrm{eea}}^{\mathrm{eeaBitWeight}(p, x)} \le \lambda_{\mathrm{eea}}^2 p$ where $\lambda_{\mathrm{eea}} = (2 + \sqrt{3})^{1/3}$. Consequently, for all $n \ge 1$ and $p < 2^n$, $\mathrm{eeaBitWeight}(p, x) \le \lceil \frac{3}{\log_2(2 + \sqrt{3})} n \rceil$. |
| 9 | `SafeGCD.eea_secp256k1_exact_and_p521` | **Tightened 256-Bit Quantum EEA Quotient-Weight Bound `W ≤ 404` and `P-521` Bound `W ≤ 823`:** Lean proves the Euclidean quotient-weight bounds: for all $1 \le x$ and $2x < p < 2^{256}$, $W = \mathrm{eeaBitWeight}(p, x) \le 404$ (implying $N = 4W \le 1616$ under the cited four-phase reversible EEA cost model of `arXiv:2607.13816`, tightening `405` / `1620`), and this bound is tight over all $p < 2^{256}$, attained by a coprime pair $(p, x)$ with $2x < p < 2^{256} - 2^{32} - 977$ (strictly below the `secp256k1` prime); for all $2x < p < 2^{521}$, $W = \mathrm{eeaBitWeight}(p, x) \le 823$ (implying $N = 4W \le 3292$ under the four-phase cost model). |
| 10 | `SafeGCD.eea_bitWeight_asymptotic_sharpness` | **Asymptotic Sharpness of $3/\log_2(2+\sqrt{3})$:** For every $k \ge 1$, there exist coprime $p, x \in \mathbb{N}$ with $1 \le x$, $2x < p$, $\mathrm{eeaBitWeight}(p, x) = 3k + 2$, and $p \le (1 + 2/\sqrt{3})(2 + \sqrt{3})^k$. |

## Repository Structure

- [`Challenge.lean`](Challenge.lean) — Self-contained Mathlib-only specification (< 300 lines, < 32 KiB, zero custom structures/inductives) stating all ten theorems.
- [`Solution.lean`](Solution.lean) — Top-level entry point exporting complete proofs of all ten theorems with no placeholders.
- `SafeGCD/`:
  - [`Defs.lean`](SafeGCD/Defs.lean) — Core definitions verbatim from `Challenge.lean`.
  - [`Common.lean`](SafeGCD/Common.lean) — Reusable 2D Cramer convex-hull membership, central symmetry, linear-map invariance, elementary complex spectral-radius bound (`spectral_radius_le_of_invariant_hull`), and integer GCD invariance lemmas.
  - [`DivstepPolytope.lean`](SafeGCD/DivstepPolytope.lean) — Exact 22/24-vertex algebraic polytope $(H_1, H_0)$ over $\mathbb{Z}[r]/(r^{28} - 561 r^{14} + 16384)$, sparse polynomial reduction engine, certified 40-bit interval bounds, and kernel `decide` verification of all 7 reduced matrix transitions (`E`, `A`, `Tp`, `Tm`, `S`, `ESE`, `ASE`) and coordinate/triangle bounds.
  - [`DivstepBounds.lean`](SafeGCD/DivstepBounds.lean) — Complete proofs of Theorems 1–4 (`divstep_jsr_upper_bound`, `divstep_jsr_lower_bound`, `divstep_universal_termination`, `divstep_secp256k1_and_p521`).
  - [`HDDivstepPolytope.lean`](SafeGCD/HDDivstepPolytope.lean) — Compact 52-vertex exact-integer outer polytope $(H_{1/2}, H_{-1/2})$ at $\alpha = 3701/5000$, verifying all 8 reduced matrix transitions (`S`, `Tp`, `Tm`, `E`, `A`, `SE`, `ESE^2`, `ASE^2`) via pure integer kernel `decide`.
  - [`HDDivstepBounds.lean`](SafeGCD/HDDivstepBounds.lean) — Complete proofs of Theorems 5–6 (`hddivstep_universal_termination`, `hddivstep_secp256k1_and_p521`).
  - [`Divstep2.lean`](SafeGCD/Divstep2.lean) — Weighted-box Lyapunov potential $\Phi(\delta, f, g) = \max(2^{-\delta} f^2, 2^\delta g^2)$, parity invariant, explicit lower-bound witness family, and proof of Theorem 7 (`divstep2_exact_minimax`).
  - [`QuantumEEA.lean`](SafeGCD/QuantumEEA.lean) — Exact 4-row polyhedral antinorm over $\lambda = (2+\sqrt{3})^{1/3}$, strong induction over Euclidean remainders, Binet closed form for the alternating-quotient family, and proofs of Theorems 8–10.
- [`PAPER.md`](PAPER.md) — Self-contained mathematical write-up of all proofs, certificates, and prior-art comparisons.
- [`comparator.json`](comparator.json) & [`formalization.yaml`](formalization.yaml) — Palomar Registry verification and provenance manifests (schema `v0.4`).

## Local Verification

Requirements: Lean 4 `v4.35.0` (installed via `elan`).

```bash
# 1. Fetch prebuilt Mathlib oleans and build all targets
lake exe cache get
lake build

# 2. Local Comparator pre-check (in sandboxed Linux environments omit --inadvisably-no-sandbox)
lake comparator --config comparator.json --paranoid
```

Local pre-submission checks run on this repository:
- `lake build`: **2,106 jobs succeeded, 0 errors, 0 warnings** across all 10 `.lean` files (every file starts with `module`).
- Forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide`): **0 occurrences** in `Solution.lean` and `SafeGCD/*.lean`.
- `#print axioms`: all 10 compared declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
- Local `lake comparator --config comparator.json --paranoid --inadvisably-no-sandbox`: exited `0` with `Your solution is okay!` across all six checkers reported in the run output: **Lean paranoid**, **lean4lean** (`17,888` declarations), **nanoda**, **con-leche** (`17,891` declarations, `--verified`), **con-ron** (`17,891` declarations, `--verified`), and **Lean default**. *(This local unsandboxed pre-check is distinct from Palomar Registry's recorded sandboxed mechanical CI verification.)*

## Provenance, Prior Formalizations & AI Assistance

- **Original contributions in this repository:** Theorem 1 (22/24-vertex algebraic polytope certifying the complex spectral-radius upper bound over all $\delta = 1$ return cycles of standard `divsteps`), Theorems 3–4 (machine-checked Lean 4 universal all-$M$ and parity-sharpened `divsteps` termination bounds: `725` for odd $f \le 2^{256}$ and `1474` for odd $f \le 2^{521}$, improving Bernstein–Yang's `741`/`1505`), the compact 52-vertex exact-integer outer polytope certificate providing a machine-checked Lean 4 all-$M$ `hddivsteps` proof in Theorems 5–6 (`591` for odd $f \le 2^{256}$ and `1201` for odd $f \le 2^{521}$), Theorem 7 (exact two-sided `2n - 1` minimax bound for fused divide-by-4 `divstep2`), and Theorem 9 (tightening `arXiv:2607.13816`'s 256-bit EEA quotient-weight bound from `405` to `W ≤ 404`, tight over all $p < 2^{256}$ with a coprime witness below the `secp256k1` prime, plus `P-521` `W ≤ 823`, implying `N = 4W ≤ 1616` and `≤ 3292` under the cited four-phase cost model).
- **Formalized external results:**
  - Daniel J. Bernstein and Bo-Yin Yang, [*Fast constant-time gcd computation and modular inversion*](https://eprint.iacr.org/2019/266) (IACR TCHES 2019(3), 340–398) — Appendix F.1 14-step cycle formalized in Theorem 2; Theorem 11.2 universal `divsteps` bound $\lfloor 49b/34 \rfloor$ (where $b = \log_2(f^2 + 4g^2)$) improved in Theorems 3–4; Section 8.6 plus-or-minus variant `pmdivstep` related to `divstep2` in Theorem 7.
  - Pieter Wuille, [*Bounds on divsteps iterations in safegcd*](https://github.com/sipa/safegcd-bounds) (`README.md` and `genproofhd.md`) — `README.md` posed the return-cycle spectral-radius maximality question answered by Theorems 1–2 and gave the empirical `divsteps` formula (`724` at $2^{256}$, `1474` at $2^{521}$, verified computationally for $M \le 2^{6606}$); `genproofhd.md` gave a pen-and-paper all-$M$ `hddivsteps` proof (`591` at $2^{256}$, `1201` at $2^{521}$), reproduced and machine-checked across all $M \ge 1$ in Theorems 5–6.
  - Han Luo, Ziyi Yang, Jingquan Luo, Ziruo Wang, Yuexin Su, Xiaoming Sun, Lvzhou Li, and Tongyang Li, [*Quantum Algorithm for Elliptic Curve Discrete Logarithms with Space-Efficient Point Addition*](https://arxiv.org/abs/2607.13816) (Appendix A.1) — formalized in Theorems 8 and 10 and tightened at `n = 256` in Theorem 9.
- **Related background & prior machine-checked formalizations:**
  - Richard P. Brent and H. T. Kung, *A systolic VLSI array for integer GCD computation* (ARITH-7, 1985, pp. 118–125) — introduced Algorithm PM, the plus-minus binary GCD precursor to BY19 §8.6 `pmdivstep` and our fused divide-by-4 `divstep2`.
  - Russell O'Connor, [*Coq proofs of 256-bit `divsteps` (724) and `hddivsteps` (590) bounds*](https://github.com/sipa/safegcd-bounds/tree/master/coq) (Blockstream, 2021, Coq 8.13) — certifies **`724`** `divsteps` (for odd $f$, $0 \le g \le f \le \text{0x1030596cf6d817d1}\ldots > 2^{256}$) and **`590`** `hddivsteps` (for odd $f$, $0 \le g \le f \le \text{0x101c840faed222b9}\ldots > 2^{256}$); each is 1 step tighter at 256 bits than our universal all-$M$ instances (`725` and `591`).
  - Russell O'Connor and Andrew Poelstra, [*Formal Verification of the Safegcd Implementation*](https://arxiv.org/abs/2507.17956) (`arXiv:2507.17956`, 2025) — Coq/VST (Verifiable C) formal verification of the 256-bit `libsecp256k1` C implementation.
- **AI Assistance Disclosure:** Symbolic polytope certificate generation, Lean 4 proof engineering, and post-audit remediation were assisted by Gemini 4 Neon (XHigh) via Antigravity CLI, and an independent pre-submission cold audit was conducted with Claude Opus via Claude Code CLI, all under the direction and verification of Saurabh Kumar; every theorem is mechanically verified by the Lean 4 kernel and Comparator (see [`formalization.yaml`](formalization.yaml) for full details).

## License

Licensed under the Apache License 2.0 ([LICENSE](LICENSE)).
