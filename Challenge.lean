/-
Copyright 2026 Saurabh Kumar.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Log

/-!
# Polyhedral Extremal-Norm Bounds for Constant-Time and Reversible Modular Inversion

States ten theorems establishing polyhedral extremal-norm and antinorm worst-case iteration bounds
across four constant-time and reversible modular inversion algorithms, with concrete instantiations
for 256-bit (`secp256k1`) and 521-bit (`P-521`) prime fields:

1. `divstep_jsr_upper_bound` — complex spectral-radius upper bound `‖μ‖ ≤ divstepAlpha ^ N`
   for every admissible `N`-step return cycle at `δ = 1` of standard Bernstein–Yang `divsteps`,
   showing (with Theorem 2) that the maximal per-step spectral radius over `δ = 1` return cycles
   of the linear relaxation equals `divstepAlpha` (answering the open question in Wuille's
   `sipa/safegcd-bounds` README).
2. `divstep_jsr_lower_bound` — formalization of the Bernstein–Yang (§F.1) 14-step return cycle
   (`ESEESASASESASA`) attaining exact eigenvalue `divstepAlpha ^ 14 = (561 + √249185) / 2^15`.
3. `divstep_universal_termination` — unconditional all-`M` termination and GCD correctness for
   standard `divsteps` (general `k` and parity-sharpened even `k`), improving Bernstein–Yang (2019).
4. `divstep_secp256k1_and_p521` — concrete `divstep` bounds for odd `f`: `725` steps for
   `0 ≤ g ≤ f ≤ 2^256` (`-16` vs. BY19's universal `741`; `1` step above O'Connor's 256-bit Coq
   bound `724`) and `1474` steps for `0 ≤ g ≤ f ≤ 2^521` (`-31` vs. BY19's `1505`).
5. `hddivstep_universal_termination` — unconditional all-`M` termination and GCD correctness for
   Wuille's half-delta `hddivsteps` at rational rate `3701 / 5000`.
6. `hddivstep_secp256k1_and_p521` — concrete `hddivstep` bounds for odd `f`: `591` steps for
   `0 ≤ g ≤ f ≤ 2^256` (matching `genproofhd.md`; `1` step above O'Connor's 256-bit Coq bound
   `590`) and `1201` steps for `0 ≤ g ≤ f ≤ 2^521`.
7. `divstep2_exact_minimax` — exact two-sided minimax bound `2n - 1` iterations (zero gap for
   every `n ≥ 1`, all odd `f` and `0 ≤ g ≤ f < 2^n`) for `divstep2`, a fused divide-by-4 variant
   of Brent–Kung (1985) Algorithm PM / Bernstein–Yang (2019, §8.6) `pmdivstep` (`511` exact over
   `f < 2^256` and an upper bound at the `secp256k1` prime; `1041` over `f < 2^521` and an upper
   bound at `P-521`).
8. `eea_bitWeight_polyhedral_upper_bound` — 4-row polyhedral antinorm universal quotient-weight
   bound `2 * eeaLambda ^ W ≤ eeaLambda ^ 2 * p` and `W ≤ ⌈(3 / log₂(2 + √3)) * n⌉` (implying
   `N = 4W` steps under the cited four-phase reversible EEA cost model of `arXiv:2607.13816`,
   Appendix A.1).
9. `eea_secp256k1_exact_and_p521` — tightened 256-bit quotient-weight bound `W ≤ 404` (implying
   `N = 4W ≤ 1616` under the cited four-phase cost model, improving `arXiv:2607.13816`'s `405` /
   `1620`), tight over all `2x < p < 2^256` with a coprime witness below the `secp256k1` prime,
   and `P-521` quotient-weight bound `W ≤ 823` (implying `N = 4W ≤ 3292` under the cost model).
10. `eea_bitWeight_asymptotic_sharpness` — infinite coprime alternating-quotient family attaining
    `W = 3k + 2` with `p ≤ (1 + 2 / √3) * (2 + √3)^k`, proving asymptotic sharpness of `3 / log₂(2 + √3)`.
-/

@[expose] public section

namespace SafeGCD

/-- One iteration of standard Bernstein–Yang (2019) `divsteps` on `(δ, f, g)`. -/
def divstep (s : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  let (δ, f, g) := s
  if 0 < δ ∧ g % 2 ≠ 0 then
    (1 - δ, g, (g - f) / 2)
  else if g % 2 ≠ 0 then
    (δ + 1, f, (g + f) / 2)
  else
    (δ + 1, f, g / 2)

/-- Single-step `(δ, M)` transition for the nondeterministic linear relaxation of standard
`divsteps`: `b = false` takes the even-`g` branch `E`; `b = true` takes `S` if `0 < δ` and `A`
if `δ ≤ 0`. -/
noncomputable def divstepBranch (δ : ℤ) (b : Bool) : ℤ × Matrix (Fin 2) (Fin 2) ℝ :=
  if !b then
    (δ + 1, !![1, 0; 0, (1 / 2 : ℝ)])
  else if 0 < δ then
    (1 - δ, !![0, 1; -(1 / 2 : ℝ), (1 / 2 : ℝ)])
  else
    (δ + 1, !![1, 0; (1 / 2 : ℝ), (1 / 2 : ℝ)])

/-- Final `δ` and accumulated `2 × 2` real transition matrix along a branch word `w : List Bool`
starting from `δ`. -/
noncomputable def divstepWord : ℤ → List Bool → ℤ × Matrix (Fin 2) (Fin 2) ℝ
  | δ, [] => (δ, 1)
  | δ, b :: bs =>
    let step := divstepBranch δ b
    let rest := divstepWord step.1 bs
    (rest.1, rest.2 * step.2)

/-- Exact 14-cycle spectral-radius constant for standard `divsteps`:
`α_div = ((561 + √249185) / 2^15)^(1/14) ≈ 0.7826480941`. -/
noncomputable def divstepAlpha : ℝ :=
  ((561 + Real.sqrt 249185) / (2 : ℝ) ^ 15) ^ ((1 : ℝ) / 14)

/-- One iteration of Wuille's half-delta `hddivsteps` in integer-scaled `δ`
(starting at `δ = 1`, equivalent to rational `δ = 1/2`). -/
def hddivstep (s : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  let (δ, f, g) := s
  if 0 < δ ∧ g % 2 ≠ 0 then
    (2 - δ, g, (g - f) / 2)
  else if g % 2 ≠ 0 then
    (δ + 2, f, (g + f) / 2)
  else
    (δ + 2, f, g / 2)

/-- One iteration of constant-time 2-bit signed-choice `divstep2` on `(δ, f, g)`
(starting at `δ = 0`): even `g` halves `g`; odd `g` chooses whichever of `(g - f) / 4` or
`(g + f) / 4` is exact (determined solely by the bottom 2 bits of `f` and `g`). -/
def divstep2 (s : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  let (δ, f, g) := s
  if g % 2 = 0 then
    (δ + 1, f, g / 2)
  else
    let g' := if (g - f) % 4 = 0 then (g - f) / 4 else (g + f) / 4
    if 0 < δ then (1 - δ, g, g') else (δ + 1, f, g')

/-- Total binary quotient bit-length `∑ (⌊log₂ q_i⌋ + 1)` executed by the Euclidean algorithm on
`(a, b)`. In the four-phase reversible quantum EEA of `arXiv:2607.13816`, the step count is
`4 * eeaBitWeight p x`. -/
def eeaBitWeight (a b : ℕ) : ℕ :=
  if h : b = 0 then 0
  else (Nat.log 2 (a / b) + 1) + eeaBitWeight b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt a (Nat.pos_of_ne_zero h)

/-- Exact alternating-quotient `(1, 2)` growth constant for reversible binary-quotient EEA:
`λ_eea = (2 + √3)^(1/3) ≈ 1.5511335181`. -/
noncomputable def eeaLambda : ℝ :=
  (2 + Real.sqrt 3) ^ ((1 : ℝ) / 3)

/-- **Theorem 1 (Exact `divsteps` Return-Cycle Spectral-Radius Upper Bound).** For every nonempty
branch word `w` starting and ending at `δ = 1`, every complex eigenvalue `μ` of `(divstepWord 1 w).2`
satisfies `‖μ‖ ≤ divstepAlpha ^ w.length`. -/
theorem divstep_jsr_upper_bound (w : List Bool) (hw : 0 < w.length)
    (hret : (divstepWord 1 w).1 = 1) (μ : ℂ) (v : Fin 2 → ℂ) (hv : v ≠ 0)
    (heig : ((divstepWord 1 w).2.map Complex.ofReal).mulVec v = μ • v) :
    ‖μ‖ ≤ divstepAlpha ^ w.length := by
  sorry

/-- **Theorem 2 (Exact `divsteps` 14-Cycle Lower Bound).** There exists a 14-step branch word
starting and ending at `δ = 1` with a nonzero real eigenvector of exact eigenvalue
`divstepAlpha ^ 14`. -/
theorem divstep_jsr_lower_bound :
    ∃ (w : List Bool) (v : Fin 2 → ℝ),
      w.length = 14 ∧
      (divstepWord 1 w).1 = 1 ∧
      v ≠ 0 ∧
      (divstepWord 1 w).2.mulVec v = (divstepAlpha ^ 14) • v := by
  sorry

/-- **Theorem 3 (Universal All-`M` `divsteps` Termination & Correctness).** For every `M ≥ 1`
and integers `f, g` with `Odd f` and `0 ≤ g ≤ f ≤ M`, if either
`(1204 / 1000) * M * divstepAlpha ^ k < 1` or (`Even k` and `(1018 / 1000) * M * divstepAlpha ^ k < 1`),
then `k` iterations of `divstep` from `(1, f, g)` terminate with `g_k = 0` and `|f_k| = gcd(f, g)`. -/
theorem divstep_universal_termination (M : ℕ) (hM : 1 ≤ M) (f g : ℤ)
    (hf : Odd f) (hg0 : 0 ≤ g) (hgf : g ≤ f) (hfM : f ≤ M) (k : ℕ)
    (hk : (1204 / 1000 : ℝ) * (M : ℝ) * divstepAlpha ^ k < 1 ∨
      (Even k ∧ (1018 / 1000 : ℝ) * (M : ℝ) * divstepAlpha ^ k < 1)) :
    let res := divstep^[k] (1, f, g)
    res.2.2 = 0 ∧ res.2.1.natAbs = Int.gcd f g := by
  sorry

/-- **Theorem 4 (Concrete `secp256k1` and `P-521` Bounds for Standard `divsteps`).**
For all odd `f` and `0 ≤ g ≤ f ≤ 2^256` (`secp256k1`), `725` iterations suffice; for all odd `f`
and `0 ≤ g ≤ f ≤ 2^521` (`P-521`), `1474` iterations suffice. -/
theorem divstep_secp256k1_and_p521 :
    (∀ f g : ℤ, Odd f → 0 ≤ g → g ≤ f → f ≤ 2 ^ 256 →
      let res := divstep^[725] (1, f, g)
      res.2.2 = 0 ∧ res.2.1.natAbs = Int.gcd f g) ∧
    (∀ f g : ℤ, Odd f → 0 ≤ g → g ≤ f → f ≤ 2 ^ 521 →
      let res := divstep^[1474] (1, f, g)
      res.2.2 = 0 ∧ res.2.1.natAbs = Int.gcd f g) := by
  sorry

/-- **Theorem 5 (Universal All-`M` `hddivsteps` Termination & Correctness).** For every `M ≥ 1`,
`Odd f`, `0 ≤ g ≤ f ≤ M`, and `k` with `(1102 / 1000) * M * (3701 / 5000)^k < 1`, `k` iterations
of `hddivstep` from `(1, f, g)` terminate with `g_k = 0` and `|f_k| = gcd(f, g)`. -/
theorem hddivstep_universal_termination (M : ℕ) (hM : 1 ≤ M) (f g : ℤ)
    (hf : Odd f) (hg0 : 0 ≤ g) (hgf : g ≤ f) (hfM : f ≤ M) (k : ℕ)
    (hk : (1102 / 1000 : ℝ) * (M : ℝ) * (3701 / 5000 : ℝ) ^ k < 1) :
    let res := hddivstep^[k] (1, f, g)
    res.2.2 = 0 ∧ res.2.1.natAbs = Int.gcd f g := by
  sorry

/-- **Theorem 6 (Concrete `secp256k1` and `P-521` Bounds for `hddivsteps`).**
For all odd `f` and `0 ≤ g ≤ f ≤ 2^256` (`secp256k1`), `591` iterations suffice; for all odd `f`
and `0 ≤ g ≤ f ≤ 2^521` (`P-521`), `1201` iterations suffice. -/
theorem hddivstep_secp256k1_and_p521 :
    (∀ f g : ℤ, Odd f → 0 ≤ g → g ≤ f → f ≤ 2 ^ 256 →
      let res := hddivstep^[591] (1, f, g)
      res.2.2 = 0 ∧ res.2.1.natAbs = Int.gcd f g) ∧
    (∀ f g : ℤ, Odd f → 0 ≤ g → g ≤ f → f ≤ 2 ^ 521 →
      let res := hddivstep^[1201] (1, f, g)
      res.2.2 = 0 ∧ res.2.1.natAbs = Int.gcd f g) := by
  sorry

/-- **Theorem 7 (Exact Two-Sided Minimax Bound `2n - 1` for 2-Bit Signed-Choice `divstep2`).**
For every `n ≥ 1`, `2n - 1` iterations of `divstep2` from `(0, f, g)` always terminate with
`g = 0` and `|f| = gcd(f, g)` for all odd `f` and `0 ≤ g ≤ f < 2^n`, and this bound is exact:
there exist valid inputs still nonzero after `2n - 2` iterations. -/
theorem divstep2_exact_minimax (n : ℕ) (hn : 1 ≤ n) :
    (∀ f g : ℤ, Odd f → 0 ≤ g → g ≤ f → f < 2 ^ n →
      let res := divstep2^[2 * n - 1] (0, f, g)
      res.2.2 = 0 ∧ res.2.1.natAbs = Int.gcd f g) ∧
    (∃ f g : ℤ, Odd f ∧ 0 ≤ g ∧ g ≤ f ∧ f < 2 ^ n ∧
      (divstep2^[2 * n - 2] (0, f, g)).2.2 ≠ 0) := by
  sorry

/-- **Theorem 8 (4-Row Polyhedral Antinorm Bound for Reversible Quantum EEA).**
For all `p, x : ℕ` with `1 ≤ x` and `2 * x < p`, `2 * eeaLambda ^ (eeaBitWeight p x) ≤ eeaLambda ^ 2 * p`.
Consequently, whenever `p < 2^n` (`n ≥ 1`), `eeaBitWeight p x ≤ ⌈(3 / log₂(2 + √3)) * n⌉`
(giving `4 * eeaBitWeight p x ≤ 4 * ⌈c * n⌉` as in `arXiv:2607.13816`, Appendix A.1). -/
theorem eea_bitWeight_polyhedral_upper_bound :
    (∀ p x : ℕ, 1 ≤ x → 2 * x < p →
      2 * eeaLambda ^ eeaBitWeight p x ≤ eeaLambda ^ 2 * (p : ℝ)) ∧
    (∀ n p x : ℕ, 1 ≤ n → 1 ≤ x → 2 * x < p → p < 2 ^ n →
      eeaBitWeight p x ≤ Nat.ceil ((3 / Real.logb 2 (2 + Real.sqrt 3)) * (n : ℝ))) := by
  sorry

/-- **Theorem 9 (Exact Minimax 256-Bit Quantum EEA Quotient-Weight Bound `404` and `P-521` Bound `823`).**
Lean proves the Euclidean quotient-weight bounds: for all `1 ≤ x` and `2 * x < p < 2^256`,
`W = eeaBitWeight p x ≤ 404` (implying `N = 4W ≤ 1616` under the cited four-phase reversible EEA
cost model of `arXiv:2607.13816`, tightening `405` / `1620`), and this bound is tight over
`p < 2^256`, attained by a coprime pair `(p, x)` below the `secp256k1` prime
`2^256 - 2^32 - 977`; for `2 * x < p < 2^521`, `W = eeaBitWeight p x ≤ 823` (implying
`N = 4W ≤ 3292` under the four-phase cost model). -/
theorem eea_secp256k1_exact_and_p521 :
    (∀ p x : ℕ, 1 ≤ x → 2 * x < p → p < 2 ^ 256 → eeaBitWeight p x ≤ 404) ∧
    (∃ p x : ℕ, Nat.Coprime p x ∧ 1 ≤ x ∧ 2 * x < p ∧
      p < 2 ^ 256 - 2 ^ 32 - 977 ∧ eeaBitWeight p x = 404) ∧
    (∀ p x : ℕ, 1 ≤ x → 2 * x < p → p < 2 ^ 521 → eeaBitWeight p x ≤ 823) := by
  sorry

/-- **Theorem 10 (Asymptotic Sharpness of `3 / log₂(2 + √3)` for Binary-Quotient EEA).**
For every `k ≥ 1`, there exist coprime `p, x : ℕ` with `1 ≤ x`, `2 * x < p`,
`eeaBitWeight p x = 3 * k + 2`, and `p ≤ (1 + 2 / √3) * (2 + √3)^k`. -/
theorem eea_bitWeight_asymptotic_sharpness (k : ℕ) (hk : 1 ≤ k) :
    ∃ p x : ℕ,
      Nat.Coprime p x ∧
      1 ≤ x ∧
      2 * x < p ∧
      eeaBitWeight p x = 3 * k + 2 ∧
      (p : ℝ) ≤ (1 + 2 / Real.sqrt 3) * (2 + Real.sqrt 3) ^ k := by
  sorry

end SafeGCD
