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
# Shared Definitions for SafeGCD Polyhedral Bounds

Matches `Challenge.lean` definitionally so that `Solution.lean` exports the exact same public
definitions and theorem types without importing `Challenge.lean`.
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

end SafeGCD
