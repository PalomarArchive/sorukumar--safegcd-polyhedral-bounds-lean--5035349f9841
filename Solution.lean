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

public import SafeGCD.Defs
import SafeGCD.DivstepBounds
import SafeGCD.HDDivstepBounds
import SafeGCD.Divstep2
import SafeGCD.QuantumEEA

/-!
# Complete Machine-Checked Proofs: Polyhedral Extremal-Norm Bounds for Modular Inversion

Exports all ten theorems from `Challenge.lean` with complete proofs containing no placeholders,
relying solely on standard axioms (`propext`, `Quot.sound`, `Classical.choice`).
-/

@[expose] public section

namespace SafeGCD

theorem divstep_jsr_upper_bound (w : List Bool) (hw : 0 < w.length)
    (hret : (divstepWord 1 w).1 = 1) (μ : ℂ) (v : Fin 2 → ℂ) (hv : v ≠ 0)
    (heig : ((divstepWord 1 w).2.map Complex.ofReal).mulVec v = μ • v) :
    ‖μ‖ ≤ divstepAlpha ^ w.length :=
  divstep_jsr_upper_bound_proof w hw hret μ v hv heig

theorem divstep_jsr_lower_bound :
    ∃ (w : List Bool) (v : Fin 2 → ℝ),
      w.length = 14 ∧
      (divstepWord 1 w).1 = 1 ∧
      v ≠ 0 ∧
      (divstepWord 1 w).2.mulVec v = (divstepAlpha ^ 14) • v :=
  divstep_jsr_lower_bound_proof

theorem divstep_universal_termination (M : ℕ) (hM : 1 ≤ M) (f g : ℤ)
    (hf : Odd f) (hg0 : 0 ≤ g) (hgf : g ≤ f) (hfM : f ≤ M) (k : ℕ)
    (hk : (1204 / 1000 : ℝ) * (M : ℝ) * divstepAlpha ^ k < 1 ∨
      (Even k ∧ (1018 / 1000 : ℝ) * (M : ℝ) * divstepAlpha ^ k < 1)) :
    let res := divstep^[k] (1, f, g)
    res.2.2 = 0 ∧ res.2.1.natAbs = Int.gcd f g :=
  divstep_universal_termination_proof M hM f g hf hg0 hgf hfM k hk

theorem divstep_secp256k1_and_p521 :
    (∀ f g : ℤ, Odd f → 0 ≤ g → g ≤ f → f ≤ 2 ^ 256 →
      let res := divstep^[725] (1, f, g)
      res.2.2 = 0 ∧ res.2.1.natAbs = Int.gcd f g) ∧
    (∀ f g : ℤ, Odd f → 0 ≤ g → g ≤ f → f ≤ 2 ^ 521 →
      let res := divstep^[1474] (1, f, g)
      res.2.2 = 0 ∧ res.2.1.natAbs = Int.gcd f g) :=
  divstep_secp256k1_and_p521_proof

theorem hddivstep_universal_termination (M : ℕ) (hM : 1 ≤ M) (f g : ℤ)
    (hf : Odd f) (hg0 : 0 ≤ g) (hgf : g ≤ f) (hfM : f ≤ M) (k : ℕ)
    (hk : (1102 / 1000 : ℝ) * (M : ℝ) * (3701 / 5000 : ℝ) ^ k < 1) :
    let res := hddivstep^[k] (1, f, g)
    res.2.2 = 0 ∧ res.2.1.natAbs = Int.gcd f g :=
  hddivstep_universal_termination_proof M hM f g hf hg0 hgf hfM k hk

theorem hddivstep_secp256k1_and_p521 :
    (∀ f g : ℤ, Odd f → 0 ≤ g → g ≤ f → f ≤ 2 ^ 256 →
      let res := hddivstep^[591] (1, f, g)
      res.2.2 = 0 ∧ res.2.1.natAbs = Int.gcd f g) ∧
    (∀ f g : ℤ, Odd f → 0 ≤ g → g ≤ f → f ≤ 2 ^ 521 →
      let res := hddivstep^[1201] (1, f, g)
      res.2.2 = 0 ∧ res.2.1.natAbs = Int.gcd f g) :=
  hddivstep_secp256k1_and_p521_proof

theorem divstep2_exact_minimax (n : ℕ) (hn : 1 ≤ n) :
    (∀ f g : ℤ, Odd f → 0 ≤ g → g ≤ f → f < 2 ^ n →
      let res := divstep2^[2 * n - 1] (0, f, g)
      res.2.2 = 0 ∧ res.2.1.natAbs = Int.gcd f g) ∧
    (∃ f g : ℤ, Odd f ∧ 0 ≤ g ∧ g ≤ f ∧ f < 2 ^ n ∧
      (divstep2^[2 * n - 2] (0, f, g)).2.2 ≠ 0) :=
  divstep2_exact_minimax_proof n hn

theorem eea_bitWeight_polyhedral_upper_bound :
    (∀ p x : ℕ, 1 ≤ x → 2 * x < p →
      2 * eeaLambda ^ eeaBitWeight p x ≤ eeaLambda ^ 2 * (p : ℝ)) ∧
    (∀ n p x : ℕ, 1 ≤ n → 1 ≤ x → 2 * x < p → p < 2 ^ n →
      eeaBitWeight p x ≤ Nat.ceil ((3 / Real.logb 2 (2 + Real.sqrt 3)) * (n : ℝ))) :=
  eea_bitWeight_polyhedral_upper_bound_proof

theorem eea_secp256k1_exact_and_p521 :
    (∀ p x : ℕ, 1 ≤ x → 2 * x < p → p < 2 ^ 256 → eeaBitWeight p x ≤ 404) ∧
    (∃ p x : ℕ, Nat.Coprime p x ∧ 1 ≤ x ∧ 2 * x < p ∧
      p < 2 ^ 256 - 2 ^ 32 - 977 ∧ eeaBitWeight p x = 404) ∧
    (∀ p x : ℕ, 1 ≤ x → 2 * x < p → p < 2 ^ 521 → eeaBitWeight p x ≤ 823) :=
  eea_secp256k1_exact_and_p521_proof

theorem eea_bitWeight_asymptotic_sharpness (k : ℕ) (hk : 1 ≤ k) :
    ∃ p x : ℕ,
      Nat.Coprime p x ∧
      1 ≤ x ∧
      2 * x < p ∧
      eeaBitWeight p x = 3 * k + 2 ∧
      (p : ℝ) ≤ (1 + 2 / Real.sqrt 3) * (2 + Real.sqrt 3) ^ k :=
  eea_bitWeight_asymptotic_sharpness_proof k hk

end SafeGCD
