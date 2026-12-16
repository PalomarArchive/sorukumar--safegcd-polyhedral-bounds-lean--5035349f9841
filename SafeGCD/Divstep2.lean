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

public import SafeGCD.Common

/-!
# Pillar 3: Exact Minimax Bound `2n - 1` for Fused Divide-by-4 `divstep2`

Proves Theorem 7 (`divstep2_exact_minimax`) for `divstep2`, a fused divide-by-4 variant of the
Brent–Kung (1985) Algorithm PM / Bernstein–Yang (2019, §8.6) `pmdivstep` plus-or-minus recurrence:
1. The weighted-box polyhedral Lyapunov potential `Φ(δ, f, g) = max (2^(-δ) * f^2) (2^δ * g^2)`
   contracts by at least `1/2` on every `divstep2` iteration (assuming `Odd f`).
2. Every iteration flips the parity of `δ` (`δ_k ≡ k (mod 2)`), preserves `Odd f` and `Int.gcd f g`,
   and fixes `(f, 0)`.
3. After `2n - 1` iterations from `(0, f, g)` with `0 ≤ g ≤ f < 2^n`, `Φ < 2` while `δ_{2n-1}` is
   odd (`≠ 0`), forcing `g_{2n-1} = 0` and `|f_{2n-1}| = gcd(f, g)`.
4. Matching lower bound: `(1, 1)` (for `n = 1`) and `(2^n - 1, 2^(n-1))` (for `n ≥ 2`) still have
   `g ≠ 0` after `2n - 2` iterations.
-/

@[expose] public section

namespace SafeGCD

/-- Exact weighted-box Lyapunov potential `Φ(δ, f, g) = max (2^(-δ) * f^2) (2^δ * g^2)`. -/
noncomputable def divstep2Phi (s : ℤ × ℤ × ℤ) : ℝ :=
  max ((2 : ℝ) ^ (-s.1) * (s.2.1 : ℝ) ^ 2) ((2 : ℝ) ^ s.1 * (s.2.2 : ℝ) ^ 2)

lemma divstep2_preserves_odd {δ f g : ℤ} (hf : Odd f) : Odd (divstep2 (δ, f, g)).2.1 := by
  unfold divstep2
  dsimp only
  by_cases hg : g % 2 = 0
  · simp [hg, hf]
  · simp only [hg, ↓reduceIte]
    by_cases hd : 0 < δ
    · simp [hd, odd_of_mod_two_ne_zero hg]
    · simp [hd, hf]

lemma divstep2_preserves_gcd {δ f g : ℤ} (hf : Odd f) :
    Int.gcd (divstep2 (δ, f, g)).2.1 (divstep2 (δ, f, g)).2.2 = Int.gcd f g := by
  unfold divstep2
  dsimp only
  by_cases hg : g % 2 = 0
  · simp only [hg, ↓reduceIte]
    exact int_gcd_div_two_of_odd_left hf hg
  · simp only [hg, ↓reduceIte]
    have hgo : Odd g := odd_of_mod_two_ne_zero hg
    by_cases h4 : (g - f) % 4 = 0
    · simp only [h4, ↓reduceIte]
      by_cases hd : 0 < δ
      · simp only [hd, ↓reduceIte]
        rw [int_gcd_div_four_of_odd_left hgo h4, int_gcd_sub_left]
      · simp only [hd, ↓reduceIte]
        rw [int_gcd_div_four_of_odd_left hf h4, int_gcd_sub_right]
    · have h4p : (g + f) % 4 = 0 := by rcases hf with ⟨k, rfl⟩; omega
      simp only [h4, ↓reduceIte]
      by_cases hd : 0 < δ
      · simp only [hd, ↓reduceIte]
        rw [int_gcd_div_four_of_odd_left hgo h4p, int_gcd_add_comm_left]
      · simp only [hd, ↓reduceIte]
        rw [int_gcd_div_four_of_odd_left hf h4p, int_gcd_add_left]

lemma divstep2_delta_parity (s : ℤ × ℤ × ℤ) : (divstep2 s).1 % 2 = (s.1 + 1) % 2 := by
  rcases s with ⟨δ, f, g⟩
  unfold divstep2
  dsimp only
  split_ifs <;> omega

lemma divstep2_iter_invariants (k : ℕ) (δ f g : ℤ) (hf : Odd f) :
    Odd (divstep2^[k] (δ, f, g)).2.1 ∧
    Int.gcd (divstep2^[k] (δ, f, g)).2.1 (divstep2^[k] (δ, f, g)).2.2 = Int.gcd f g ∧
    (divstep2^[k] (δ, f, g)).1 % 2 = (δ + k) % 2 := by
  induction k with
  | zero => simp [hf]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with ⟨hodd, hgcd, hpar⟩
    refine ⟨divstep2_preserves_odd hodd, ?_, ?_⟩
    · rw [divstep2_preserves_gcd hodd, hgcd]
    · rw [divstep2_delta_parity]
      omega

/-- Core one-step Lyapunov contraction: `Φ(divstep2 s) ≤ (1 / 2) * Φ(s)` whenever `Odd s.2.1`. -/
lemma divstep2Phi_step {δ f g : ℤ} (hf : Odd f) :
    divstep2Phi (divstep2 (δ, f, g)) ≤ (1 / 2 : ℝ) * divstep2Phi (δ, f, g) := by
  set P := divstep2Phi (δ, f, g)
  have hP1 : (2 : ℝ) ^ (-δ) * (f : ℝ) ^ 2 ≤ P := le_max_left _ _
  have hP2 : (2 : ℝ) ^ δ * (g : ℝ) ^ 2 ≤ P := le_max_right _ _
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have h2n : (0 : ℝ) < (2 : ℝ) ^ (-δ) := zpow_pos h2pos (-δ)
  have h2p : (0 : ℝ) < (2 : ℝ) ^ δ := zpow_pos h2pos δ
  unfold divstep2
  dsimp only
  by_cases hg : g % 2 = 0
  · simp only [hg, ↓reduceIte]
    -- Branch E: g even
    have hge : ((g / 2 : ℤ) : ℝ) = (g : ℝ) / 2 := by
      have : 2 * (g / 2) = g := by omega
      have : (2 : ℝ) * ((g / 2 : ℤ) : ℝ) = (g : ℝ) := by exact_mod_cast this
      linarith
    simp only [divstep2Phi, hge]
    refine max_le ?_ ?_
    · have hexp : (2 : ℝ) ^ (-(δ + 1)) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-δ) := by
        rw [show -(δ + 1) = -δ + (-1) by ring, zpow_add₀ h2pos.ne', zpow_neg_one]
        ring
      rw [hexp, mul_assoc]
      exact mul_le_mul_of_nonneg_left hP1 (by norm_num)
    · have hexp : (2 : ℝ) ^ (δ + 1) = 2 * (2 : ℝ) ^ δ := by
        rw [zpow_add₀ h2pos.ne', zpow_one]; ring
      rw [hexp]
      nlinarith
  · simp only [hg, ↓reduceIte]
    -- Common odd-step bound for `g'` with `4 * g' = g ± f`:
    have hg'_sq : ∀ g' : ℤ, ((g' : ℝ) = ((g : ℝ) - (f : ℝ)) / 4 ∨ (g' : ℝ) = ((g : ℝ) + (f : ℝ)) / 4) →
        (g' : ℝ) ^ 2 ≤ ((g : ℝ) ^ 2 + (f : ℝ) ^ 2) / 8 := by
      intro g' h
      rcases h with h | h <;> rw [h]
      · nlinarith [sq_nonneg ((g : ℝ) + (f : ℝ))]
      · nlinarith [sq_nonneg ((g : ℝ) - (f : ℝ))]
    set g' := if (g - f) % 4 = 0 then (g - f) / 4 else (g + f) / 4
    have hg'_eq : (g' : ℝ) = ((g : ℝ) - (f : ℝ)) / 4 ∨ (g' : ℝ) = ((g : ℝ) + (f : ℝ)) / 4 := by
      dsimp only [g']
      by_cases h4 : (g - f) % 4 = 0
      · left
        simp only [h4, ↓reduceIte]
        have : 4 * ((g - f) / 4) = g - f := by omega
        have : (4 : ℝ) * (((g - f) / 4 : ℤ) : ℝ) = (g : ℝ) - (f : ℝ) := by exact_mod_cast this
        linarith
      · right
        have h4p : (g + f) % 4 = 0 := by rcases hf with ⟨k, rfl⟩; omega
        simp only [h4, ↓reduceIte]
        have : 4 * ((g + f) / 4) = g + f := by omega
        have : (4 : ℝ) * (((g + f) / 4 : ℤ) : ℝ) = (g : ℝ) + (f : ℝ) := by exact_mod_cast this
        linarith
    have hsq := hg'_sq g' hg'_eq
    by_cases hd : 0 < δ
    · simp only [hd, ↓reduceIte, divstep2Phi]
      refine max_le ?_ ?_
      · have hexp : (2 : ℝ) ^ (-(1 - δ)) = (1 / 2 : ℝ) * (2 : ℝ) ^ δ := by
          rw [show -(1 - δ) = δ + (-1) by ring, zpow_add₀ h2pos.ne', zpow_neg_one]; ring
        rw [hexp, mul_assoc]
        exact mul_le_mul_of_nonneg_left hP2 (by norm_num)
      · have hexp : (2 : ℝ) ^ (1 - δ) = 2 * (2 : ℝ) ^ (-δ) := by
          rw [show (1 - δ : ℤ) = (-δ) + 1 by ring, zpow_add₀ h2pos.ne', zpow_one]; ring
        have h2m2d : (2 : ℝ) ^ (-2 * δ) ≤ 1 :=
          zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
        have hconv : (2 : ℝ) ^ (-δ) * (g : ℝ) ^ 2 ≤ P := by
          have : (2 : ℝ) ^ (-δ) = (2 : ℝ) ^ (-2 * δ) * (2 : ℝ) ^ δ := by
            rw [← zpow_add₀ h2pos.ne']; congr 1; ring
          rw [this, mul_assoc]
          calc (2 : ℝ) ^ (-2 * δ) * ((2 : ℝ) ^ δ * (g : ℝ) ^ 2)
              ≤ 1 * ((2 : ℝ) ^ δ * (g : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_right h2m2d (mul_nonneg h2p.le (sq_nonneg _))
            _ = (2 : ℝ) ^ δ * (g : ℝ) ^ 2 := one_mul _
            _ ≤ P := hP2
        rw [hexp]
        calc 2 * (2 : ℝ) ^ (-δ) * (g' : ℝ) ^ 2
            ≤ 2 * (2 : ℝ) ^ (-δ) * (((g : ℝ) ^ 2 + (f : ℝ) ^ 2) / 8) :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = (1 / 4 : ℝ) * ((2 : ℝ) ^ (-δ) * (g : ℝ) ^ 2 + (2 : ℝ) ^ (-δ) * (f : ℝ) ^ 2) := by ring
          _ ≤ (1 / 4 : ℝ) * (P + P) := by linarith
          _ = (1 / 2 : ℝ) * P := by ring
    · simp only [hd, ↓reduceIte, divstep2Phi]
      refine max_le ?_ ?_
      · have hexp : (2 : ℝ) ^ (-(δ + 1)) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-δ) := by
          rw [show -(δ + 1) = -δ + (-1) by ring, zpow_add₀ h2pos.ne', zpow_neg_one]; ring
        rw [hexp, mul_assoc]
        exact mul_le_mul_of_nonneg_left hP1 (by norm_num)
      · have hexp : (2 : ℝ) ^ (δ + 1) = 2 * (2 : ℝ) ^ δ := by
          rw [zpow_add₀ h2pos.ne', zpow_one]; ring
        have h22d : (2 : ℝ) ^ (2 * δ) ≤ 1 :=
          zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
        have hconv : (2 : ℝ) ^ δ * (f : ℝ) ^ 2 ≤ P := by
          have : (2 : ℝ) ^ δ = (2 : ℝ) ^ (2 * δ) * (2 : ℝ) ^ (-δ) := by
            rw [← zpow_add₀ h2pos.ne']; congr 1; ring
          rw [this, mul_assoc]
          calc (2 : ℝ) ^ (2 * δ) * ((2 : ℝ) ^ (-δ) * (f : ℝ) ^ 2)
              ≤ 1 * ((2 : ℝ) ^ (-δ) * (f : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_right h22d (mul_nonneg h2n.le (sq_nonneg _))
            _ = (2 : ℝ) ^ (-δ) * (f : ℝ) ^ 2 := one_mul _
            _ ≤ P := hP1
        rw [hexp]
        calc 2 * (2 : ℝ) ^ δ * (g' : ℝ) ^ 2
            ≤ 2 * (2 : ℝ) ^ δ * (((g : ℝ) ^ 2 + (f : ℝ) ^ 2) / 8) :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = (1 / 4 : ℝ) * ((2 : ℝ) ^ δ * (g : ℝ) ^ 2 + (2 : ℝ) ^ δ * (f : ℝ) ^ 2) := by ring
          _ ≤ (1 / 4 : ℝ) * (P + P) := by linarith
          _ = (1 / 2 : ℝ) * P := by ring

lemma divstep2Phi_iter (k : ℕ) (δ f g : ℤ) (hf : Odd f) :
    divstep2Phi (divstep2^[k] (δ, f, g)) ≤ (1 / 2 : ℝ) ^ k * divstep2Phi (δ, f, g) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    have hodd := (divstep2_iter_invariants k δ f g hf).1
    calc divstep2Phi (divstep2 (divstep2^[k] (δ, f, g)))
        ≤ (1 / 2 : ℝ) * divstep2Phi (divstep2^[k] (δ, f, g)) := divstep2Phi_step hodd
      _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * divstep2Phi (δ, f, g)) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k * divstep2Phi (δ, f, g) := by ring

/-- Helper for the exact lower bound: `m` even-halving steps divide `2^m` down to `1`. -/
lemma divstep2_pow_two_steps (m : ℕ) (δ f : ℤ) :
    divstep2^[m] (δ, f, (2 : ℤ) ^ m) = (δ + m, f, 1) := by
  induction m generalizing δ with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    have hstep : divstep2 (δ, f, (2 : ℤ) ^ (m + 1)) = (δ + 1, f, (2 : ℤ) ^ m) := by
      unfold divstep2
      have hmod : ((2 : ℤ) ^ (m + 1)) % 2 = 0 := by rw [pow_succ']; omega
      have hdiv : ((2 : ℤ) ^ (m + 1)) / 2 = (2 : ℤ) ^ m := by
        rw [pow_succ', Int.mul_ediv_cancel_left _ (by norm_num)]
      simp [hmod, hdiv]
    rw [hstep, ih (δ + 1)]
    exact Prod.ext (by push_cast; ring) (Prod.ext rfl rfl)

/-- Complete proof of Theorem 7 (`divstep2_exact_minimax`). -/
theorem divstep2_exact_minimax_proof (n : ℕ) (hn : 1 ≤ n) :
    (∀ f g : ℤ, Odd f → 0 ≤ g → g ≤ f → f < 2 ^ n →
      let res := divstep2^[2 * n - 1] (0, f, g)
      res.2.2 = 0 ∧ res.2.1.natAbs = Int.gcd f g) ∧
    (∃ f g : ℤ, Odd f ∧ 0 ≤ g ∧ g ≤ f ∧ f < 2 ^ n ∧
      (divstep2^[2 * n - 2] (0, f, g)).2.2 ≠ 0) := by
  constructor
  · intro f g hf hg0 hgf hf2
    set k := 2 * n - 1
    set res := divstep2^[k] (0, f, g)
    have hinv := divstep2_iter_invariants k 0 f g hf
    have hphi := divstep2Phi_iter k 0 f g hf
    have hf_lt : (f : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast hf2
    have hgf_r : (g : ℝ) ≤ (f : ℝ) := by exact_mod_cast hgf
    have hg0_r : (0 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg0
    have hphi0 : divstep2Phi (0, f, g) < (2 : ℝ) ^ (2 * n) := by
      simp only [divstep2Phi, neg_zero, zpow_zero, one_mul]
      have hfsq : (f : ℝ) ^ 2 < (2 : ℝ) ^ (2 * n) := by
        rw [mul_comm, pow_mul]
        nlinarith
      have hgsq : (g : ℝ) ^ 2 ≤ (f : ℝ) ^ 2 := by nlinarith
      exact max_lt hfsq (lt_of_le_of_lt hgsq hfsq)
    have hphi_lt : divstep2Phi res < 2 := by
      have hk1 : (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ (2 * n) = 2 := by
        have hkn : k + 1 = 2 * n := by omega
        rw [← hkn, pow_succ, one_div_pow]
        field_simp
      calc divstep2Phi res
          ≤ (1 / 2 : ℝ) ^ k * divstep2Phi (0, f, g) := hphi
        _ < (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ (2 * n) :=
            mul_lt_mul_of_pos_left hphi0 (by positivity)
        _ = 2 := hk1
    have hg_zero : res.2.2 = 0 := by
      by_contra hgnz
      have hfnz : res.2.1 ≠ 0 := by
        rcases hinv.1 with ⟨m, hm⟩
        change res.2.1 = 2 * m + 1 at hm
        omega
      have hf1 : (1 : ℝ) ≤ (res.2.1 : ℝ) ^ 2 := by
        have : (1 : ℤ) ≤ res.2.1 ^ 2 := by
          rcases lt_or_gt_of_ne hfnz with h | h <;> nlinarith
        exact_mod_cast this
      have hg1 : (1 : ℝ) ≤ (res.2.2 : ℝ) ^ 2 := by
        have : (1 : ℤ) ≤ res.2.2 ^ 2 := by
          rcases lt_or_gt_of_ne hgnz with h | h <;> nlinarith
        exact_mod_cast this
      have hδne : res.1 ≠ 0 := by
        have hpar : res.1 % 2 = (0 + (k : ℤ)) % 2 := hinv.2.2
        have hkodd : (k : ℤ) % 2 = 1 := by omega
        omega
      rcases lt_or_gt_of_ne hδne with hδlt | hδgt
      · have hle : (1 : ℤ) ≤ -res.1 := by omega
        have h2ge : (2 : ℝ) ≤ (2 : ℝ) ^ (-res.1) := by
          simpa using (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle)
        have : (2 : ℝ) ≤ divstep2Phi res :=
          le_trans (by nlinarith) (le_max_left _ _)
        linarith
      · have hle : (1 : ℤ) ≤ res.1 := by omega
        have h2ge : (2 : ℝ) ≤ (2 : ℝ) ^ res.1 := by
          simpa using (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle)
        have : (2 : ℝ) ≤ divstep2Phi res :=
          le_trans (by nlinarith) (le_max_right _ _)
        linarith
    refine ⟨hg_zero, ?_⟩
    have hgcd := hinv.2.1
    rw [hg_zero, Int.gcd_zero_right] at hgcd
    exact hgcd
  · -- Matching lower bound: `(1, 1)` for `n = 1`, `(2^n - 1, 2^(n-1))` for `n ≥ 2`.
    by_cases hn1 : n = 1
    · subst hn1
      refine ⟨1, 1, ⟨0, rfl⟩, by norm_num, by norm_num, by norm_num, ?_⟩
      simp
    · have hn2 : 2 ≤ n := by omega
      refine ⟨(2 : ℤ) ^ n - 1, (2 : ℤ) ^ (n - 1), ?_, ?_, ?_, ?_, ?_⟩
      · refine ⟨(2 : ℤ) ^ (n - 1) - 1, ?_⟩
        have : (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
        omega
      · positivity
      · have h1 : (2 : ℤ) ^ (n - 1) ≥ 2 := by
          have : (2 : ℤ) ^ 1 ≤ (2 : ℤ) ^ (n - 1) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          simpa using this
        have h2 : (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
        omega
      · omega
      · -- Split `2n - 2 = (n - 2) + (1 + (n - 1))`.
        have hsplit : 2 * n - 2 = (n - 2) + (1 + (n - 1)) := by omega
        rw [hsplit, Function.iterate_add_apply, Function.iterate_add_apply,
          Function.iterate_one]
        rw [divstep2_pow_two_steps (n - 1) 0 ((2 : ℤ) ^ n - 1)]
        have hS : divstep2 (0 + ↑(n - 1), (2 : ℤ) ^ n - 1, 1) =
            (2 - (n : ℤ), 1, (2 : ℤ) ^ (n - 2)) := by
          unfold divstep2
          have hdpos : (0 : ℤ) < 0 + ↑(n - 1) := by omega
          have h4div : (4 : ℤ) ∣ (2 : ℤ) ^ n := by
            rw [show n = 2 + (n - 2) by omega, pow_add]
            exact ⟨(2 : ℤ) ^ (n - 2), by ring⟩
          rcases h4div with ⟨q, hq⟩
          have hmod4_sub : (1 - ((2 : ℤ) ^ n - 1)) % 4 ≠ 0 := by omega
          have hdiv4_add : (1 + ((2 : ℤ) ^ n - 1)) / 4 = (2 : ℤ) ^ (n - 2) := by
            have h1 : 1 + ((2 : ℤ) ^ n - 1) = 4 * (2 : ℤ) ^ (n - 2) := by
              conv_lhs => rw [show n = 2 + (n - 2) by omega, pow_add]
              ring
            rw [h1, Int.mul_ediv_cancel_left _ (by norm_num)]
          simp only [show (1 : ℤ) % 2 ≠ 0 by norm_num, ↓reduceIte, hmod4_sub, hdpos, hdiv4_add]
          exact Prod.ext (by omega) (Prod.ext rfl rfl)
        rw [hS, divstep2_pow_two_steps (n - 2) (2 - (n : ℤ)) 1]
        norm_num

end SafeGCD
