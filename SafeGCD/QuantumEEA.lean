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
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Pillar 4: Reversible Quantum Proos–Zalka EEA 4-Row Polyhedral Antinorm

Formalizes and sharpens Appendix A.1 of `arXiv:2607.13816`, proving Theorems 8, 9, and 10:
- Exact 4-row polyhedral antinorm `F(a, b) = min_{0 ≤ j ≤ 3} u_j · (a, b)` over `λ = (2 + √3)^(1/3)`.
- Universal bound `2 * eeaLambda ^ (eeaBitWeight p x) ≤ eeaLambda ^ 2 * p` stated for all `p, x : ℕ`
  with `1 ≤ x` and `2 * x < p` (not only prime `p`), implying `eeaBitWeight p x ≤ ⌈c * n⌉` for all
  `p < 2^n` (`c = 3 / log₂(2 + √3)`).
- Tightened 256-bit (`n = 256`) bound `eeaBitWeight p x ≤ 404` (`N = 1616`, improving
  `arXiv:2607.13816`'s `405` / `1620` by 4 steps), exact minimax over all `2 * x < p < 2^256` and
  attained by an explicit coprime pair below `2^256 - 2^32 - 977`, plus the `P-521` bound
  `eeaBitWeight p x ≤ 823` (`N ≤ 3292`).
- Explicit infinite alternating-quotient coprime family `(p_k, x_k)` with `eeaBitWeight p_k x_k = 3k + 2`
  and `p_k ≤ (1 + 2 / √3) * (2 + √3)^k`, proving asymptotic sharpness of `c = 3 / log₂(2 + √3)`.
-/

@[expose] public section

namespace SafeGCD

/-! ### Algebraic Identities and 5-Digit Bounds on `λ = (2 + √3)^(1/3)` -/

lemma eeaLambda_pos : 0 < eeaLambda := by
  unfold eeaLambda
  positivity

lemma eeaLambda_cube : eeaLambda ^ 3 = 2 + Real.sqrt 3 := by
  unfold eeaLambda
  have hpos : (0 : ℝ) ≤ 2 + Real.sqrt 3 := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hpos]
  norm_num

lemma eeaLambda_minpoly : eeaLambda ^ 6 - 4 * eeaLambda ^ 3 + 1 = 0 := by
  have h3 := eeaLambda_cube
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h6 : eeaLambda ^ 6 = (eeaLambda ^ 3) ^ 2 := by ring
  rw [h6, h3]
  nlinarith

lemma eeaLambda_bounds : (155113 / 100000 : ℝ) < eeaLambda ∧ eeaLambda < (155114 / 100000 : ℝ) := by
  have hs_lo : (173205 / 100000 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hs_hi : Real.sqrt 3 < (173206 / 100000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h3 := eeaLambda_cube
  have hpos := eeaLambda_pos
  constructor
  · by_contra h
    push Not at h
    have hpow : eeaLambda ^ 3 ≤ (155113 / 100000 : ℝ) ^ 3 :=
      pow_le_pow_left₀ hpos.le h 3
    norm_num at hpow
    linarith
  · by_contra h
    push Not at h
    have hpow : (155114 / 100000 : ℝ) ^ 3 ≤ eeaLambda ^ 3 :=
      pow_le_pow_left₀ (by norm_num) h 3
    norm_num at hpow
    linarith

lemma eeaLambda_gt_one : 1 < eeaLambda := by linarith [eeaLambda_bounds.1]
lemma eeaLambda_lt_two : eeaLambda < 2 := by linarith [eeaLambda_bounds.2]

/-- Certified degree-5 polynomial positivity helper over `λ ∈ (155113/100000, 155114/100000)`. -/
lemma eeaPoly_nonneg (c0 c1 c2 c3 c4 c5 : ℚ)
    (hcert : (0 : ℚ) ≤
      c0 +
      (if 0 ≤ c1 then c1 * (155113 / 100000) else c1 * (155114 / 100000)) +
      (if 0 ≤ c2 then c2 * (155113 / 100000) ^ 2 else c2 * (155114 / 100000) ^ 2) +
      (if 0 ≤ c3 then c3 * (155113 / 100000) ^ 3 else c3 * (155114 / 100000) ^ 3) +
      (if 0 ≤ c4 then c4 * (155113 / 100000) ^ 4 else c4 * (155114 / 100000) ^ 4) +
      (if 0 ≤ c5 then c5 * (155113 / 100000) ^ 5 else c5 * (155114 / 100000) ^ 5)) :
    0 ≤ (c0 : ℝ) + (c1 : ℝ) * eeaLambda + (c2 : ℝ) * eeaLambda ^ 2 +
        (c3 : ℝ) * eeaLambda ^ 3 + (c4 : ℝ) * eeaLambda ^ 4 + (c5 : ℝ) * eeaLambda ^ 5 := by
  have hb := eeaLambda_bounds
  have hlo : (0 : ℝ) ≤ 155113 / 100000 := by norm_num
  have hp : ∀ k : ℕ, (155113 / 100000 : ℝ) ^ k ≤ eeaLambda ^ k ∧
      eeaLambda ^ k ≤ (155114 / 100000 : ℝ) ^ k := fun k =>
    ⟨pow_le_pow_left₀ hlo hb.1.le k, pow_le_pow_left₀ eeaLambda_pos.le hb.2.le k⟩
  have hterm : ∀ (c : ℚ) (k : ℕ),
      ((if 0 ≤ c then c * (155113 / 100000) ^ k else c * (155114 / 100000) ^ k : ℚ) : ℝ) ≤
        (c : ℝ) * eeaLambda ^ k := by
    intro c k
    split_ifs with hc
    · have hcR : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
      push_cast
      exact mul_le_mul_of_nonneg_left (hp k).1 hcR
    · have hcR : (c : ℝ) ≤ 0 := by
        have : c ≤ 0 := le_of_not_ge hc
        exact_mod_cast this
      push_cast
      exact mul_le_mul_of_nonpos_left (hp k).2 hcR
  have h1 := hterm c1 1
  have h2 := hterm c2 2
  have h3 := hterm c3 3
  have h4 := hterm c4 4
  have h5 := hterm c5 5
  simp only [pow_one] at h1
  have hcertR : (0 : ℝ) ≤
      (c0 : ℝ) +
      ((if 0 ≤ c1 then c1 * (155113 / 100000) else c1 * (155114 / 100000) : ℚ) : ℝ) +
      ((if 0 ≤ c2 then c2 * (155113 / 100000) ^ 2 else c2 * (155114 / 100000) ^ 2 : ℚ) : ℝ) +
      ((if 0 ≤ c3 then c3 * (155113 / 100000) ^ 3 else c3 * (155114 / 100000) ^ 3 : ℚ) : ℝ) +
      ((if 0 ≤ c4 then c4 * (155113 / 100000) ^ 4 else c4 * (155114 / 100000) ^ 4 : ℚ) : ℝ) +
      ((if 0 ≤ c5 then c5 * (155113 / 100000) ^ 5 else c5 * (155114 / 100000) ^ 5 : ℚ) : ℝ) := by
    exact_mod_cast hcert
  linarith

/-! ### The 4-Row Polyhedral Antinorm `F(a, b)` -/

noncomputable def eeaU0 : ℝ × ℝ := (eeaLambda ^ 3 - 1, 1)
noncomputable def eeaU1 : ℝ × ℝ := (eeaLambda ^ 2, eeaLambda ^ 5 - 3 * eeaLambda ^ 2)
noncomputable def eeaU2 : ℝ × ℝ := (-eeaLambda ^ 5 + 5 * eeaLambda ^ 2, -eeaLambda ^ 5 + 4 * eeaLambda ^ 2)
noncomputable def eeaU3 : ℝ × ℝ := (-2 * eeaLambda ^ 4 + 9 * eeaLambda, -eeaLambda ^ 4 + 5 * eeaLambda)

noncomputable def eeaRow (u : ℝ × ℝ) (a b : ℝ) : ℝ := u.1 * a + u.2 * b

noncomputable def eeaF (a b : ℝ) : ℝ :=
  min (min (eeaRow eeaU0 a b) (eeaRow eeaU1 a b))
      (min (eeaRow eeaU2 a b) (eeaRow eeaU3 a b))

lemma eeaU_pos :
    (0 ≤ eeaU0.1 ∧ 0 ≤ eeaU0.2) ∧
    (0 ≤ eeaU1.1 ∧ 0 ≤ eeaU1.2) ∧
    (0 ≤ eeaU2.1 ∧ 0 ≤ eeaU2.2) ∧
    (0 ≤ eeaU3.1 ∧ 0 ≤ eeaU3.2) := by
  refine ⟨⟨?_, by norm_num [eeaU0]⟩, ⟨by simp only [eeaU1]; positivity, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have h := eeaPoly_nonneg (-1) 0 0 1 0 0 (by norm_num); push_cast at h; simp only [eeaU0]; linarith
  · have h := eeaPoly_nonneg 0 0 (-3) 0 0 1 (by norm_num); push_cast at h; simp only [eeaU1]; linarith
  · have h := eeaPoly_nonneg 0 0 5 0 0 (-1) (by norm_num); push_cast at h; simp only [eeaU2]; linarith
  · have h := eeaPoly_nonneg 0 0 4 0 0 (-1) (by norm_num); push_cast at h; simp only [eeaU2]; linarith
  · have h := eeaPoly_nonneg 0 9 0 0 (-2) 0 (by norm_num); push_cast at h; simp only [eeaU3]; linarith
  · have h := eeaPoly_nonneg 0 5 0 0 (-1) 0 (by norm_num); push_cast at h; simp only [eeaU3]; linarith

lemma eeaF_mono {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    eeaF a₁ b₁ ≤ eeaF a₂ b₂ := by
  rcases eeaU_pos with ⟨⟨h01, h02⟩, ⟨h11, h12⟩, ⟨h21, h22⟩, ⟨h31, h32⟩⟩
  unfold eeaF eeaRow
  refine min_le_min (min_le_min ?_ ?_) (min_le_min ?_ ?_) <;> nlinarith

lemma eeaF_smul {c : ℝ} (hc : 0 ≤ c) (a b : ℝ) :
    eeaF (c * a) (c * b) = c * eeaF a b := by
  unfold eeaF eeaRow
  have h1 : ∀ u : ℝ × ℝ, u.1 * (c * a) + u.2 * (c * b) = c * (u.1 * a + u.2 * b) := fun _ => by ring
  simp only [h1, ← mul_min_of_nonneg _ _ hc]

lemma eeaF_le_u0 (a b : ℝ) : eeaF a b ≤ eeaRow eeaU0 a b :=
  le_trans (min_le_left _ _) (min_le_left _ _)
lemma eeaF_le_u1 (a b : ℝ) : eeaF a b ≤ eeaRow eeaU1 a b :=
  le_trans (min_le_left _ _) (min_le_right _ _)
lemma eeaF_le_u2 (a b : ℝ) : eeaF a b ≤ eeaRow eeaU2 a b :=
  le_trans (min_le_right _ _) (min_le_left _ _)
lemma eeaF_le_u3 (a b : ℝ) : eeaF a b ≤ eeaRow eeaU3 a b :=
  le_trans (min_le_right _ _) (min_le_right _ _)

/-- Cone dominance helper: if `w · (1, 0) ≥ h · (1, 0)` and `w · (1, 1) ≥ h · (1, 1)`, then
`w · (a, b) ≥ h · (a, b)` for all `0 ≤ b ≤ a`. -/
lemma cone_dom {w1 w2 h1 h2 a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    (h10 : h1 ≤ w1) (h11 : h1 + h2 ≤ w1 + w2) :
    h1 * a + h2 * b ≤ w1 * a + w2 * b := by
  have : (w1 * a + w2 * b) - (h1 * a + h2 * b) =
      (a - b) * (w1 - h1) + b * ((w1 + w2) - (h1 + h2)) := by ring
  nlinarith

/-- All 16 normalized transitions `u_j · (2^s a + b, a) ≥ λ^(s+1) * F(a, b)` for `s ∈ {0,1,2,3}`. -/
lemma eeaF_step_small (s : ℕ) (hs : s ≤ 3) {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    eeaLambda ^ (s + 1) * eeaF a b ≤ eeaF ((2 ^ s : ℝ) * a + b) a := by
  have hm := eeaLambda_minpoly
  have hlam := eeaLambda_pos.le
  -- Helper: to prove `λ^(s+1) * F(a, b) ≤ u_j · (q*a+b, a)` from a single row `u_k`.
  have from_single : ∀ (u h : ℝ × ℝ) (q : ℝ),
      eeaF a b ≤ eeaRow h a b →
      eeaLambda ^ (s + 1) * h.1 ≤ q * u.1 + u.2 →
      eeaLambda ^ (s + 1) * (h.1 + h.2) ≤ q * u.1 + u.2 + u.1 →
      eeaLambda ^ (s + 1) * eeaF a b ≤ eeaRow u (q * a + b) a := by
    intro u h q hFh hc10 hc11
    have hstep : eeaLambda ^ (s + 1) * eeaRow h a b ≤ eeaRow u (q * a + b) a := by
      have hL : eeaLambda ^ (s + 1) * eeaRow h a b =
          (eeaLambda ^ (s + 1) * h.1) * a + (eeaLambda ^ (s + 1) * h.2) * b := by
        simp [eeaRow]; ring
      have hR : eeaRow u (q * a + b) a = (q * u.1 + u.2) * a + u.1 * b := by
        simp [eeaRow]; ring
      rw [hL, hR]
      exact cone_dom hb hba hc10 (by linarith)
    exact le_trans (mul_le_mul_of_nonneg_left hFh (pow_nonneg hlam _)) hstep
  -- Case split on `s ∈ {0, 1, 2, 3}` and each of the 4 rows `u0..u3`.
  rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 by omega) with rfl | rfl | rfl | rfl
  · -- s = 0 (`q = 1`, `λ^1`)
    simp only [pow_zero]
    conv_rhs => unfold eeaF
    refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
    · -- (0, 0): exact u1
      refine from_single eeaU0 eeaU1 1 (eeaF_le_u1 a b) ?_ ?_
      · simp only [eeaU0, eeaU1]; ring_nf; linarith
      · simp only [eeaU0, eeaU1]; linear_combination hm
    · -- (1, 0): single u1
      refine from_single eeaU1 eeaU1 1 (eeaF_le_u1 a b) ?_ ?_
      · have h := eeaPoly_nonneg 0 0 (-2) (-1) 0 1 (by norm_num)
        push_cast at h; simp only [eeaU1]; linear_combination h
      · have h := eeaPoly_nonneg 1 0 (-1) (-2) 0 1 (by norm_num)
        push_cast at h; simp only [eeaU1]; linear_combination h + hm
    · -- (2, 0): exact u3
      refine from_single eeaU2 eeaU3 1 (eeaF_le_u3 a b) ?_ ?_
      · simp only [eeaU2, eeaU3]; ring_nf; linarith
      · simp only [eeaU2, eeaU3]; ring_nf; linarith
    · -- (3, 0): single u1
      refine from_single eeaU3 eeaU1 1 (eeaF_le_u1 a b) ?_ ?_
      · have h := eeaPoly_nonneg 0 14 0 (-1) (-3) 0 (by norm_num)
        push_cast at h; simp only [eeaU3, eeaU1]; linear_combination h
      · have h := eeaPoly_nonneg 1 23 0 (-2) (-5) 0 (by norm_num)
        push_cast at h; simp only [eeaU3, eeaU1]; linear_combination h + hm
  · -- s = 1 (`q = 2`, `λ^2`)
    simp only [pow_one]
    conv_rhs => unfold eeaF
    refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
    · -- (0, 1): conv (5/6) u0 + (1/6) u1
      have hconv : eeaF a b ≤ (5 / 6 : ℝ) * eeaRow eeaU0 a b + (1 / 6 : ℝ) * eeaRow eeaU1 a b := by
        linarith [eeaF_le_u0 a b, eeaF_le_u1 a b]
      have hstep : eeaLambda ^ 2 * ((5 / 6 : ℝ) * eeaRow eeaU0 a b + (1 / 6 : ℝ) * eeaRow eeaU1 a b) ≤
          eeaRow eeaU0 (2 * a + b) a := by
        have h10 : eeaLambda ^ 2 * ((5 / 6 : ℝ) * eeaU0.1 + (1 / 6 : ℝ) * eeaU1.1) ≤
            2 * eeaU0.1 + eeaU0.2 := by
          have h := eeaPoly_nonneg (-1) 0 (5 / 6) 2 (-1 / 6) (-5 / 6) (by norm_num)
          push_cast at h; simp only [eeaU0, eeaU1]; linarith
        have h11 : eeaLambda ^ 2 * ((5 / 6 : ℝ) * (eeaU0.1 + eeaU0.2) + (1 / 6 : ℝ) * (eeaU1.1 + eeaU1.2)) ≤
            2 * eeaU0.1 + eeaU0.2 + eeaU0.1 := by
          have h := eeaPoly_nonneg (-2) (1 / 6) 0 3 (-1 / 3) (-5 / 6) (by norm_num)
          push_cast at h; simp only [eeaU0, eeaU1]; linear_combination h + (1 / 6 : ℝ) * eeaLambda * hm
        have hL : eeaLambda ^ 2 * ((5 / 6 : ℝ) * eeaRow eeaU0 a b + (1 / 6 : ℝ) * eeaRow eeaU1 a b) =
            (eeaLambda ^ 2 * ((5 / 6 : ℝ) * eeaU0.1 + (1 / 6 : ℝ) * eeaU1.1)) * a +
            (eeaLambda ^ 2 * ((5 / 6 : ℝ) * eeaU0.2 + (1 / 6 : ℝ) * eeaU1.2)) * b := by
          simp [eeaRow]; ring
        have hR : eeaRow eeaU0 (2 * a + b) a = (2 * eeaU0.1 + eeaU0.2) * a + eeaU0.1 * b := by
          simp [eeaRow]; ring
        rw [hL, hR]
        exact cone_dom hb hba h10 (by linarith)
      exact le_trans (mul_le_mul_of_nonneg_left hconv (pow_nonneg hlam _)) hstep
    · -- (1, 1): exact u0
      refine from_single eeaU1 eeaU0 2 (eeaF_le_u0 a b) ?_ ?_
      · simp only [eeaU1, eeaU0]; ring_nf; linarith
      · simp only [eeaU1, eeaU0]; ring_nf; linarith
    · -- (2, 1): single u0
      refine from_single eeaU2 eeaU0 2 (eeaF_le_u0 a b) ?_ ?_
      · have h := eeaPoly_nonneg 0 0 15 0 0 (-4) (by norm_num)
        push_cast at h; simp only [eeaU2, eeaU0]; linear_combination h
      · have h := eeaPoly_nonneg 0 0 19 0 0 (-5) (by norm_num)
        push_cast at h; simp only [eeaU2, eeaU0]; linear_combination h
    · -- (3, 1): single u0
      refine from_single eeaU3 eeaU0 2 (eeaF_le_u0 a b) ?_ ?_
      · have h := eeaPoly_nonneg 0 23 1 0 (-5) (-1) (by norm_num)
        push_cast at h; simp only [eeaU3, eeaU0]; linear_combination h
      · have h := eeaPoly_nonneg 0 32 0 0 (-7) (-1) (by norm_num)
        push_cast at h; simp only [eeaU3, eeaU0]; linear_combination h
  · -- s = 2 (`q = 4`, `λ^3`)
    norm_num only
    conv_rhs => unfold eeaF
    refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
    · -- (0, 2): single u0
      refine from_single eeaU0 eeaU0 4 (eeaF_le_u0 a b) ?_ ?_
      · have h := eeaPoly_nonneg (-2) 0 0 1 0 0 (by norm_num)
        push_cast at h; simp only [eeaU0]; linear_combination h + hm
      · have h := eeaPoly_nonneg (-3) 0 0 1 0 0 (by norm_num)
        push_cast at h; simp only [eeaU0]; linear_combination h + hm
    · -- (1, 2): exact u2
      refine from_single eeaU1 eeaU2 4 (eeaF_le_u2 a b) ?_ ?_
      · simp only [eeaU1, eeaU2]; linear_combination -eeaLambda ^ 2 * hm
      · simp only [eeaU1, eeaU2]; linear_combination -2 * eeaLambda ^ 2 * hm
    · -- (2, 2): single u0
      refine from_single eeaU2 eeaU0 4 (eeaF_le_u0 a b) ?_ ?_
      · have h := eeaPoly_nonneg 1 0 24 (-3) 0 (-5) (by norm_num)
        push_cast at h; simp only [eeaU2, eeaU0]; linear_combination h + hm
      · have h := eeaPoly_nonneg 1 0 29 (-4) 0 (-6) (by norm_num)
        push_cast at h; simp only [eeaU2, eeaU0]; linear_combination h + hm
    · -- (3, 2): single u2
      refine from_single eeaU3 eeaU2 4 (eeaF_le_u2 a b) ?_ ?_
      · have h := eeaPoly_nonneg 0 41 (-1) 0 (-9) (-1) (by norm_num)
        push_cast at h; simp only [eeaU3, eeaU2]; linear_combination h - eeaLambda ^ 2 * hm
      · have h := eeaPoly_nonneg 0 50 (-2) 0 (-11) (-1) (by norm_num)
        push_cast at h; simp only [eeaU3, eeaU2]; linear_combination h - 2 * eeaLambda ^ 2 * hm
  · -- s = 3 (`q = 8`, `λ^4`)
    norm_num only
    conv_rhs => unfold eeaF
    refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
    · -- (0, 3): single u2
      refine from_single eeaU0 eeaU2 8 (eeaF_le_u2 a b) ?_ ?_
      · have h := eeaPoly_nonneg (-6) 0 0 3 0 0 (by norm_num)
        push_cast at h; simp only [eeaU0, eeaU2]; linear_combination h + (1 - eeaLambda ^ 3) * hm
      · have h := eeaPoly_nonneg (-7) 0 0 3 0 0 (by norm_num)
        push_cast at h; simp only [eeaU0, eeaU2]; linear_combination h + (1 - 2 * eeaLambda ^ 3) * hm
    · -- (1, 3): single u2
      refine from_single eeaU1 eeaU2 8 (eeaF_le_u2 a b) ?_ ?_
      · have h := eeaPoly_nonneg 1 0 5 (-5) 0 1 (by norm_num)
        push_cast at h; simp only [eeaU1, eeaU2]; linear_combination h + (1 - eeaLambda ^ 3) * hm
      · have h := eeaPoly_nonneg 1 0 6 (-6) 0 1 (by norm_num)
        push_cast at h; simp only [eeaU1, eeaU2]; linear_combination h + (1 - 2 * eeaLambda ^ 3) * hm
    · -- (2, 3): single u2
      refine from_single eeaU2 eeaU2 8 (eeaF_le_u2 a b) ?_ ?_
      · have h := eeaPoly_nonneg 1 0 44 (-5) 0 (-9) (by norm_num)
        push_cast at h; simp only [eeaU2]; linear_combination h + (1 - eeaLambda ^ 3) * hm
      · have h := eeaPoly_nonneg 1 0 49 (-6) 0 (-10) (by norm_num)
        push_cast at h; simp only [eeaU2]; linear_combination h + (1 - 2 * eeaLambda ^ 3) * hm
    · -- (3, 3): single u2
      refine from_single eeaU3 eeaU2 8 (eeaF_le_u2 a b) ?_ ?_
      · have h := eeaPoly_nonneg 1 77 0 (-5) (-17) 0 (by norm_num)
        push_cast at h; simp only [eeaU3, eeaU2]; linear_combination h + (1 - eeaLambda ^ 3) * hm
      · have h := eeaPoly_nonneg 1 86 0 (-6) (-19) 0 (by norm_num)
        push_cast at h; simp only [eeaU3, eeaU2]; linear_combination h + (1 - 2 * eeaLambda ^ 3) * hm

lemma eeaF_10 : eeaF 1 0 = eeaU3.1 := by
  unfold eeaF eeaRow
  simp only [mul_one, mul_zero, add_zero]
  have h03 : eeaU3.1 ≤ eeaU0.1 := by
    have h := eeaPoly_nonneg (-1) (-9) 0 1 2 0 (by norm_num); push_cast at h; simp only [eeaU0, eeaU3]; linarith
  have h13 : eeaU3.1 ≤ eeaU1.1 := by
    have h := eeaPoly_nonneg 0 (-9) 1 0 2 0 (by norm_num); push_cast at h; simp only [eeaU1, eeaU3]; linarith
  have h23 : eeaU3.1 ≤ eeaU2.1 := by
    have h := eeaPoly_nonneg 0 (-9) 5 0 2 (-1) (by norm_num); push_cast at h; simp only [eeaU2, eeaU3]; linarith
  exact le_antisymm (le_trans (min_le_right _ _) (min_le_right _ _))
    (le_min (le_min h03 h13) (le_min h23 le_rfl))

lemma eeaF_11 : eeaF 1 1 = eeaLambda * eeaF 1 0 := by
  rw [eeaF_10]
  have heq : eeaU2.1 + eeaU2.2 = eeaLambda * eeaU3.1 := by
    simp only [eeaU2, eeaU3]; ring
  rw [← heq]
  unfold eeaF eeaRow
  simp only [mul_one]
  have h02 : eeaU2.1 + eeaU2.2 ≤ eeaU0.1 + eeaU0.2 := by
    have h := eeaPoly_nonneg 0 0 (-9) 1 0 2 (by norm_num); push_cast at h; simp only [eeaU0, eeaU2]; linarith
  have h12 : eeaU2.1 + eeaU2.2 ≤ eeaU1.1 + eeaU1.2 := by
    have h := eeaPoly_nonneg 0 0 (-11) 0 0 3 (by norm_num); push_cast at h; simp only [eeaU1, eeaU2]; linarith
  have h32 : eeaU2.1 + eeaU2.2 ≤ eeaU3.1 + eeaU3.2 := by
    have h := eeaPoly_nonneg 0 14 (-9) 0 (-3) 2 (by norm_num); push_cast at h; simp only [eeaU3, eeaU2]; linarith
  exact le_antisymm (le_trans (min_le_right _ _) (min_le_left _ _))
    (le_min (le_min h02 h12) (le_min le_rfl h32))

lemma eeaF_21 : eeaF 2 1 = 2 * eeaU0.1 + eeaU0.2 := by
  unfold eeaF eeaRow
  simp only [mul_one]
  have h10 : 2 * eeaU0.1 + eeaU0.2 ≤ eeaU1.1 * 2 + eeaU1.2 := by
    have h := eeaPoly_nonneg 1 0 (-1) (-2) 0 1 (by norm_num); push_cast at h; simp only [eeaU0, eeaU1]; linarith
  have h20 : 2 * eeaU0.1 + eeaU0.2 ≤ eeaU2.1 * 2 + eeaU2.2 := by
    have h := eeaPoly_nonneg 1 0 14 (-2) 0 (-3) (by norm_num); push_cast at h; simp only [eeaU0, eeaU2]; linarith
  have h30 : 2 * eeaU0.1 + eeaU0.2 ≤ eeaU3.1 * 2 + eeaU3.2 := by
    have h := eeaPoly_nonneg 1 23 0 (-2) (-5) 0 (by norm_num); push_cast at h; simp only [eeaU0, eeaU3]; linarith
  have h00 : eeaU0.1 * 2 + eeaU0.2 = 2 * eeaU0.1 + eeaU0.2 := by ring
  rw [h00]
  exact le_antisymm (le_trans (min_le_left _ _) (min_le_left _ _))
    (le_min (le_min le_rfl h10) (le_min h20 h30))

lemma eeaF_21_pos : 0 < eeaF 2 1 := by
  rw [eeaF_21]
  have h := eeaPoly_nonneg (-2) 0 0 2 0 0 (by norm_num)
  push_cast at h; simp only [eeaU0]; linarith

/-- Full Lemma A.1 (13): `λ^(⌊log₂ q⌋ + 1) * F(a, b) ≤ F(q * a + b, a)` for all `q ≥ 1`, `0 ≤ b ≤ a`. -/
lemma eeaF_step (q : ℕ) (hq : 1 ≤ q) {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    eeaLambda ^ (Nat.log 2 q + 1) * eeaF a b ≤ eeaF ((q : ℝ) * a + b) a := by
  set s := Nat.log 2 q
  have h2sq : 2 ^ s ≤ q := Nat.pow_log_le_self 2 (by omega)
  have h2sqR : (2 ^ s : ℝ) ≤ (q : ℝ) := by exact_mod_cast h2sq
  have ha0 : 0 ≤ a := le_trans hb hba
  have hmono : eeaF ((2 ^ s : ℝ) * a + b) a ≤ eeaF ((q : ℝ) * a + b) a :=
    eeaF_mono (by nlinarith) le_rfl
  by_cases hs : s ≤ 3
  · exact le_trans (eeaF_step_small s hs hb hba) hmono
  · -- `s ≥ 4` (i.e., `d = s + 1 ≥ 5`): `2^s ≥ λ^(s+2)` and `F(a, b) ≤ a * λ * F(1, 0)`.
    have hs4 : 4 ≤ s := by omega
    have hF10_pos : 0 ≤ eeaF 1 0 := by rw [eeaF_10]; exact eeaU_pos.2.2.2.1
    have hFab : eeaF a b ≤ a * (eeaLambda * eeaF 1 0) := by
      calc eeaF a b ≤ eeaF a a := eeaF_mono le_rfl hba
        _ = eeaF (a * 1) (a * 1) := by ring_nf
        _ = a * eeaF 1 1 := eeaF_smul ha0 1 1
        _ = a * (eeaLambda * eeaF 1 0) := by rw [eeaF_11]
    have hpow_ge : eeaLambda ^ (s + 2) ≤ (2 ^ s : ℝ) := by
      have hbase : eeaLambda ^ 6 ≤ (2 : ℝ) ^ 4 := by
        have h := eeaPoly_nonneg 17 0 0 (-4) 0 0 (by norm_num)
        push_cast at h
        have hm := eeaLambda_minpoly
        linarith
      have htail : eeaLambda ^ (s - 4) ≤ (2 : ℝ) ^ (s - 4) :=
        pow_le_pow_left₀ eeaLambda_pos.le eeaLambda_lt_two.le (s - 4)
      have hsplit1 : s + 2 = 6 + (s - 4) := by omega
      have hsplit2 : s = 4 + (s - 4) := by omega
      rw [hsplit1, pow_add]
      conv_rhs => rw [hsplit2, pow_add]
      exact mul_le_mul hbase htail (pow_nonneg eeaLambda_pos.le _) (by norm_num)
    have hFqa : (2 ^ s : ℝ) * a * eeaF 1 0 ≤ eeaF ((2 ^ s : ℝ) * a + b) a := by
      have h2sa0 : 0 ≤ (2 ^ s : ℝ) * a := by positivity
      calc (2 ^ s : ℝ) * a * eeaF 1 0
          = eeaF (((2 ^ s : ℝ) * a) * 1) (((2 ^ s : ℝ) * a) * 0) := (eeaF_smul h2sa0 1 0).symm
        _ = eeaF ((2 ^ s : ℝ) * a) 0 := by ring_nf
        _ ≤ eeaF ((2 ^ s : ℝ) * a + b) a := eeaF_mono (by linarith) ha0
    have hcomb : eeaLambda ^ (s + 1) * eeaF a b ≤ (2 ^ s : ℝ) * a * eeaF 1 0 := by
      calc eeaLambda ^ (s + 1) * eeaF a b
          ≤ eeaLambda ^ (s + 1) * (a * (eeaLambda * eeaF 1 0)) :=
            mul_le_mul_of_nonneg_left hFab (pow_nonneg eeaLambda_pos.le _)
        _ = eeaLambda ^ (s + 2) * (a * eeaF 1 0) := by rw [pow_succ]; ring
        _ ≤ (2 ^ s : ℝ) * (a * eeaF 1 0) :=
            mul_le_mul_of_nonneg_right hpow_ge (mul_nonneg ha0 hF10_pos)
        _ = (2 ^ s : ℝ) * a * eeaF 1 0 := by ring
    exact le_trans hcomb (le_trans hFqa hmono)

/-- Full Lemma A.1 (14): for `q ≥ 2`, `λ^(⌊log₂ q⌋ + 1) * F(2, 1) ≤ λ^2 * F(q, 1)`. -/
lemma eeaF_base (q : ℕ) (hq : 2 ≤ q) :
    eeaLambda ^ (Nat.log 2 q + 1) * eeaF 2 1 ≤ eeaLambda ^ 2 * eeaF (q : ℝ) 1 := by
  set s := Nat.log 2 q
  have hs1 : 1 ≤ s := by
    have hlog : Nat.log 2 2 ≤ Nat.log 2 q := Nat.log_mono_right hq
    rw [show Nat.log 2 2 = 1 by decide] at hlog
    exact hlog
  have h2sq : 2 ^ s ≤ q := Nat.pow_log_le_self 2 (by omega)
  have h2sqR : (2 ^ s : ℝ) ≤ (q : ℝ) := by exact_mod_cast h2sq
  have hmono : eeaF (2 ^ s : ℝ) 1 ≤ eeaF (q : ℝ) 1 := eeaF_mono h2sqR le_rfl
  by_cases hs1eq : s = 1
  · rw [hs1eq]; norm_num only
    exact mul_le_mul_of_nonneg_left (by simpa [hs1eq] using hmono) (pow_nonneg eeaLambda_pos.le 2)
  · by_cases hs2eq : s = 2
    · rw [hs2eq]
      have h41 : eeaLambda * eeaF 2 1 ≤ eeaF 4 1 := by
        rw [eeaF_21]
        unfold eeaF eeaRow
        simp only [mul_one]
        have hm := eeaLambda_minpoly
        refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
        · have h := eeaPoly_nonneg (-3) 1 0 4 (-2) 0 (by norm_num); push_cast at h; simp only [eeaU0]; linarith
        · have h := eeaPoly_nonneg 0 1 1 0 (-2) 1 (by norm_num); push_cast at h; simp only [eeaU0, eeaU1]; linarith
        · have h := eeaPoly_nonneg 0 1 24 0 (-2) (-5) (by norm_num); push_cast at h; simp only [eeaU0, eeaU2]; linarith
        · have h := eeaPoly_nonneg 0 42 0 0 (-11) 0 (by norm_num); push_cast at h; simp only [eeaU0, eeaU3]; linarith
      have h41' : eeaLambda ^ 3 * eeaF 2 1 ≤ eeaLambda ^ 2 * eeaF 4 1 := by
        have := mul_le_mul_of_nonneg_left h41 (pow_nonneg eeaLambda_pos.le 2)
        linarith [show eeaLambda ^ 2 * (eeaLambda * eeaF 2 1) = eeaLambda ^ 3 * eeaF 2 1 by ring]
      have hmono4 : eeaF 4 1 ≤ eeaF (q : ℝ) 1 := by
        have : (4 : ℝ) = (2 ^ s : ℝ) := by rw [hs2eq]; norm_num
        rw [this]; exact hmono
      exact le_trans h41' (mul_le_mul_of_nonneg_left hmono4 (pow_nonneg eeaLambda_pos.le 2))
    · -- `s ≥ 3`: `8 * F(1, 0) ≥ λ^2 * F(2, 1)` and `2^(s-3) ≥ λ^(s-3)`.
      have hs3 : 3 ≤ s := by omega
      have h8 : eeaLambda ^ 2 * eeaF 2 1 ≤ 8 * eeaF 1 0 := by
        rw [eeaF_10, eeaF_21]
        have h := eeaPoly_nonneg 0 72 1 0 (-16) (-2) (by norm_num)
        push_cast at h; simp only [eeaU0, eeaU3]; linarith
      have htail : eeaLambda ^ (s - 3) ≤ (2 : ℝ) ^ (s - 3) :=
        pow_le_pow_left₀ eeaLambda_pos.le eeaLambda_lt_two.le (s - 3)
      have hF10_pos : 0 ≤ eeaF 1 0 := by rw [eeaF_10]; exact eeaU_pos.2.2.2.1
      have h2sF : (2 ^ s : ℝ) * eeaF 1 0 ≤ eeaF (2 ^ s : ℝ) 1 := by
        have h2s0 : (0 : ℝ) ≤ (2 ^ s : ℝ) := by positivity
        calc (2 ^ s : ℝ) * eeaF 1 0
            = eeaF ((2 ^ s : ℝ) * 1) ((2 ^ s : ℝ) * 0) := (eeaF_smul h2s0 1 0).symm
          _ = eeaF (2 ^ s : ℝ) 0 := by ring_nf
          _ ≤ eeaF (2 ^ s : ℝ) 1 := eeaF_mono le_rfl (by norm_num)
      have hcomb : eeaLambda ^ (s - 1) * eeaF 2 1 ≤ (2 ^ s : ℝ) * eeaF 1 0 := by
        have hsp1 : s - 1 = (s - 3) + 2 := by omega
        have hsp2 : s = (s - 3) + 3 := by omega
        rw [hsp1, pow_add, mul_assoc]
        conv_rhs => rw [hsp2, pow_add, show (2 : ℝ) ^ 3 = 8 by norm_num, mul_assoc]
        exact mul_le_mul htail h8 (mul_nonneg (pow_nonneg eeaLambda_pos.le _) eeaF_21_pos.le)
          (by positivity)
      have hfin := mul_le_mul_of_nonneg_left (le_trans hcomb (le_trans h2sF hmono))
        (pow_nonneg eeaLambda_pos.le 2)
      have hexp : eeaLambda ^ 2 * (eeaLambda ^ (s - 1) * eeaF 2 1) =
          eeaLambda ^ (s + 1) * eeaF 2 1 := by
        rw [← mul_assoc, ← pow_add, show 2 + (s - 1) = s + 1 by omega]
      linarith

/-- Strong induction over Euclidean remainder steps for all `1 ≤ b < a`. -/
lemma eeaF_euclid_lower : ∀ b a : ℕ, 1 ≤ b → b < a →
    eeaLambda ^ eeaBitWeight a b * eeaF 2 1 ≤ eeaLambda ^ 2 * eeaF (a : ℝ) (b : ℝ) := by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro a hb hba
    have hbnz : b ≠ 0 := by omega
    rw [eeaBitWeight]
    simp only [hbnz, ↓reduceDIte]
    set q := a / b
    set r := a % b
    have hdiv : a = q * b + r := by
      have hdm := Nat.div_add_mod a b
      rw [mul_comm] at hdm
      exact hdm.symm
    have hq1 : 1 ≤ q := Nat.div_pos hba.le (by omega)
    by_cases hr0 : r = 0
    · have hW0 : eeaBitWeight b r = 0 := by rw [hr0, eeaBitWeight]; simp
      rw [hW0, add_zero]
      have hq2 : 2 ≤ q := by
        have haqb : a = q * b := by omega
        nlinarith
      have hbase := eeaF_base q hq2
      have hscale : eeaF (q : ℝ) 1 ≤ eeaF (a : ℝ) (b : ℝ) := by
        have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
        have hFpos : 0 ≤ eeaF (q : ℝ) 1 := by
          have : eeaF 2 1 ≤ eeaF (q : ℝ) 1 := eeaF_mono (by exact_mod_cast hq2) le_rfl
          linarith [eeaF_21_pos]
        calc eeaF (q : ℝ) 1
            = 1 * eeaF (q : ℝ) 1 := (one_mul _).symm
          _ ≤ (b : ℝ) * eeaF (q : ℝ) 1 := mul_le_mul_of_nonneg_right hb1 hFpos
          _ = eeaF ((b : ℝ) * (q : ℝ)) ((b : ℝ) * 1) := (eeaF_smul (by positivity) _ _).symm
          _ = eeaF (a : ℝ) (b : ℝ) := by
            have haR : (a : ℝ) = (b : ℝ) * (q : ℝ) := by
              have : a = b * q := by rw [hdiv, hr0, add_zero, mul_comm]
              exact_mod_cast this
            rw [haR, mul_one]
      exact le_trans hbase (mul_le_mul_of_nonneg_left hscale (pow_nonneg eeaLambda_pos.le 2))
    · have hr1 : 1 ≤ r := by omega
      have hrb : r < b := Nat.mod_lt a (by omega)
      have hIH := ih r hrb b hr1 hrb
      have hstep := eeaF_step q hq1 (show (0 : ℝ) ≤ (r : ℝ) by positivity)
        (show (r : ℝ) ≤ (b : ℝ) by exact_mod_cast hrb.le)
      have haR : (a : ℝ) = (q : ℝ) * (b : ℝ) + (r : ℝ) := by exact_mod_cast hdiv
      rw [pow_add, mul_assoc, haR]
      calc eeaLambda ^ (Nat.log 2 q + 1) * (eeaLambda ^ eeaBitWeight b r * eeaF 2 1)
          ≤ eeaLambda ^ (Nat.log 2 q + 1) * (eeaLambda ^ 2 * eeaF (b : ℝ) (r : ℝ)) :=
            mul_le_mul_of_nonneg_left hIH (pow_nonneg eeaLambda_pos.le _)
        _ = eeaLambda ^ 2 * (eeaLambda ^ (Nat.log 2 q + 1) * eeaF (b : ℝ) (r : ℝ)) := by ring
        _ ≤ eeaLambda ^ 2 * eeaF ((q : ℝ) * (b : ℝ) + (r : ℝ)) (b : ℝ) :=
            mul_le_mul_of_nonneg_left hstep (pow_nonneg eeaLambda_pos.le 2)

/-- Complete proof of Theorem 8 (`eea_bitWeight_polyhedral_upper_bound`). -/
theorem eea_bitWeight_polyhedral_upper_bound_proof :
    (∀ p x : ℕ, 1 ≤ x → 2 * x < p →
      2 * eeaLambda ^ eeaBitWeight p x ≤ eeaLambda ^ 2 * (p : ℝ)) ∧
    (∀ n p x : ℕ, 1 ≤ n → 1 ≤ x → 2 * x < p → p < 2 ^ n →
      eeaBitWeight p x ≤ Nat.ceil ((3 / Real.logb 2 (2 + Real.sqrt 3)) * (n : ℝ))) := by
  have hmain : ∀ p x : ℕ, 1 ≤ x → 2 * x < p →
      2 * eeaLambda ^ eeaBitWeight p x ≤ eeaLambda ^ 2 * (p : ℝ) := by
    intro p x hx hxp
    have hlow := eeaF_euclid_lower x p hx (by omega)
    have hp0 : (0 : ℝ) ≤ (p : ℝ) / 2 := by positivity
    have hup : eeaF (p : ℝ) (x : ℝ) ≤ ((p : ℝ) / 2) * eeaF 2 1 := by
      have hxle : (x : ℝ) ≤ (p : ℝ) / 2 := by
        have : (2 * x : ℝ) ≤ (p : ℝ) := by exact_mod_cast hxp.le
        linarith
      calc eeaF (p : ℝ) (x : ℝ)
          ≤ eeaF (p : ℝ) ((p : ℝ) / 2) := eeaF_mono le_rfl hxle
        _ = eeaF (((p : ℝ) / 2) * 2) (((p : ℝ) / 2) * 1) := by ring_nf
        _ = ((p : ℝ) / 2) * eeaF 2 1 := eeaF_smul hp0 2 1
    have hcomb : eeaLambda ^ eeaBitWeight p x * eeaF 2 1 ≤
        eeaLambda ^ 2 * (((p : ℝ) / 2) * eeaF 2 1) :=
      le_trans hlow (mul_le_mul_of_nonneg_left hup (pow_nonneg eeaLambda_pos.le 2))
    have hFpos := eeaF_21_pos
    nlinarith
  refine ⟨hmain, ?_⟩
  intro n p x hn hx hxp hpn
  set W := eeaBitWeight p x
  have h1 := hmain p x hx hxp
  have hpnR : (p : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast hpn
  have hlt : 2 * eeaLambda ^ W < eeaLambda ^ 2 * (2 : ℝ) ^ n := by
    nlinarith [pow_pos eeaLambda_pos 2]
  -- Since `eeaLambda < 2`, `eeaLambda^2 < 2 * eeaLambda`, so `eeaLambda^W < eeaLambda * 2^n`.
  have hlt2 : eeaLambda ^ W < eeaLambda * (2 : ℝ) ^ n := by
    have h2 : eeaLambda ^ 2 < 2 * eeaLambda := by nlinarith [eeaLambda_pos, eeaLambda_lt_two]
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    nlinarith
  by_cases hW0 : W = 0
  · rw [hW0]; exact Nat.zero_le _
  · have hW1 : 1 ≤ W := by omega
    have hlt3 : eeaLambda ^ (W - 1) < (2 : ℝ) ^ n := by
      have hsp : eeaLambda ^ W = eeaLambda * eeaLambda ^ (W - 1) := by
        conv_lhs => rw [show W = 1 + (W - 1) by omega, pow_add, pow_one]
      rw [hsp] at hlt2
      exact lt_of_mul_lt_mul_left hlt2 eeaLambda_pos.le
    -- Cube both sides: `(2 + √3)^(W - 1) < 2^(3n)`.
    have hcube : (2 + Real.sqrt 3) ^ (W - 1) < (2 : ℝ) ^ (3 * n) := by
      have hpow3 : (eeaLambda ^ (W - 1)) ^ 3 < ((2 : ℝ) ^ n) ^ 3 :=
        pow_lt_pow_left₀ hlt3 (pow_nonneg eeaLambda_pos.le _) (by norm_num)
      have hL : (eeaLambda ^ (W - 1)) ^ 3 = (2 + Real.sqrt 3) ^ (W - 1) := by
        rw [← pow_mul, mul_comm, pow_mul, eeaLambda_cube]
      have hR : ((2 : ℝ) ^ n) ^ 3 = (2 : ℝ) ^ (3 * n) := by
        rw [← pow_mul, mul_comm]
      linarith
    -- Take `logb 2` of both sides.
    have hrho_gt1 : (1 : ℝ) < 2 + Real.sqrt 3 := by
      have : (0 : ℝ) < Real.sqrt 3 := by positivity
      linarith
    have hlog_pos : 0 < Real.logb 2 (2 + Real.sqrt 3) :=
      Real.logb_pos (by norm_num) hrho_gt1
    have hlog_lt : ((W - 1 : ℕ) : ℝ) * Real.logb 2 (2 + Real.sqrt 3) < (3 * n : ℝ) := by
      have h1' : Real.logb 2 ((2 + Real.sqrt 3) ^ (W - 1)) < Real.logb 2 ((2 : ℝ) ^ (3 * n)) :=
        Real.logb_lt_logb (by norm_num) (pow_pos (by linarith) _) hcube
      rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1'
      simpa using h1'
    have hdiv_lt : ((W - 1 : ℕ) : ℝ) < (3 / Real.logb 2 (2 + Real.sqrt 3)) * (n : ℝ) := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ hlog_pos]
      linarith
    have hceil_lt : (W - 1 : ℕ) < Nat.ceil ((3 / Real.logb 2 (2 + Real.sqrt 3)) * (n : ℝ)) := by
      by_contra h
      push Not at h
      have hle : ((Nat.ceil ((3 / Real.logb 2 (2 + Real.sqrt 3)) * (n : ℝ)) : ℕ) : ℝ) ≤
          ((W - 1 : ℕ) : ℝ) := by exact_mod_cast h
      have := Nat.le_ceil ((3 / Real.logb 2 (2 + Real.sqrt 3)) * (n : ℝ))
      linarith
    omega

/-! ### Alternating-Quotient Lower-Bound Family `(2, [1, 2]^k)` -/

/-- Exact alternating-quotient sequence `(p_k, x_k) = M(2) (M(1) M(2))^k (1, 0)^T`.
Base `k = 0`: `(2, 1)`. Step `k → k+1`: corresponds to prepending `(1, 2)` inside the tail,
or equivalently iterating `M(1) M(2) = [[3, 1], [2, 1]]` from `(1, 0)` and applying `M(2)` at the end. -/
def altInner : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | k + 1 =>
    let (a, b) := altInner k
    (3 * a + b, 2 * a + b)

def altPair (k : ℕ) : ℕ × ℕ :=
  let (a, b) := altInner k
  (2 * a + b, a)

lemma altInner_invariants (k : ℕ) :
    let (a, b) := altInner k
    b < a ∧ 1 ≤ a ∧ Nat.Coprime a b ∧ eeaBitWeight a b = 3 * k := by
  induction k with
  | zero =>
    simp [altInner, eeaBitWeight]
  | succ k ih =>
    rcases h : altInner k with ⟨a, b⟩
    rw [h] at ih
    rcases ih with ⟨hba, ha1, hcop, hw⟩
    simp only [altInner, h]
    refine ⟨by omega, by omega, ?_, ?_⟩
    · -- Coprime (3a + b) (2a + b)
      have h1 : Nat.gcd (3 * a + b) (2 * a + b) = Nat.gcd (2 * a + b) a := by
        rw [show 3 * a + b = a + (2 * a + b) by omega, Nat.gcd_add_self_left, Nat.gcd_comm]
      have h2 : Nat.gcd (2 * a + b) a = Nat.gcd a b := by
        rw [Nat.gcd_comm, show 2 * a + b = b + 2 * a by omega, Nat.gcd_add_mul_right_right]
      exact h1.trans (h2.trans hcop)
    · -- `eeaBitWeight (3a + b) (2a + b) = 3 + eeaBitWeight a b`
      have hnz1 : 2 * a + b ≠ 0 := by omega
      rw [eeaBitWeight]
      simp only [hnz1, ↓reduceDIte]
      have hq1 : (3 * a + b) / (2 * a + b) = 1 :=
        Nat.div_eq_of_lt_le (by omega) (by omega)
      have hr1 : (3 * a + b) % (2 * a + b) = a := by
        have := Nat.div_add_mod (3 * a + b) (2 * a + b)
        rw [hq1] at this; omega
      rw [hq1, hr1, show Nat.log 2 1 = 0 by decide]
      have hnz2 : a ≠ 0 := by omega
      rw [eeaBitWeight]
      simp only [hnz2, ↓reduceDIte]
      have hq2 : (2 * a + b) / a = 2 :=
        Nat.div_eq_of_lt_le (by omega) (by omega)
      have hr2 : (2 * a + b) % a = b := by
        have := Nat.div_add_mod (2 * a + b) a
        rw [hq2] at this; omega
      rw [hq2, hr2, show Nat.log 2 2 = 1 by decide, hw]
      omega

lemma altInner_strict_lt (k : ℕ) : (altInner k).2 < (altInner k).1 := by
  have h := altInner_invariants k
  rcases hEq : altInner k with ⟨a, b⟩
  rw [hEq] at h
  exact h.1

/-- Exact Binet-type closed form for `altInner`:
`((a_k : ℝ), (b_k : ℝ))` satisfies `(2*a_k + b_k) = ((3 + 2√3)/3)*(2+√3)^k + ((3 - 2√3)/3)*(2-√3)^k`. -/
lemma altInner_closed_form (k : ℕ) :
    let (a, b) := altInner k
    (a : ℝ) = ((3 + Real.sqrt 3) / 6) * (2 + Real.sqrt 3) ^ k +
              ((3 - Real.sqrt 3) / 6) * (2 - Real.sqrt 3) ^ k ∧
    (b : ℝ) = (Real.sqrt 3 / 3) * (2 + Real.sqrt 3) ^ k -
              (Real.sqrt 3 / 3) * (2 - Real.sqrt 3) ^ k := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  induction k with
  | zero =>
    simp only [altInner, pow_zero, mul_one, Nat.cast_one, Nat.cast_zero]
    constructor <;> ring
  | succ k ih =>
    rcases h : altInner k with ⟨a, b⟩
    rw [h] at ih
    rcases ih with ⟨ha, hb⟩
    simp only [altInner, h, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
    rw [ha, hb]
    constructor
    · linear_combination -(((2 + Real.sqrt 3) ^ k + (2 - Real.sqrt 3) ^ k) / 6) * hs
    · linear_combination -(((2 + Real.sqrt 3) ^ k + (2 - Real.sqrt 3) ^ k) / 3) * hs

lemma altPair_properties (k : ℕ) (hk : 1 ≤ k) :
    let (p, x) := altPair k
    Nat.Coprime p x ∧ 1 ≤ x ∧ 2 * x < p ∧ eeaBitWeight p x = 3 * k + 2 ∧
    (p : ℝ) ≤ (1 + 2 / Real.sqrt 3) * (2 + Real.sqrt 3) ^ k := by
  have hinv := altInner_invariants k
  have hlt := altInner_strict_lt k
  have hcf := altInner_closed_form k
  rcases h : altInner k with ⟨a, b⟩
  rw [h] at hinv hlt hcf
  rcases hinv with ⟨hba, ha1, hcop, hw⟩
  have hb1 : 1 ≤ b := by
    cases k with
    | zero => omega
    | succ m =>
      have hm := (altInner_invariants m).2.1
      rcases hm' : altInner m with ⟨a', b'⟩
      rw [hm'] at hm
      simp only [altInner, hm'] at h
      have : b = 2 * a' + b' := (Prod.mk.inj h).2.symm
      omega
  simp only [altPair, h]
  refine ⟨?_, ha1, by omega, ?_, ?_⟩
  · have : Nat.gcd (2 * a + b) a = Nat.gcd a b := by
      rw [Nat.gcd_comm, show 2 * a + b = b + 2 * a by omega, Nat.gcd_add_mul_right_right]
    exact this.trans hcop
  · have hanz : a ≠ 0 := by omega
    rw [eeaBitWeight]
    simp only [hanz, ↓reduceDIte]
    have hq : (2 * a + b) / a = 2 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have hr : (2 * a + b) % a = b := by
      have := Nat.div_add_mod (2 * a + b) a
      rw [hq] at this; omega
    rw [hq, hr, show Nat.log 2 2 = 1 by decide, hw]
    omega
  · have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hspos : 0 < Real.sqrt 3 := by positivity
    have hneg_coeff : (3 - 2 * Real.sqrt 3) / 3 ≤ 0 := by nlinarith
    have h2ms : 0 ≤ (2 - Real.sqrt 3) ^ k := pow_nonneg (by nlinarith) k
    have hp_eq : ((2 * a + b : ℕ) : ℝ) =
        (1 + 2 / Real.sqrt 3) * (2 + Real.sqrt 3) ^ k +
        ((3 - 2 * Real.sqrt 3) / 3) * (2 - Real.sqrt 3) ^ k := by
      push_cast
      rw [hcf.1, hcf.2]
      have hdiv : 2 / Real.sqrt 3 = 2 * Real.sqrt 3 / 3 := by
        rw [div_eq_div_iff hspos.ne' (by norm_num)]; linarith
      rw [hdiv]
      ring
    rw [hp_eq]
    nlinarith

/-- Complete proof of Theorem 10 (`eea_bitWeight_asymptotic_sharpness`). -/
theorem eea_bitWeight_asymptotic_sharpness_proof (k : ℕ) (hk : 1 ≤ k) :
    ∃ p x : ℕ,
      Nat.Coprime p x ∧
      1 ≤ x ∧
      2 * x < p ∧
      eeaBitWeight p x = 3 * k + 2 ∧
      (p : ℝ) ≤ (1 + 2 / Real.sqrt 3) * (2 + Real.sqrt 3) ^ k := by
  refine ⟨(altPair k).1, (altPair k).2, ?_⟩
  simpa using altPair_properties k hk

/-- Complete proof of Theorem 9 (`eea_secp256k1_exact_and_p521`). -/
theorem eea_secp256k1_exact_and_p521_proof :
    (∀ p x : ℕ, 1 ≤ x → 2 * x < p → p < 2 ^ 256 → eeaBitWeight p x ≤ 404) ∧
    (∃ p x : ℕ, Nat.Coprime p x ∧ 1 ≤ x ∧ 2 * x < p ∧
      p < 2 ^ 256 - 2 ^ 32 - 977 ∧ eeaBitWeight p x = 404) ∧
    (∀ p x : ℕ, 1 ≤ x → 2 * x < p → p < 2 ^ 521 → eeaBitWeight p x ≤ 823) := by
  have hmain := eea_bitWeight_polyhedral_upper_bound_proof.1
  have hsq3_lo : (989 / 571 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hrho_lo : (2131 / 571 : ℝ) < 2 + Real.sqrt 3 := by linarith
  have h10 : (999 / 1000 : ℝ) * (2 : ℝ) ^ 19 < (2131 / 571 : ℝ) ^ 10 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · -- secp256k1 upper bound `W ≤ 404` via `(2 + √3)^403 > 2^765`.
    intro p x hx hxp hp256
    by_contra hgt
    push Not at hgt
    have h405 : 405 ≤ eeaBitWeight p x := by omega
    have h1 := hmain p x hx hxp
    have hpR : (p : ℝ) < (2 : ℝ) ^ 256 := by exact_mod_cast hp256
    have h2 : (2 : ℝ) * eeaLambda ^ 405 ≤ eeaLambda ^ 2 * (p : ℝ) := by
      have hmono : eeaLambda ^ 405 ≤ eeaLambda ^ eeaBitWeight p x :=
        pow_le_pow_right₀ eeaLambda_gt_one.le h405
      exact le_trans (mul_le_mul_of_nonneg_left hmono (by norm_num)) h1
    have h3 : eeaLambda ^ 403 < (2 : ℝ) ^ 255 := by
      have hsp : (2 : ℝ) * eeaLambda ^ 405 = eeaLambda ^ 2 * (2 * eeaLambda ^ 403) := by
        rw [show (405 : ℕ) = 2 + 403 by norm_num, pow_add]; ring
      have hsp2 : (2 : ℝ) ^ 256 = 2 * (2 : ℝ) ^ 255 := by
        rw [show (256 : ℕ) = 1 + 255 by norm_num, pow_add, pow_one]
      rw [hsp] at h2
      have hlt : eeaLambda ^ 2 * (2 * eeaLambda ^ 403) < eeaLambda ^ 2 * (2 * (2 : ℝ) ^ 255) := by
        rw [← hsp2]
        exact lt_of_le_of_lt h2 (mul_lt_mul_of_pos_left hpR (pow_pos eeaLambda_pos 2))
      have hlt2 := lt_of_mul_lt_mul_left hlt (pow_nonneg eeaLambda_pos.le 2)
      exact lt_of_mul_lt_mul_left hlt2 (by norm_num)
    have hcube : (2 + Real.sqrt 3) ^ 403 < (2 : ℝ) ^ 765 := by
      have h3p := pow_lt_pow_left₀ h3 (pow_nonneg eeaLambda_pos.le _) (by norm_num : 3 ≠ 0)
      have hL : (eeaLambda ^ 403) ^ 3 = (2 + Real.sqrt 3) ^ 403 := by
        rw [← pow_mul, mul_comm, pow_mul, eeaLambda_cube]
      have hR : ((2 : ℝ) ^ 255) ^ 3 = (2 : ℝ) ^ 765 := by rw [← pow_mul]
      rwa [hL, hR] at h3p
    have hlb : (2 : ℝ) ^ 765 < (2 + Real.sqrt 3) ^ 403 := by
      have hpow : (2131 / 571 : ℝ) ^ 403 < (2 + Real.sqrt 3) ^ 403 :=
        pow_lt_pow_left₀ hrho_lo (by norm_num) (by norm_num)
      have hbern : (96 / 100 : ℝ) ≤ (999 / 1000 : ℝ) ^ 40 := by
        have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 / 1000 : ℝ) by norm_num) 40
        norm_num at this ⊢
      have h3' : (2 : ℝ) ^ 5 < (96 / 100 : ℝ) * (2131 / 571 : ℝ) ^ 3 := by norm_num
      have h400 : (999 / 1000 : ℝ) ^ 40 * (2 : ℝ) ^ 760 < (2131 / 571 : ℝ) ^ 400 := by
        have := pow_lt_pow_left₀ h10 (by positivity) (by norm_num : 40 ≠ 0)
        rw [mul_pow, ← pow_mul, ← pow_mul] at this
        simpa using this
      have h400' : (96 / 100 : ℝ) * (2 : ℝ) ^ 760 < (2131 / 571 : ℝ) ^ 400 :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right hbern (by positivity)) h400
      have h403 : (2 : ℝ) ^ 765 < (2131 / 571 : ℝ) ^ 403 := by
        have hmul := mul_lt_mul_of_pos_right h400' (show (0 : ℝ) < (2131 / 571 : ℝ) ^ 3 by positivity)
        have hL : (2 : ℝ) ^ 765 = (2 : ℝ) ^ 760 * (2 : ℝ) ^ 5 := by rw [← pow_add]
        have hR : (2131 / 571 : ℝ) ^ 400 * (2131 / 571 : ℝ) ^ 3 = (2131 / 571 : ℝ) ^ 403 := by
          rw [← pow_add]
        have hstep : (2 : ℝ) ^ 760 * (2 : ℝ) ^ 5 < (2 : ℝ) ^ 760 * ((96 / 100 : ℝ) * (2131 / 571 : ℝ) ^ 3) :=
          mul_lt_mul_of_pos_left h3' (by positivity)
        have hrearr : (2 : ℝ) ^ 760 * ((96 / 100 : ℝ) * (2131 / 571 : ℝ) ^ 3) =
            ((96 / 100 : ℝ) * (2 : ℝ) ^ 760) * (2131 / 571 : ℝ) ^ 3 := by
          rw [← mul_assoc, mul_comm ((2 : ℝ) ^ 760) (96 / 100 : ℝ)]
        calc (2 : ℝ) ^ 765 = (2 : ℝ) ^ 760 * (2 : ℝ) ^ 5 := hL
          _ < (2 : ℝ) ^ 760 * ((96 / 100 : ℝ) * (2131 / 571 : ℝ) ^ 3) := hstep
          _ = ((96 / 100 : ℝ) * (2 : ℝ) ^ 760) * (2131 / 571 : ℝ) ^ 3 := hrearr
          _ < (2131 / 571 : ℝ) ^ 400 * (2131 / 571 : ℝ) ^ 3 := hmul
          _ = (2131 / 571 : ℝ) ^ 403 := hR
      exact lt_trans h403 hpow
    exact lt_irrefl _ (lt_trans hlb hcube)
  · -- Matching coprime witness `altPair 134` below `secp256k1` prime attaining `W = 404`.
    have hprop := altPair_properties 134 (by norm_num)
    rcases h134eq : altPair 134 with ⟨p134, x134⟩
    rw [h134eq] at hprop
    rcases hprop with ⟨hcop, hx1, h2xp, hw, hpb⟩
    refine ⟨p134, x134, hcop, hx1, h2xp, ?_, hw⟩
    have hsq3_hi : Real.sqrt 3 < (97 / 56 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsq3_lo' : (173205 / 100000 : ℝ) < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hcoef : 1 + 2 / Real.sqrt 3 < (216 / 100 : ℝ) := by
      have : 2 / Real.sqrt 3 < 2 / (173205 / 100000 : ℝ) :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) hsq3_lo'
      linarith
    have hpow : (2 + Real.sqrt 3) ^ 134 < (209 / 56 : ℝ) ^ 134 :=
      pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
    have h11 : (209 / 56 : ℝ) ^ 11 < (15 / 16 : ℝ) * (2 : ℝ) ^ 21 := by norm_num
    have h132 : (209 / 56 : ℝ) ^ 132 < (15 / 16 : ℝ) ^ 12 * (2 : ℝ) ^ 252 := by
      have := pow_lt_pow_left₀ h11 (by positivity) (by norm_num : 12 ≠ 0)
      rw [mul_pow, ← pow_mul, ← pow_mul] at this
      simpa using this
    have h134 : (216 / 100 : ℝ) * (209 / 56 : ℝ) ^ 134 < 15 * (2 : ℝ) ^ 252 := by
      have hfac : (216 / 100 : ℝ) * (15 / 16 : ℝ) ^ 12 * (209 / 56 : ℝ) ^ 2 < 15 := by norm_num
      have hsp : (209 / 56 : ℝ) ^ 134 = (209 / 56 : ℝ) ^ 132 * (209 / 56 : ℝ) ^ 2 := by
        rw [← pow_add]
      have h1 : (216 / 100 : ℝ) * ((209 / 56 : ℝ) ^ 132 * (209 / 56 : ℝ) ^ 2) <
          (216 / 100 : ℝ) * ((15 / 16 : ℝ) ^ 12 * (2 : ℝ) ^ 252 * (209 / 56 : ℝ) ^ 2) := by
        gcongr
      have h2 : (216 / 100 : ℝ) * ((15 / 16 : ℝ) ^ 12 * (2 : ℝ) ^ 252 * (209 / 56 : ℝ) ^ 2) =
          ((216 / 100 : ℝ) * (15 / 16 : ℝ) ^ 12 * (209 / 56 : ℝ) ^ 2) * (2 : ℝ) ^ 252 := by
        set P := (2 : ℝ) ^ 252; ring
      have h3 : ((216 / 100 : ℝ) * (15 / 16 : ℝ) ^ 12 * (209 / 56 : ℝ) ^ 2) * (2 : ℝ) ^ 252 <
          15 * (2 : ℝ) ^ 252 := mul_lt_mul_of_pos_right hfac (by positivity)
      calc (216 / 100 : ℝ) * (209 / 56 : ℝ) ^ 134
          = (216 / 100 : ℝ) * ((209 / 56 : ℝ) ^ 132 * (209 / 56 : ℝ) ^ 2) := by rw [hsp]
        _ < (216 / 100 : ℝ) * ((15 / 16 : ℝ) ^ 12 * (2 : ℝ) ^ 252 * (209 / 56 : ℝ) ^ 2) := h1
        _ = ((216 / 100 : ℝ) * (15 / 16 : ℝ) ^ 12 * (209 / 56 : ℝ) ^ 2) * (2 : ℝ) ^ 252 := h2
        _ < 15 * (2 : ℝ) ^ 252 := h3
    have hsecp : (15 : ℝ) * (2 : ℝ) ^ 252 < ((2 ^ 256 - 2 ^ 32 - 977 : ℕ) : ℝ) := by
      have hnat : 15 * 2 ^ 252 < 2 ^ 256 - 2 ^ 32 - 977 := by
        have h1 : (2 : ℕ) ^ 256 = 16 * 2 ^ 252 := by
          calc (2 : ℕ) ^ 256 = 2 ^ (4 + 252) := rfl
            _ = 2 ^ 4 * 2 ^ 252 := pow_add 2 4 252
            _ = 16 * 2 ^ 252 := rfl
        have h2 : 2 ^ 32 + 977 < 2 ^ 252 := by
          have : 2 ^ 32 + 977 < 2 ^ 33 := by norm_num
          have : 2 ^ 33 ≤ 2 ^ 252 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
          omega
        omega
      exact_mod_cast hnat
    have hpR : (p134 : ℝ) < ((2 ^ 256 - 2 ^ 32 - 977 : ℕ) : ℝ) := by
      have hmul : (1 + 2 / Real.sqrt 3) * (2 + Real.sqrt 3) ^ 134 <
          (216 / 100 : ℝ) * (209 / 56 : ℝ) ^ 134 :=
        mul_lt_mul'' hcoef hpow (by positivity) (by positivity)
      exact lt_of_le_of_lt hpb (lt_trans hmul (lt_trans h134 hsecp))
    exact Nat.cast_lt.mp hpR
  · -- P-521 upper bound `W ≤ 823` via `(2 + √3)^274 > 2^520`.
    intro p x hx hxp hp521
    by_contra hgt
    push Not at hgt
    have h824 : 824 ≤ eeaBitWeight p x := by omega
    have h1 := hmain p x hx hxp
    have hpR : (p : ℝ) < (2 : ℝ) ^ 521 := by exact_mod_cast hp521
    have h2 : (2 : ℝ) * eeaLambda ^ 824 ≤ eeaLambda ^ 2 * (p : ℝ) := by
      have hmono : eeaLambda ^ 824 ≤ eeaLambda ^ eeaBitWeight p x :=
        pow_le_pow_right₀ eeaLambda_gt_one.le h824
      exact le_trans (mul_le_mul_of_nonneg_left hmono (by norm_num)) h1
    have h3 : eeaLambda ^ 822 < (2 : ℝ) ^ 520 := by
      have hsp : (2 : ℝ) * eeaLambda ^ 824 = eeaLambda ^ 2 * (2 * eeaLambda ^ 822) := by
        rw [show (824 : ℕ) = 2 + 822 by norm_num, pow_add]; ring
      have hsp2 : (2 : ℝ) ^ 521 = 2 * (2 : ℝ) ^ 520 := by
        rw [show (521 : ℕ) = 1 + 520 by norm_num, pow_add, pow_one]
      rw [hsp] at h2
      have hlt : eeaLambda ^ 2 * (2 * eeaLambda ^ 822) < eeaLambda ^ 2 * (2 * (2 : ℝ) ^ 520) := by
        rw [← hsp2]
        exact lt_of_le_of_lt h2 (mul_lt_mul_of_pos_left hpR (pow_pos eeaLambda_pos 2))
      have hlt2 := lt_of_mul_lt_mul_left hlt (pow_nonneg eeaLambda_pos.le 2)
      exact lt_of_mul_lt_mul_left hlt2 (by norm_num)
    have hrho : (2 + Real.sqrt 3) ^ 274 < (2 : ℝ) ^ 520 := by
      have hL : eeaLambda ^ 822 = (2 + Real.sqrt 3) ^ 274 := by
        rw [show (822 : ℕ) = 3 * 274 by norm_num, pow_mul, eeaLambda_cube]
      rwa [← hL]
    have hlb : (2 : ℝ) ^ 520 < (2 + Real.sqrt 3) ^ 274 := by
      have hpow : (2131 / 571 : ℝ) ^ 274 < (2 + Real.sqrt 3) ^ 274 :=
        pow_lt_pow_left₀ hrho_lo (by norm_num) (by norm_num)
      have hbern : (97 / 100 : ℝ) ≤ (999 / 1000 : ℝ) ^ 27 := by
        have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 / 1000 : ℝ) by norm_num) 27
        norm_num at this ⊢
      have h4' : (2 : ℝ) ^ 7 < (97 / 100 : ℝ) * (2131 / 571 : ℝ) ^ 4 := by norm_num
      have h270 : (999 / 1000 : ℝ) ^ 27 * (2 : ℝ) ^ 513 < (2131 / 571 : ℝ) ^ 270 := by
        have := pow_lt_pow_left₀ h10 (by positivity) (by norm_num : 27 ≠ 0)
        rw [mul_pow, ← pow_mul, ← pow_mul] at this
        simpa using this
      have h270' : (97 / 100 : ℝ) * (2 : ℝ) ^ 513 < (2131 / 571 : ℝ) ^ 270 :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right hbern (by positivity)) h270
      have h274 : (2 : ℝ) ^ 520 < (2131 / 571 : ℝ) ^ 274 := by
        have hmul := mul_lt_mul_of_pos_right h270' (show (0 : ℝ) < (2131 / 571 : ℝ) ^ 4 by positivity)
        have hL : (2 : ℝ) ^ 520 = (2 : ℝ) ^ 513 * (2 : ℝ) ^ 7 := by rw [← pow_add]
        have hR : (2131 / 571 : ℝ) ^ 270 * (2131 / 571 : ℝ) ^ 4 = (2131 / 571 : ℝ) ^ 274 := by
          rw [← pow_add]
        have hstep : (2 : ℝ) ^ 513 * (2 : ℝ) ^ 7 < (2 : ℝ) ^ 513 * ((97 / 100 : ℝ) * (2131 / 571 : ℝ) ^ 4) :=
          mul_lt_mul_of_pos_left h4' (by positivity)
        have hrearr : (2 : ℝ) ^ 513 * ((97 / 100 : ℝ) * (2131 / 571 : ℝ) ^ 4) =
            ((97 / 100 : ℝ) * (2 : ℝ) ^ 513) * (2131 / 571 : ℝ) ^ 4 := by
          rw [← mul_assoc, mul_comm ((2 : ℝ) ^ 513) (97 / 100 : ℝ)]
        calc (2 : ℝ) ^ 520 = (2 : ℝ) ^ 513 * (2 : ℝ) ^ 7 := hL
          _ < (2 : ℝ) ^ 513 * ((97 / 100 : ℝ) * (2131 / 571 : ℝ) ^ 4) := hstep
          _ = ((97 / 100 : ℝ) * (2 : ℝ) ^ 513) * (2131 / 571 : ℝ) ^ 4 := hrearr
          _ < (2131 / 571 : ℝ) ^ 270 * (2131 / 571 : ℝ) ^ 4 := hmul
          _ = (2131 / 571 : ℝ) ^ 274 := hR
      exact lt_trans h274 hpow
    exact lt_irrefl _ (lt_trans hlb hrho)

end SafeGCD
