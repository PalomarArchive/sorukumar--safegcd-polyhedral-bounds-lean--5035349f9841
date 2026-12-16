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

public import SafeGCD.HDDivstepPolytope

/-!
# Pillar 2: Universal All-`M` and Cryptographic Bounds for `hddivsteps`

Proves Theorems 5 and 6 (`hddivstep_universal_termination` and `hddivstep_secp256k1_and_p521`)
using the 52-vertex exact-integer polyhedral certificate at `hdAlpha = 3701 / 5000`.
-/

@[expose] public section

open scoped Pointwise

namespace SafeGCD

/-! ### Invariant Hull Family `hdHull δ` for All Odd Integers `δ` -/

/-- Exact power formula `hdE^m = !![hdR^m, 0; 0, (hdR / 2)^m]`. -/
lemma hdE_pow (m : ℕ) :
    hdE ^ m = !![hdR ^ m, 0; 0, (hdR / 2) ^ m] := by
  induction m with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ m ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hdE, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]

lemma hdS_mul_hdE_pow (m : ℕ) :
    hdS * hdE ^ m = !![0, hdR * (hdR / 2) ^ m; -hdR / 2 * hdR ^ m, hdR / 2 * (hdR / 2) ^ m] := by
  rw [hdE_pow]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hdS, Matrix.mul_apply, Fin.sum_univ_two]

/-- Family of invariant hulls `hdHull δ` for odd integer `δ` (representing rational `δ/2`). -/
def hdHull (δ : ℤ) : Set (ℝ × ℝ) :=
  if δ = 1 then hdH12
  else if δ = -1 then hdHm12
  else if 1 < δ then matApply (hdE ^ ((δ - 1).toNat / 2)) '' hdH12
  else matApply (hdS * hdE ^ ((1 - δ).toNat / 2)) '' hdH12

/-- Tail matrix contraction: for every `m ≥ 3`, `hdE * (hdS * hdE^m) = (hdS * hdE^(m-1)) * T`
where `T` is a convex combination of `hdTp` and `hdTm`, hence preserves `hdH12`. -/
lemma hdTail_E_mem {m : ℕ} (hm : 3 ≤ m) {p : ℝ × ℝ} (hp : p ∈ hdH12) :
    matApply (hdE * (hdS * hdE ^ m)) p ∈ matApply (hdS * hdE ^ (m - 1)) '' hdH12 := by
  set t : ℝ := (1 + (16 : ℝ) / (2 : ℝ) ^ (m + 1)) / 2
  have hpow : (16 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
    have : (2 : ℝ) ^ 4 ≤ (2 : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at this; exact this
  have hfrac_le : (16 : ℝ) / (2 : ℝ) ^ (m + 1) ≤ 1 :=
    (div_le_one (by positivity)).mpr hpow
  have hfrac_nn : (0 : ℝ) ≤ (16 : ℝ) / (2 : ℝ) ^ (m + 1) := by positivity
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith
  have ht1 : 0 ≤ 1 - t := by dsimp only [t]; linarith
  set q : ℝ × ℝ := t • matApply hdTp p + (1 - t) • matApply hdTm p
  have hq : q ∈ hdH12 :=
    (convex_convexHull ℝ _) (hdTp_mem hp) (hdTm_mem hp) ht0 ht1 (by ring)
  refine ⟨q, hq, ?_⟩
  have h2m : (2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
  have h2split : (hdR / 2) ^ m = (hdR / 2) ^ (m - 1) * (hdR / 2) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
  have hRsplit : hdR ^ m = hdR ^ (m - 1) * hdR := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
  have h2rel : (hdR / 2) ^ (m - 1) = hdR ^ (m - 1) / (2 : ℝ) ^ (m - 1) := by rw [div_pow]
  have h2p : (2 : ℝ) ^ (m + 1) = 4 * (2 : ℝ) ^ (m - 1) := by
    rw [show m + 1 = 2 + (m - 1) by omega, pow_add]; ring
  ext
  · rw [hdS_mul_hdE_pow, hdS_mul_hdE_pow]
    simp only [matApply, hdE, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      q, hdTp, hdTm, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [h2split]
    ring
  · rw [hdS_mul_hdE_pow, hdS_mul_hdE_pow]
    simp only [matApply, hdE, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      q, hdTp, hdTm, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [h2split, hRsplit, h2rel]
    dsimp only [t]
    rw [h2p]
    have h2m1 : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
    field_simp [h2m1]
    ring

lemma hdTail_A_mem {m : ℕ} (hm : 3 ≤ m) {p : ℝ × ℝ} (hp : p ∈ hdH12) :
    matApply (hdA * (hdS * hdE ^ m)) p ∈ matApply (hdS * hdE ^ (m - 1)) '' hdH12 := by
  set t : ℝ := (1 - (16 : ℝ) / (2 : ℝ) ^ (m + 1)) / 2
  have hpow : (16 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
    have : (2 : ℝ) ^ 4 ≤ (2 : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at this; exact this
  have hfrac_le : (16 : ℝ) / (2 : ℝ) ^ (m + 1) ≤ 1 :=
    (div_le_one (by positivity)).mpr hpow
  have hfrac_nn : (0 : ℝ) ≤ (16 : ℝ) / (2 : ℝ) ^ (m + 1) := by positivity
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith
  have ht1 : 0 ≤ 1 - t := by dsimp only [t]; linarith
  set q : ℝ × ℝ := t • matApply hdTp p + (1 - t) • matApply hdTm p
  have hq : q ∈ hdH12 :=
    (convex_convexHull ℝ _) (hdTp_mem hp) (hdTm_mem hp) ht0 ht1 (by ring)
  refine ⟨q, hq, ?_⟩
  have h2split : (hdR / 2) ^ m = (hdR / 2) ^ (m - 1) * (hdR / 2) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
  have hRsplit : hdR ^ m = hdR ^ (m - 1) * hdR := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
  have h2rel : (hdR / 2) ^ (m - 1) = hdR ^ (m - 1) / (2 : ℝ) ^ (m - 1) := by rw [div_pow]
  have h2p : (2 : ℝ) ^ (m + 1) = 4 * (2 : ℝ) ^ (m - 1) := by
    rw [show m + 1 = 2 + (m - 1) by omega, pow_add]; ring
  ext
  · rw [hdS_mul_hdE_pow, hdS_mul_hdE_pow]
    simp only [matApply, hdA, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      q, hdTp, hdTm, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [h2split]
    ring
  · rw [hdS_mul_hdE_pow, hdS_mul_hdE_pow]
    simp only [matApply, hdA, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      q, hdTp, hdTm, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [h2split, hRsplit, h2rel]
    dsimp only [t]
    rw [h2p]
    have h2m1 : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
    field_simp [h2m1]
    ring

/-- Theorem 1 for `hddivsteps`: `hdE`, `hdS` (`δ > 0`), and `hdA` (`δ < 0`) map `hdHull δ`
into the target `hdHull δ'` for every odd integer `δ`. -/
lemma hdHull_step_E {δ : ℤ} (hodd : δ % 2 = 1) {p : ℝ × ℝ} (hp : p ∈ hdHull δ) :
    matApply hdE p ∈ hdHull (δ + 2) := by
  by_cases h1 : δ = 1
  · subst h1
    simp only [hdHull, ↓reduceIte] at hp
    have h3 : (1 : ℤ) + 2 = 3 := rfl
    rw [h3]; simp only [hdHull, show (3 : ℤ) ≠ 1 by omega, show (3 : ℤ) ≠ -1 by omega,
      show (1 : ℤ) < 3 by omega, ↓reduceIte]
    exact ⟨p, hp, by simp⟩
  · by_cases hm1 : δ = -1
    · subst hm1
      simp only [hdHull, show (-1 : ℤ) ≠ 1 by omega, ↓reduceIte] at hp
      have h1' : (-1 : ℤ) + 2 = 1 := rfl
      rw [h1']; simp only [hdHull, ↓reduceIte]
      exact hdE_mem hp
    · by_cases hgt : 1 < δ
      · simp only [hdHull, h1, hm1, hgt, ↓reduceIte] at hp
        rcases hp with ⟨w, hw, rfl⟩
        simp only [hdHull, show δ + 2 ≠ 1 by omega, show δ + 2 ≠ -1 by omega,
          show 1 < δ + 2 by omega, ↓reduceIte]
        refine ⟨w, hw, ?_⟩
        rw [← matApply_mul, ← pow_succ']
        congr 2
        omega
      · -- `δ ≤ -3` (odd)
        have hle : δ ≤ -3 := by omega
        simp only [hdHull, h1, hm1, hgt, ↓reduceIte] at hp
        rcases hp with ⟨w, hw, rfl⟩
        by_cases hm3 : δ = -3
        · subst hm3
          have hm1' : (-3 : ℤ) + 2 = -1 := rfl
          rw [hm1']; simp only [hdHull, show (-1 : ℤ) ≠ 1 by omega, ↓reduceIte]
          have hpow2 : ((1 - (-3 : ℤ)).toNat / 2) = 2 := by decide
          rw [hpow2, ← matApply_mul]
          have heq : hdE * (hdS * hdE ^ 2) = hdESE2 := by
            simp [hdESE2, pow_two, Matrix.mul_assoc]
          rw [heq]
          exact hdESE2_mem hw
        · have hle5 : δ ≤ -5 := by omega
          set m := (1 - δ).toNat / 2
          have hm3' : 3 ≤ m := by omega
          have hm_sub : (1 - (δ + 2)).toNat / 2 = m - 1 := by omega
          simp only [hdHull, show δ + 2 ≠ 1 by omega, show δ + 2 ≠ -1 by omega,
            show ¬ 1 < δ + 2 by omega, ↓reduceIte, hm_sub]
          rw [← matApply_mul]
          exact hdTail_E_mem hm3' hw

lemma hdHull_step_A {δ : ℤ} (hodd : δ % 2 = 1) (hneg : δ < 0) {p : ℝ × ℝ} (hp : p ∈ hdHull δ) :
    matApply hdA p ∈ hdHull (δ + 2) := by
  by_cases hm1 : δ = -1
  · subst hm1
    simp only [hdHull, show (-1 : ℤ) ≠ 1 by omega, ↓reduceIte] at hp
    have h1' : (-1 : ℤ) + 2 = 1 := rfl
    rw [h1']; simp only [hdHull, ↓reduceIte]
    exact hdA_mem hp
  · have hle : δ ≤ -3 := by omega
    simp only [hdHull, show δ ≠ 1 by omega, hm1, show ¬ 1 < δ by omega, ↓reduceIte] at hp
    rcases hp with ⟨w, hw, rfl⟩
    by_cases hm3 : δ = -3
    · subst hm3
      have hm1' : (-3 : ℤ) + 2 = -1 := rfl
      rw [hm1']; simp only [hdHull, show (-1 : ℤ) ≠ 1 by omega, ↓reduceIte]
      have hpow2 : ((1 - (-3 : ℤ)).toNat / 2) = 2 := by decide
      rw [hpow2, ← matApply_mul]
      have heq : hdA * (hdS * hdE ^ 2) = hdASE2 := by
        simp [hdASE2, pow_two, Matrix.mul_assoc]
      rw [heq]
      exact hdASE2_mem hw
    · have hle5 : δ ≤ -5 := by omega
      set m := (1 - δ).toNat / 2
      have hm3' : 3 ≤ m := by omega
      have hm_sub : (1 - (δ + 2)).toNat / 2 = m - 1 := by omega
      simp only [hdHull, show δ + 2 ≠ 1 by omega, show δ + 2 ≠ -1 by omega,
        show ¬ 1 < δ + 2 by omega, ↓reduceIte, hm_sub]
      rw [← matApply_mul]
      exact hdTail_A_mem hm3' hw

lemma hdHull_step_S {δ : ℤ} (hodd : δ % 2 = 1) (hpos : 0 < δ) {p : ℝ × ℝ} (hp : p ∈ hdHull δ) :
    matApply hdS p ∈ hdHull (2 - δ) := by
  by_cases h1 : δ = 1
  · subst h1
    simp only [hdHull, ↓reduceIte] at hp
    have h1' : (2 : ℤ) - 1 = 1 := rfl
    rw [h1']; simp only [hdHull, ↓reduceIte]
    exact hdS_mem hp
  · have hge3 : 3 ≤ δ := by omega
    simp only [hdHull, h1, show δ ≠ -1 by omega, show 1 < δ by omega, ↓reduceIte] at hp
    rcases hp with ⟨w, hw, rfl⟩
    by_cases h3 : δ = 3
    · subst h3
      have hm1 : (2 : ℤ) - 3 = -1 := rfl
      rw [hm1]; simp only [hdHull, show (-1 : ℤ) ≠ 1 by omega, ↓reduceIte]
      have hpow1 : ((3 - 1 : ℤ).toNat / 2) = 1 := by decide
      rw [hpow1, pow_one, ← matApply_mul]
      exact hdSE_mem hw
    · have hge5 : 5 ≤ δ := by omega
      simp only [hdHull, show 2 - δ ≠ 1 by omega, show 2 - δ ≠ -1 by omega,
        show ¬ 1 < 2 - δ by omega, ↓reduceIte]
      refine ⟨w, hw, ?_⟩
      rw [← matApply_mul]
      congr 3
      omega

/-- Theorem 2 for `hddivsteps`: `|g|` bound on `hdHull δ` for odd `δ > 0`. -/
lemma hdHull_snd_bound {δ : ℤ} (_hodd : δ % 2 = 1) (hpos : 0 < δ) {p : ℝ × ℝ} (hp : p ∈ hdHull δ) :
    |p.2| ≤ 100000 * (2 * hdAlpha) ^ (-(((δ - 1).toNat / 2 : ℕ) : ℤ)) := by
  have hhdR_pos : 0 < hdR := by unfold hdR; norm_num
  have hhdAlpha_pos : 0 < hdAlpha := by unfold hdAlpha; norm_num
  by_cases h1 : δ = 1
  · subst h1
    simp only [hdHull, ↓reduceIte] at hp
    simpa using hdH12_snd_bound hp
  · simp only [hdHull, h1, show δ ≠ -1 by omega, show 1 < δ by omega, ↓reduceIte] at hp
    rcases hp with ⟨w, hw, rfl⟩
    set m := (δ - 1).toNat / 2
    have hw2 := hdH12_snd_bound hw
    have hp2 : (matApply (hdE ^ m) w).2 = (hdR / 2) ^ m * w.2 := by
      simp [matApply, hdE_pow]
    rw [hp2, abs_mul, abs_of_nonneg (pow_nonneg (by linarith) m)]
    have hrel : (hdR / 2) ^ m = (2 * hdAlpha) ^ (-(m : ℤ)) := by
      rw [zpow_neg, zpow_natCast, ← inv_pow]
      congr 1
      unfold hdR hdAlpha; norm_num
    rw [hrel, mul_comm]
    exact mul_le_mul_of_nonneg_right hw2 (zpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * hdAlpha) _)

/-! ### Linking Integer `hddivstep` to `hdHull` and Termination Invariant -/

lemma hddivstep_preserves_invariants {s : ℤ × ℤ × ℤ} (hodd : s.1 % 2 = 1) (hf : Odd s.2.1) :
    (hddivstep s).1 % 2 = 1 ∧
    Odd (hddivstep s).2.1 ∧
    Int.gcd (hddivstep s).2.1 (hddivstep s).2.2 = Int.gcd s.2.1 s.2.2 := by
  rcases s with ⟨δ, f, g⟩
  dsimp only [hddivstep]
  split_ifs with h1 h2
  · have hgo : Odd g := odd_of_mod_two_ne_zero h1.2
    refine ⟨by omega, hgo, ?_⟩
    rw [int_gcd_div_two_of_odd_left hgo (mod_two_eq_zero_of_odd_sub hf h1.2), int_gcd_sub_left]
  · refine ⟨by omega, hf, ?_⟩
    rw [int_gcd_div_two_of_odd_left hf (mod_two_eq_zero_of_odd_add hf h2), int_gcd_add_left]
  · have hg0 : g % 2 = 0 := by omega
    refine ⟨by omega, hf, int_gcd_div_two_of_odd_left hf hg0⟩

lemma hddivstep_zero_fixed {δ f : ℤ} : (hddivstep (δ, f, 0)).2.2 = 0 := by
  simp [hddivstep]

lemma hddivstep_iter_invariants (k : ℕ) (δ f g : ℤ) (hodd : δ % 2 = 1) (hf : Odd f) :
    (hddivstep^[k] (δ, f, g)).1 % 2 = 1 ∧
    Odd (hddivstep^[k] (δ, f, g)).2.1 ∧
    Int.gcd (hddivstep^[k] (δ, f, g)).2.1 (hddivstep^[k] (δ, f, g)).2.2 = Int.gcd f g := by
  induction k with
  | zero => exact ⟨hodd, hf, rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hs := hddivstep_preserves_invariants ih.1 ih.2.1
    exact ⟨hs.1, hs.2.1, hs.2.2.trans ih.2.2⟩

/-- Theorem 3 for `hddivsteps`: real trajectory `(f_k, g_k)` scaled by `100000 / (q * α^k)` stays
in `hdHull δ_k`. -/
lemma hddivstep_hull_invariant (k : ℕ) (f g : ℤ) (hf : Odd f) (q : ℝ) (hq : 0 < q)
    (hinit : ((100000 / q) • ((f : ℝ), (g : ℝ))) ∈ hdH12) :
    let s := hddivstep^[k] (1, f, g)
    ((100000 / (q * hdAlpha ^ k)) • ((s.2.1 : ℝ), (s.2.2 : ℝ))) ∈ hdHull s.1 := by
  have hαpos : 0 < hdAlpha := by unfold hdAlpha; norm_num
  induction k with
  | zero =>
    simpa [hdHull] using hinit
  | succ k ih =>
    have hinv := hddivstep_iter_invariants k 1 f g (by norm_num) hf
    have hsc : (100000 / (q * hdAlpha ^ (k + 1))) = hdR * (100000 / (q * hdAlpha ^ k)) := by
      rw [pow_succ]
      unfold hdR hdAlpha
      field_simp [hq.ne']
    rw [Function.iterate_succ_apply']
    rcases hs : hddivstep^[k] (1, f, g) with ⟨δ, f', g'⟩
    rw [hs] at ih hinv
    have hodd : δ % 2 = 1 := hinv.1
    have hof : Odd f' := hinv.2.1
    dsimp only [hddivstep]
    split_ifs with h1 h2
    · have hdiv : (((g' - f') / 2 : ℤ) : ℝ) = ((g' : ℝ) - (f' : ℝ)) / 2 := by
        have h2' := mod_two_eq_zero_of_odd_sub hof h1.2
        have : 2 * ((g' - f') / 2) = g' - f' := by omega
        have : (2 : ℝ) * (((g' - f') / 2 : ℤ) : ℝ) = (g' : ℝ) - (f' : ℝ) := by exact_mod_cast this
        linarith
      have hS := hdHull_step_S hodd h1.1 ih
      convert hS using 1
      ext
      · simp [matApply, hdS, hsc]; ring
      · simp [matApply, hdS, hsc, hdiv]; ring
    · have hδneg : δ < 0 := by omega
      have hdiv : (((g' + f') / 2 : ℤ) : ℝ) = ((g' : ℝ) + (f' : ℝ)) / 2 := by
        have h2' := mod_two_eq_zero_of_odd_add hof h2
        have : 2 * ((g' + f') / 2) = g' + f' := by omega
        have : (2 : ℝ) * (((g' + f') / 2 : ℤ) : ℝ) = (g' : ℝ) + (f' : ℝ) := by exact_mod_cast this
        linarith
      have hA := hdHull_step_A hodd hδneg ih
      convert hA using 1
      ext
      · simp [matApply, hdA, hsc]; ring
      · simp [matApply, hdA, hsc, hdiv]; ring
    · have hg0 : g' % 2 = 0 := by omega
      have hdiv : ((g' / 2 : ℤ) : ℝ) = (g' : ℝ) / 2 := by
        have : 2 * (g' / 2) = g' := by omega
        have : (2 : ℝ) * ((g' / 2 : ℤ) : ℝ) = (g' : ℝ) := by exact_mod_cast this
        linarith
      have hE := hdHull_step_E hodd ih
      convert hE using 1
      ext
      · simp [matApply, hdE, hsc]; ring
      · simp [matApply, hdE, hsc, hdiv]; ring

/-- Theorem 4 for `hddivsteps`: termination invariant. -/
lemma hddivstep_term_invariant (k : ℕ) (f g : ℤ) (hf : Odd f) (q : ℝ) (hq : 0 < q)
    (hinit : ((100000 / q) • ((f : ℝ), (g : ℝ))) ∈ hdH12) :
    let s := hddivstep^[k] (1, f, g)
    s.2.2 = 0 ∨ 1 ≤ q * hdAlpha ^ k * (2 * hdAlpha) ^ (-(((s.1.natAbs - 1) / 2 : ℕ) : ℤ)) := by
  have hαpos : 0 < hdAlpha := by unfold hdAlpha; norm_num
  have h2α2 : (1 : ℝ) ≤ 2 * hdAlpha ^ 2 := by unfold hdAlpha; norm_num
  have h2αpos : (0 : ℝ) < 2 * hdAlpha := by unfold hdAlpha; norm_num
  induction k with
  | zero =>
    by_cases hg0 : g = 0
    · exact Or.inl hg0
    · right
      have hbd := hdH12_snd_bound hinit
      have hg1 : (1 : ℝ) ≤ |(g : ℝ)| := by
        have : (1 : ℤ) ≤ |g| := Int.one_le_abs hg0
        exact_mod_cast this
      simp only [Prod.smul_snd, smul_eq_mul, abs_mul,
        abs_of_pos (div_pos (by norm_num : (0 : ℝ) < 100000) hq)] at hbd
      have hq1 : 1 ≤ q := by
        have hle : 100000 / q ≤ 100000 := le_trans (le_mul_of_one_le_right (by positivity) hg1) hbd
        rw [div_le_iff₀ hq] at hle
        linarith
      simpa using hq1
  | succ k ih =>
    have hinv := hddivstep_iter_invariants k 1 f g (by norm_num) hf
    rw [Function.iterate_succ_apply']
    rcases hs : hddivstep^[k] (1, f, g) with ⟨δ, f', g'⟩
    rw [hs] at ih hinv
    rcases ih with hgz | hprev
    · left
      subst hgz
      exact hddivstep_zero_fixed
    · by_cases hgz' : (hddivstep (δ, f', g')).2.2 = 0
      · exact Or.inl hgz'
      · right
        have hinv' := hddivstep_preserves_invariants hinv.1 hinv.2.1
        have hodd' : (hddivstep (δ, f', g')).1 % 2 = 1 := hinv'.1
        by_cases hδpos : 0 < (hddivstep (δ, f', g')).1
        · have hhull := hddivstep_hull_invariant (k + 1) f g hf q hq hinit
          rw [Function.iterate_succ_apply', hs] at hhull
          have hbd := hdHull_snd_bound hodd' hδpos hhull
          have hsc_pos : 0 < 100000 / (q * hdAlpha ^ (k + 1)) := by positivity
          simp only [Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_pos hsc_pos] at hbd
          have hg1 : (1 : ℝ) ≤ |((hddivstep (δ, f', g')).2.2 : ℝ)| := by
            have : (1 : ℤ) ≤ |(hddivstep (δ, f', g')).2.2| := Int.one_le_abs hgz'
            exact_mod_cast this
          have hle : 100000 / (q * hdAlpha ^ (k + 1)) ≤
              100000 * (2 * hdAlpha) ^ (-((((hddivstep (δ, f', g')).1 - 1).toNat / 2 : ℕ) : ℤ)) :=
            le_trans (by nlinarith) hbd
          have hnat : ((hddivstep (δ, f', g')).1 - 1).toNat / 2 =
              ((hddivstep (δ, f', g')).1.natAbs - 1) / 2 := by omega
          rw [hnat] at hle
          rw [div_le_iff₀ (by positivity)] at hle
          have h1 : (100000 : ℝ) ≤ 100000 * (q * hdAlpha ^ (k + 1) *
              (2 * hdAlpha) ^ (-((((hddivstep (δ, f', g')).1.natAbs - 1) / 2 : ℕ) : ℤ))) := by
            linarith
          linarith
        · have hδneg' : (hddivstep (δ, f', g')).1 < 0 := by omega
          have hodd : δ % 2 = 1 := hinv.1
          have hstep_abs : ((hddivstep (δ, f', g')).1.natAbs - 1) / 2 + 1 = (δ.natAbs - 1) / 2 := by
            dsimp only [hddivstep] at hδneg' ⊢
            split_ifs at hδneg' ⊢ <;> omega
          have hexp :
              q * hdAlpha ^ (k + 1) * (2 * hdAlpha) ^ (-((((hddivstep (δ, f', g')).1.natAbs - 1) / 2 : ℕ) : ℤ)) =
              (2 * hdAlpha ^ 2) * (q * hdAlpha ^ k * (2 * hdAlpha) ^ (-(((δ.natAbs - 1) / 2 : ℕ) : ℤ))) := by
            set m' : ℕ := ((hddivstep (δ, f', g')).1.natAbs - 1) / 2
            have hm : (δ.natAbs - 1) / 2 = m' + 1 := hstep_abs.symm
            rw [hm, pow_succ]
            have hz : (2 * hdAlpha) ^ (-((m' + 1 : ℕ) : ℤ)) =
                (2 * hdAlpha) ^ (-(m' : ℤ)) * (2 * hdAlpha)⁻¹ := by
              rw [show -((m' + 1 : ℕ) : ℤ) = -(m' : ℤ) + (-1) by omega,
                zpow_add₀ h2αpos.ne', zpow_neg_one]
            rw [hz]
            field_simp [h2αpos.ne']
          rw [hexp]
          nlinarith

/-- Complete proof of Theorem 5 (`hddivstep_universal_termination`). -/
theorem hddivstep_universal_termination_proof (M : ℕ) (hM : 1 ≤ M) (f g : ℤ)
    (hf : Odd f) (hg0 : 0 ≤ g) (hgf : g ≤ f) (hfM : f ≤ M) (k : ℕ)
    (hk : (1102 / 1000 : ℝ) * (M : ℝ) * (3701 / 5000 : ℝ) ^ k < 1) :
    let res := hddivstep^[k] (1, f, g)
    res.2.2 = 0 ∧ res.2.1.natAbs = Int.gcd f g := by
  set q : ℝ := (1102 / 1000 : ℝ) * (M : ℝ)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hq : 0 < q := by positivity
  -- Embed `(100000 / q) • (f, g)` into `hdH12` via the triangle `conv{(0,0), (1,0), (1,1)}`.
  have hinit : ((100000 / q) • ((f : ℝ), (g : ℝ))) ∈ hdH12 := by
    have hconv := convex_convexHull ℝ (intPt '' {p | p ∈ hdH12Verts})
    set a : ℝ := ((f - g : ℤ) : ℝ) / (M : ℝ)
    set b : ℝ := (g : ℝ) / (M : ℝ)
    set c : ℝ := 1 - a - b
    have ha0 : 0 ≤ a := div_nonneg (by exact_mod_cast (by omega : 0 ≤ f - g)) hMpos.le
    have hb0 : 0 ≤ b := div_nonneg (by exact_mod_cast hg0) hMpos.le
    have hab : a + b ≤ 1 := by
      dsimp only [a, b]
      rw [← add_div, div_le_one hMpos]
      have : (f : ℝ) ≤ (M : ℝ) := by exact_mod_cast hfM
      push_cast; linarith
    have hc0 : 0 ≤ c := by dsimp only [c]; linarith
    have hcomb : c • (0 : ℝ × ℝ) + (a + b) • ((if a + b = 0 then (0 : ℝ × ℝ) else
        (a / (a + b)) • ((100000000 : ℝ) / 1102, 0) +
        (b / (a + b)) • ((100000000 : ℝ) / 1102, (100000000 : ℝ) / 1102))) ∈ hdH12 := by
      refine hconv hdH12_zero_mem ?_ hc0 (by linarith) (by ring)
      split_ifs with hz
      · exact hdH12_zero_mem
      · have habp : 0 < a + b := lt_of_le_of_ne (by linarith) (Ne.symm hz)
        exact hconv hdH12_tri_10 hdH12_tri_11 (div_nonneg ha0 habp.le)
          (div_nonneg hb0 habp.le) (by rw [← add_div, div_self habp.ne'])
    convert hcomb using 1
    by_cases hz : a + b = 0
    · have hf0 : (f : ℝ) = 0 := by
        dsimp only [a, b] at hz
        rw [← add_div, div_eq_zero_iff] at hz
        have h1 := hz.resolve_right hMpos.ne'
        push_cast at h1; linarith
      have hg0' : (g : ℝ) = 0 := by
        have hgfR : (g : ℝ) ≤ (f : ℝ) := by exact_mod_cast hgf
        have hg0R : (0 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg0
        linarith
      simp [hz, hf0, hg0']
    · simp only [hz, ↓reduceIte]
      have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
      ext
      · simp only [Prod.smul_fst, Prod.fst_add, Prod.fst_zero, smul_eq_mul, mul_zero, zero_add]
        have hlin : (a + b) * (a / (a + b) * ((100000000 : ℝ) / 1102) +
            b / (a + b) * ((100000000 : ℝ) / 1102)) = (a + b) * ((100000000 : ℝ) / 1102) := by
          field_simp [hz]
        rw [hlin]
        dsimp only [q, a, b]
        push_cast
        field_simp [hMne]
        ring
      · simp only [Prod.smul_snd, Prod.snd_add, Prod.snd_zero, smul_eq_mul, mul_zero, zero_add]
        have hlin : (a + b) * (b / (a + b) * ((100000000 : ℝ) / 1102)) =
            b * ((100000000 : ℝ) / 1102) := by
          field_simp [hz]
        rw [hlin]
        dsimp only [q, b]
        field_simp [hMne]
        ring
  have hterm := hddivstep_term_invariant k f g hf q hq hinit
  have hinv := hddivstep_iter_invariants k 1 f g (by norm_num) hf
  have hgz : (hddivstep^[k] (1, f, g)).2.2 = 0 := by
    rcases hterm with hgz | hge
    · exact hgz
    · exfalso
      have h2α_ge1 : (1 : ℝ) ≤ 2 * hdAlpha := by unfold hdAlpha; norm_num
      have hpow_le1 : (2 * hdAlpha) ^ (-((((hddivstep^[k] (1, f, g)).1.natAbs - 1) / 2 : ℕ) : ℤ)) ≤ 1 :=
        zpow_le_one_of_nonpos₀ h2α_ge1 (by omega)
      have hqα_lt1 : q * hdAlpha ^ k < 1 := hk
      have hprod_le : q * hdAlpha ^ k *
          (2 * hdAlpha) ^ (-((((hddivstep^[k] (1, f, g)).1.natAbs - 1) / 2 : ℕ) : ℤ)) ≤
          q * hdAlpha ^ k := by
        have : 0 ≤ q * hdAlpha ^ k := by unfold hdAlpha; positivity
        nlinarith
      linarith
  refine ⟨hgz, ?_⟩
  have hgcd := hinv.2.2
  rw [hgz, Int.gcd_zero_right] at hgcd
  exact hgcd

/-- Complete proof of Theorem 6 (`hddivstep_secp256k1_and_p521`). -/
theorem hddivstep_secp256k1_and_p521_proof :
    (∀ f g : ℤ, Odd f → 0 ≤ g → g ≤ f → f ≤ 2 ^ 256 →
      let res := hddivstep^[591] (1, f, g)
      res.2.2 = 0 ∧ res.2.1.natAbs = Int.gcd f g) ∧
    (∀ f g : ℤ, Odd f → 0 ≤ g → g ≤ f → f ≤ 2 ^ 521 →
      let res := hddivstep^[1201] (1, f, g)
      res.2.2 = 0 ∧ res.2.1.natAbs = Int.gcd f g) := by
  have h30 : (2 : ℝ) ^ 13 * (3701 / 5000 : ℝ) ^ 30 < (987 / 1000 : ℝ) := by norm_num
  constructor
  · intro f g hf hg0 hgf hf256
    refine hddivstep_universal_termination_proof (2 ^ 256) (by norm_num) f g hf hg0 hgf
      (by exact_mod_cast hf256) 591 ?_
    have h19 : ((2 : ℝ) ^ 13 * (3701 / 5000 : ℝ) ^ 30) ^ 19 < (987 / 1000 : ℝ) ^ 19 :=
      pow_lt_pow_left₀ h30 (by positivity) (by norm_num)
    have h19' : (2 : ℝ) ^ 247 * (3701 / 5000 : ℝ) ^ 570 < (987 / 1000 : ℝ) ^ 19 := by
      rw [mul_pow, ← pow_mul, ← pow_mul] at h19
      simpa using h19
    have hrem : (1102 / 1000 : ℝ) * (2 : ℝ) ^ 9 * (3701 / 5000 : ℝ) ^ 21 *
        (987 / 1000 : ℝ) ^ 19 < 1 := by norm_num
    have hcast : ((2 ^ 256 : ℕ) : ℝ) = (2 : ℝ) ^ 256 := by rw [Nat.cast_pow, Nat.cast_ofNat]
    rw [hcast]
    have hsp : (1102 / 1000 : ℝ) * (2 : ℝ) ^ 256 * (3701 / 5000 : ℝ) ^ 591 =
        ((1102 / 1000 : ℝ) * (2 : ℝ) ^ 9 * (3701 / 5000 : ℝ) ^ 21) *
        ((2 : ℝ) ^ 247 * (3701 / 5000 : ℝ) ^ 570) := by
      rw [show (256 : ℕ) = 9 + 247 by norm_num, show (591 : ℕ) = 21 + 570 by norm_num,
        pow_add, pow_add]
      generalize (2 : ℝ) ^ 247 = A; generalize (3701 / 5000 : ℝ) ^ 570 = B; ring
    rw [hsp]
    have hlt := mul_lt_mul_of_pos_left h19' (show (0 : ℝ) < (1102 / 1000 : ℝ) * (2 : ℝ) ^ 9 * (3701 / 5000 : ℝ) ^ 21 by positivity)
    exact lt_trans hlt hrem
  · intro f g hf hg0 hgf hf521
    have hwrap : ∀ n : ℕ, f ≤ (2 : ℤ) ^ n →
        (1102 / 1000 : ℝ) * (2 : ℝ) ^ n * (3701 / 5000 : ℝ) ^ 1201 < 1 →
        let res := hddivstep^[1201] (1, f, g)
        res.2.2 = 0 ∧ res.2.1.natAbs = Int.gcd f g := by
      intro n hfn hkn
      exact hddivstep_universal_termination_proof (2 ^ n) (Nat.one_le_pow n 2 (by norm_num)) f g hf hg0 hgf
        (by exact_mod_cast hfn) 1201 (by simpa [Nat.cast_pow] using hkn)
    refine hwrap 521 hf521 ?_
    have h10 : (987 / 1000 : ℝ) ^ 10 < (878 / 1000 : ℝ) := by norm_num
    have h40 : ((2 : ℝ) ^ 13 * (3701 / 5000 : ℝ) ^ 30) ^ 40 < (878 / 1000 : ℝ) ^ 4 := by
      have h1 := pow_lt_pow_left₀ h30 (by positivity) (by norm_num : 40 ≠ 0)
      have h2 := pow_lt_pow_left₀ h10 (by positivity) (by norm_num : 4 ≠ 0)
      rw [← pow_mul] at h2
      exact lt_trans h1 h2
    have h40' : (2 : ℝ) ^ 520 * (3701 / 5000 : ℝ) ^ 1200 < (878 / 1000 : ℝ) ^ 4 := by
      rw [mul_pow, ← pow_mul, ← pow_mul] at h40
      simpa using h40
    have hrem : (1102 / 1000 : ℝ) * 2 * (3701 / 5000 : ℝ) * (878 / 1000 : ℝ) ^ 4 < 1 := by
      norm_num
    have hsp : (1102 / 1000 : ℝ) * (2 : ℝ) ^ 521 * (3701 / 5000 : ℝ) ^ 1201 =
        ((1102 / 1000 : ℝ) * 2 * (3701 / 5000 : ℝ)) *
        ((2 : ℝ) ^ 520 * (3701 / 5000 : ℝ) ^ 1200) := by
      rw [show (521 : ℕ) = 1 + 520 by norm_num, show (1201 : ℕ) = 1 + 1200 by norm_num,
        pow_add, pow_add, pow_one, pow_one]
      generalize (2 : ℝ) ^ 520 = A; generalize (3701 / 5000 : ℝ) ^ 1200 = B; ring
    rw [hsp]
    have hlt := mul_lt_mul_of_pos_left h40' (show (0 : ℝ) < (1102 / 1000 : ℝ) * 2 * (3701 / 5000 : ℝ) by positivity)
    exact lt_trans hlt hrem

end SafeGCD
