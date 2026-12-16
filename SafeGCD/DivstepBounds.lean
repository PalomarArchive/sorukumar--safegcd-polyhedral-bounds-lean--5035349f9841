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

public import SafeGCD.DivstepPolytope

/-!
# Pillar 1: Return-Cycle Spectral-Radius & Universal All-`M` Bounds for Standard `divsteps`

Proves Theorems 1, 2, 3, and 4 using the exact 22/24-vertex algebraic polytope `(divH1, divH0)`
at `divstepAlpha = ((561 + √249185) / 2^15)^(1/14)`:
1. `divstep_jsr_upper_bound_proof` — every complex eigenvalue of every nonempty return cycle
   at `δ = 1` satisfies `‖μ‖ ≤ divstepAlpha ^ N`.
2. `divstep_jsr_lower_bound_proof` — formalization of the Bernstein–Yang (§F.1) 14-step cycle
   `ESEESASASESASA` attaining exact eigenvalue `divstepAlpha ^ 14`.
3. `divstep_universal_termination_proof` — unconditional all-`M` termination and GCD correctness
   (both general `k` and even-`k` parity-sharpened via `δ_k ≡ k + 1 (mod 2)`).
4. `divstep_secp256k1_and_p521_proof` — `725` steps for `M = 2^256` (`-16` vs. BY19's universal
   `741`; `1` step above O'Connor's 256-bit Coq bound `724`) and `1474` steps for `M = 2^521`
   (`-31` vs. BY19's `1505`).
-/

@[expose] public section

open scoped Pointwise

namespace SafeGCD

/-! ### Invariant Hull Family `divHull δ` for All Integers `δ : ℤ` -/

lemma divE_pow (m : ℕ) : divE ^ m = !![divR ^ m, 0; 0, (divR / 2) ^ m] := by
  induction m with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ m ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [divE, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]

lemma divS_mul_divE_pow (m : ℕ) :
    divS * divE ^ m = !![0, divR * (divR / 2) ^ m; -divR / 2 * divR ^ m, divR / 2 * (divR / 2) ^ m] := by
  rw [divE_pow]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [divS, Matrix.mul_apply, Fin.sum_univ_two]

/-- Family of invariant hulls `divHull δ` for all integers `δ : ℤ`. -/
def divHull (δ : ℤ) : Set (ℝ × ℝ) :=
  if δ = 1 then divH1
  else if δ = 0 then divH0
  else if 1 < δ then matApply (divE ^ (δ - 1).toNat) '' divH1
  else matApply (divS * divE ^ (-δ).toNat) '' divH1

/-- Tail contraction for `δ ≤ -2` (`m = -δ ≥ 2`): `divE * (divS * divE^m)` lands in
`(divS * divE^(m-1)) '' divH1` via a convex combination of `divTp` and `divTm`. -/
lemma divTail_E_mem {m : ℕ} (hm : 2 ≤ m) {p : ℝ × ℝ} (hp : p ∈ divH1) :
    matApply (divE * (divS * divE ^ m)) p ∈ matApply (divS * divE ^ (m - 1)) '' divH1 := by
  set t : ℝ := (1 + (8 : ℝ) / (2 : ℝ) ^ (m + 1)) / 2
  have hpow : (8 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
    have : (2 : ℝ) ^ 3 ≤ (2 : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at this; exact this
  have hfrac_le : (8 : ℝ) / (2 : ℝ) ^ (m + 1) ≤ 1 := (div_le_one (by positivity)).mpr hpow
  have hfrac_nn : (0 : ℝ) ≤ (8 : ℝ) / (2 : ℝ) ^ (m + 1) := by positivity
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith
  have ht1 : 0 ≤ 1 - t := by dsimp only [t]; linarith
  set q : ℝ × ℝ := t • matApply divTp p + (1 - t) • matApply divTm p
  have hq : q ∈ divH1 :=
    (convex_convexHull ℝ _) (divTp_mem hp) (divTm_mem hp) ht0 ht1 (by ring)
  refine ⟨q, hq, ?_⟩
  have h2split : (divR / 2) ^ m = (divR / 2) ^ (m - 1) * (divR / 2) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
  have hRsplit : divR ^ m = divR ^ (m - 1) * divR := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
  have h2rel : (divR / 2) ^ (m - 1) = divR ^ (m - 1) / (2 : ℝ) ^ (m - 1) := by rw [div_pow]
  have h2p : (2 : ℝ) ^ (m + 1) = 4 * (2 : ℝ) ^ (m - 1) := by
    rw [show m + 1 = 2 + (m - 1) by omega, pow_add]; ring
  ext
  · rw [divS_mul_divE_pow, divS_mul_divE_pow]
    simp only [matApply, divE, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      q, divTp, divTm, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [h2split]
    ring
  · rw [divS_mul_divE_pow, divS_mul_divE_pow]
    simp only [matApply, divE, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      q, divTp, divTm, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [h2split, hRsplit, h2rel]
    dsimp only [t]
    rw [h2p]
    have h2m1 : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
    field_simp [h2m1]
    ring

lemma divTail_A_mem {m : ℕ} (hm : 2 ≤ m) {p : ℝ × ℝ} (hp : p ∈ divH1) :
    matApply (divA * (divS * divE ^ m)) p ∈ matApply (divS * divE ^ (m - 1)) '' divH1 := by
  set t : ℝ := (1 - (8 : ℝ) / (2 : ℝ) ^ (m + 1)) / 2
  have hpow : (8 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
    have : (2 : ℝ) ^ 3 ≤ (2 : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at this; exact this
  have hfrac_le : (8 : ℝ) / (2 : ℝ) ^ (m + 1) ≤ 1 := (div_le_one (by positivity)).mpr hpow
  have hfrac_nn : (0 : ℝ) ≤ (8 : ℝ) / (2 : ℝ) ^ (m + 1) := by positivity
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith
  have ht1 : 0 ≤ 1 - t := by dsimp only [t]; linarith
  set q : ℝ × ℝ := t • matApply divTp p + (1 - t) • matApply divTm p
  have hq : q ∈ divH1 :=
    (convex_convexHull ℝ _) (divTp_mem hp) (divTm_mem hp) ht0 ht1 (by ring)
  refine ⟨q, hq, ?_⟩
  have h2split : (divR / 2) ^ m = (divR / 2) ^ (m - 1) * (divR / 2) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
  have hRsplit : divR ^ m = divR ^ (m - 1) * divR := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
  have h2rel : (divR / 2) ^ (m - 1) = divR ^ (m - 1) / (2 : ℝ) ^ (m - 1) := by rw [div_pow]
  have h2p : (2 : ℝ) ^ (m + 1) = 4 * (2 : ℝ) ^ (m - 1) := by
    rw [show m + 1 = 2 + (m - 1) by omega, pow_add]; ring
  ext
  · rw [divS_mul_divE_pow, divS_mul_divE_pow]
    simp only [matApply, divA, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      q, divTp, divTm, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [h2split]
    ring
  · rw [divS_mul_divE_pow, divS_mul_divE_pow]
    simp only [matApply, divA, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      q, divTp, divTm, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [h2split, hRsplit, h2rel]
    dsimp only [t]
    rw [h2p]
    have h2m1 : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
    field_simp [h2m1]
    ring

/-- One-step hull invariance for `E`, `A` (`δ ≤ 0`), and `S` (`0 < δ`) across ALL `δ : ℤ`. -/
lemma divHull_step_E {δ : ℤ} {p : ℝ × ℝ} (hp : p ∈ divHull δ) :
    matApply divE p ∈ divHull (δ + 1) := by
  by_cases h1 : δ = 1
  · subst h1
    simp only [divHull, ↓reduceIte] at hp
    have h2 : (1 : ℤ) + 1 = 2 := rfl
    rw [h2]; simp only [divHull, show (2 : ℤ) ≠ 1 by omega, show (2 : ℤ) ≠ 0 by omega,
      show (1 : ℤ) < 2 by omega, ↓reduceIte]
    exact ⟨p, hp, by simp⟩
  · by_cases h0 : δ = 0
    · subst h0
      simp only [divHull, show (0 : ℤ) ≠ 1 by omega, ↓reduceIte] at hp
      have h1' : (0 : ℤ) + 1 = 1 := rfl
      rw [h1']; simp only [divHull, ↓reduceIte]
      exact divE_mem hp
    · by_cases hgt : 1 < δ
      · simp only [divHull, h1, h0, hgt, ↓reduceIte] at hp
        rcases hp with ⟨w, hw, rfl⟩
        simp only [divHull, show δ + 1 ≠ 1 by omega, show δ + 1 ≠ 0 by omega,
          show 1 < δ + 1 by omega, ↓reduceIte]
        refine ⟨w, hw, ?_⟩
        rw [← matApply_mul, ← pow_succ']
        congr 2
        omega
      · -- `δ ≤ -1`
        have hle : δ ≤ -1 := by omega
        simp only [divHull, h1, h0, hgt, ↓reduceIte] at hp
        rcases hp with ⟨w, hw, rfl⟩
        by_cases hm1 : δ = -1
        · subst hm1
          have h0' : (-1 : ℤ) + 1 = 0 := rfl
          rw [h0']; simp only [divHull, show (0 : ℤ) ≠ 1 by omega, ↓reduceIte]
          have hpow1 : (-(-1 : ℤ)).toNat = 1 := by decide
          rw [hpow1, pow_one, ← matApply_mul]
          have heq : divE * (divS * divE) = divESE := by simp [divESE, Matrix.mul_assoc]
          rw [heq]
          exact divESE_mem hw
        · set m := (-δ).toNat
          have hm2 : 2 ≤ m := by omega
          have hm_sub : (-(δ + 1)).toNat = m - 1 := by omega
          simp only [divHull, show δ + 1 ≠ 1 by omega, show δ + 1 ≠ 0 by omega,
            show ¬ 1 < δ + 1 by omega, ↓reduceIte, hm_sub]
          rw [← matApply_mul]
          exact divTail_E_mem hm2 hw

lemma divHull_step_A {δ : ℤ} (hδ : δ ≤ 0) {p : ℝ × ℝ} (hp : p ∈ divHull δ) :
    matApply divA p ∈ divHull (δ + 1) := by
  by_cases h0 : δ = 0
  · subst h0
    simp only [divHull, show (0 : ℤ) ≠ 1 by omega, ↓reduceIte] at hp
    have h1' : (0 : ℤ) + 1 = 1 := rfl
    rw [h1']; simp only [divHull, ↓reduceIte]
    exact divA_mem hp
  · simp only [divHull, show δ ≠ 1 by omega, h0, show ¬ 1 < δ by omega, ↓reduceIte] at hp
    rcases hp with ⟨w, hw, rfl⟩
    by_cases hm1 : δ = -1
    · subst hm1
      have h0' : (-1 : ℤ) + 1 = 0 := rfl
      rw [h0']; simp only [divHull, show (0 : ℤ) ≠ 1 by omega, ↓reduceIte]
      have hpow1 : (-(-1 : ℤ)).toNat = 1 := by decide
      rw [hpow1, pow_one, ← matApply_mul]
      have heq : divA * (divS * divE) = divASE := by simp [divASE, Matrix.mul_assoc]
      rw [heq]
      exact divASE_mem hw
    · set m := (-δ).toNat
      have hm2 : 2 ≤ m := by omega
      have hm_sub : (-(δ + 1)).toNat = m - 1 := by omega
      simp only [divHull, show δ + 1 ≠ 1 by omega, show δ + 1 ≠ 0 by omega,
        show ¬ 1 < δ + 1 by omega, ↓reduceIte, hm_sub]
      rw [← matApply_mul]
      exact divTail_A_mem hm2 hw

lemma divHull_step_S {δ : ℤ} (hδ : 0 < δ) {p : ℝ × ℝ} (hp : p ∈ divHull δ) :
    matApply divS p ∈ divHull (1 - δ) := by
  by_cases h1 : δ = 1
  · subst h1
    simp only [divHull, ↓reduceIte] at hp
    have h0' : (1 : ℤ) - 1 = 0 := rfl
    rw [h0']; simp only [divHull, show (0 : ℤ) ≠ 1 by omega, ↓reduceIte]
    exact divS_mem hp
  · simp only [divHull, h1, show δ ≠ 0 by omega, show 1 < δ by omega, ↓reduceIte] at hp
    rcases hp with ⟨w, hw, rfl⟩
    simp only [divHull, show 1 - δ ≠ 1 by omega, show 1 - δ ≠ 0 by omega,
      show ¬ 1 < 1 - δ by omega, ↓reduceIte]
    refine ⟨w, hw, ?_⟩
    rw [← matApply_mul]
    congr 3
    omega

/-! ### Pillar 1, Theorem 1: Exact Complex Return-Cycle Spectral-Radius Upper Bound -/

lemma divstepWord_hull_inv : ∀ (w : List Bool) (δ : ℤ) (p : ℝ × ℝ),
    p ∈ divHull δ →
    matApply (divR ^ w.length • (divstepWord δ w).2) p ∈ divHull (divstepWord δ w).1 := by
  intro w
  induction w with
  | nil =>
    intro δ p hp
    simpa [divstepWord, matApply_one] using hp
  | cons b bs ih =>
    intro δ p hp
    simp only [divstepWord, List.length_cons]
    have h1 : matApply (divR • (divstepBranch δ b).2) p ∈ divHull (divstepBranch δ b).1 := by
      unfold divstepBranch
      cases b
      · simp only [Bool.not_false, ↓reduceIte]
        have hmat : divR • !![(1 : ℝ), 0; 0, 1 / 2] = divE := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [divE]; ring
        rw [hmat]
        exact divHull_step_E hp
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hpos : 0 < δ
        · simp only [hpos, ↓reduceIte]
          have hmat : divR • !![(0 : ℝ), 1; -(1 / 2), 1 / 2] = divS := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [divS] <;> ring
          rw [hmat]
          exact divHull_step_S hpos hp
        · simp only [hpos, ↓reduceIte]
          have hmat : divR • !![(1 : ℝ), 0; 1 / 2, 1 / 2] = divA := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [divA] <;> ring
          rw [hmat]
          exact divHull_step_A (by omega) hp
    have h2 := ih (divstepBranch δ b).1 _ h1
    convert h2 using 1
    rw [← matApply_mul]
    congr 1
    rw [pow_succ, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- Complete proof of Theorem 1 (`divstep_jsr_upper_bound`). -/
theorem divstep_jsr_upper_bound_proof (w : List Bool) (_hw : 0 < w.length)
    (hret : (divstepWord 1 w).1 = 1) (μ : ℂ) (v : Fin 2 → ℂ) (hv : v ≠ 0)
    (heig : ((divstepWord 1 w).2.map Complex.ofReal).mulVec v = μ • v) :
    ‖μ‖ ≤ divstepAlpha ^ w.length := by
  set M := (divstepWord 1 w).2
  set c := divstepAlpha ^ w.length
  have hc : 0 < c := pow_pos divstepAlpha_pos _
  have hinv : ∀ p ∈ divH1, matApply M p ∈ c • divH1 := by
    intro p hp
    have hp' : p ∈ divHull 1 := by simpa [divHull] using hp
    have hw := divstepWord_hull_inv w 1 p hp'
    rw [hret] at hw
    simp only [divHull, ↓reduceIte] at hw
    refine ⟨matApply (divR ^ w.length • M) p, hw, ?_⟩
    dsimp only
    rw [matApply_smul, smul_smul]
    have hmul : c * divR ^ w.length = 1 := by
      dsimp only [c, divR]
      rw [one_div_pow, mul_one_div_cancel (pow_ne_zero _ divstepAlpha_pos.ne')]
    rw [hmul, one_smul]
  set δ0 : ℝ := (1000 * 1667847 : ℝ) / 1233
  have hδ0 : 0 < δ0 := by positivity
  have h10 : (δ0, 0) ∈ divH1 := by
    set lam : ℝ := (407 * 1000 : ℝ) / (400 * 1233)
    have hlam0 : 0 ≤ lam := by positivity
    have hlam1 : 0 ≤ 1 - lam := by dsimp only [lam]; norm_num
    have hcomb := (convex_convexHull ℝ _) divH1_tri_10 divH1_zero_mem hlam0 hlam1 (by ring)
    have heq : (δ0, 0) = lam • ((400 * 1667847 : ℝ) / 407, 0) + (1 - lam) • (0 : ℝ × ℝ) := by
      ext
      · simp only [Prod.smul_fst, Prod.fst_add, Prod.fst_zero, smul_eq_mul, mul_zero, add_zero]
        dsimp only [δ0, lam]; ring
      · simp only [Prod.smul_snd, Prod.snd_add, Prod.snd_zero, smul_eq_mul, mul_zero, add_zero]
    rw [heq]
    exact hcomb
  exact spectral_radius_le_of_invariant_hull
    (convex_convexHull ℝ _) (fun _ hp => divH1_symm hp) divH1_zero_mem hδ0
    (by norm_num : (0 : ℝ) ≤ 2722847) hc h10 divH1_sq_01 (fun _ hp => divH1_coords_bound hp)
    M hinv μ v hv heig

/-! ### Pillar 1, Theorem 2: Exact 14-Cycle Lower Bound (`ESEESASASESASA`) -/

/-- Complete proof of Theorem 2 (`divstep_jsr_lower_bound`). -/
theorem divstep_jsr_lower_bound_proof :
    ∃ (w : List Bool) (v : Fin 2 → ℝ),
      w.length = 14 ∧
      (divstepWord 1 w).1 = 1 ∧
      v ≠ 0 ∧
      (divstepWord 1 w).2.mulVec v = (divstepAlpha ^ 14) • v := by
  let w : List Bool := [false, true, false, false, true, true, true, true, true, false, true, true, true, true]
  let v : Fin 2 → ℝ := ![316, (Real.sqrt 249185 - 95) / 2]
  have hret : (divstepWord 1 w).1 = 1 := by
    simp [w, divstepWord, divstepBranch]
  have hmat : (divstepWord 1 w).2 =
      !![(328 : ℝ) / 16384, (316 : ℝ) / 16384; (190 : ℝ) / 16384, (233 : ℝ) / 16384] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [w, divstepWord, divstepBranch] <;> norm_num
  refine ⟨w, v, rfl, hret, ?_, ?_⟩
  · intro hv
    have := congrFun hv 0
    simp [v] at this
  · rw [hmat, divstepAlpha_pow14]
    have hs : Real.sqrt 249185 ^ 2 = 249185 := Real.sq_sqrt (by norm_num)
    ext i
    fin_cases i
    · simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      nlinarith

/-! ### Pillar 1, Theorems 3 & 4: Universal All-`M` Termination & `secp256k1` / `P-521` Bounds -/

lemma divHull_snd_bound_pos {δ : ℤ} (hpos : 0 < δ) {p : ℝ × ℝ} (hp : p ∈ divHull δ) :
    |p.2| ≤ 1667847 * (2 * divstepAlpha) ^ (1 - δ) := by
  have hdivR_pos := divR_pos
  have hαpos := divstepAlpha_pos
  by_cases h1 : δ = 1
  · subst h1
    simp only [divHull, ↓reduceIte] at hp
    simpa using divH1_snd_bound hp
  · simp only [divHull, h1, show δ ≠ 0 by omega, show 1 < δ by omega, ↓reduceIte] at hp
    rcases hp with ⟨w, hw, rfl⟩
    set m := (δ - 1).toNat
    have hw2 := divH1_snd_bound hw
    have hp2 : (matApply (divE ^ m) w).2 = (divR / 2) ^ m * w.2 := by
      simp [matApply, divE_pow]
    rw [hp2, abs_mul, abs_of_nonneg (pow_nonneg (by linarith) m)]
    have hrel : (divR / 2) ^ m = (2 * divstepAlpha) ^ (1 - δ) := by
      have hm_eq : (1 - δ : ℤ) = -(m : ℤ) := by omega
      rw [hm_eq, zpow_neg, zpow_natCast, ← inv_pow]
      congr 1
      unfold divR
      field_simp [hαpos.ne']
    rw [hrel, mul_comm]
    exact mul_le_mul_of_nonneg_right hw2 (zpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * divstepAlpha) _)

lemma divstep_preserves_invariants {s : ℤ × ℤ × ℤ} (hf : Odd s.2.1) :
    Odd (divstep s).2.1 ∧
    Int.gcd (divstep s).2.1 (divstep s).2.2 = Int.gcd s.2.1 s.2.2 ∧
    (divstep s).1 % 2 = (s.1 + 1) % 2 := by
  rcases s with ⟨δ, f, g⟩
  dsimp only [divstep]
  split_ifs with h1 h2
  · have hgo : Odd g := odd_of_mod_two_ne_zero h1.2
    refine ⟨hgo, ?_, by omega⟩
    rw [int_gcd_div_two_of_odd_left hgo (mod_two_eq_zero_of_odd_sub hf h1.2), int_gcd_sub_left]
  · refine ⟨hf, ?_, by omega⟩
    rw [int_gcd_div_two_of_odd_left hf (mod_two_eq_zero_of_odd_add hf h2), int_gcd_add_left]
  · have hg0 : g % 2 = 0 := by omega
    refine ⟨hf, int_gcd_div_two_of_odd_left hf hg0, by omega⟩

lemma divstep_zero_fixed {δ f : ℤ} : (divstep (δ, f, 0)).2.2 = 0 := by
  simp [divstep]

lemma divstep_iter_invariants (k : ℕ) (δ f g : ℤ) (hf : Odd f) :
    Odd (divstep^[k] (δ, f, g)).2.1 ∧
    Int.gcd (divstep^[k] (δ, f, g)).2.1 (divstep^[k] (δ, f, g)).2.2 = Int.gcd f g ∧
    (divstep^[k] (δ, f, g)).1 % 2 = (δ + k) % 2 := by
  induction k with
  | zero => exact ⟨hf, rfl, by simp⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hs := divstep_preserves_invariants ih.1
    refine ⟨hs.1, hs.2.1.trans ih.2.1, ?_⟩
    rw [hs.2.2]
    omega

lemma divstep_hull_invariant (k : ℕ) (f g : ℤ) (hf : Odd f) (q : ℝ) (hq : 0 < q)
    (hinit : ((1667847 / q) • ((f : ℝ), (g : ℝ))) ∈ divH1) :
    let s := divstep^[k] (1, f, g)
    ((1667847 / (q * divstepAlpha ^ k)) • ((s.2.1 : ℝ), (s.2.2 : ℝ))) ∈ divHull s.1 := by
  have hαpos := divstepAlpha_pos
  induction k with
  | zero => simpa [divHull] using hinit
  | succ k ih =>
    have hinv := divstep_iter_invariants k 1 f g hf
    have hsc : (1667847 / (q * divstepAlpha ^ (k + 1))) =
        divR * (1667847 / (q * divstepAlpha ^ k)) := by
      rw [pow_succ]
      unfold divR
      field_simp [hαpos.ne', hq.ne', pow_ne_zero k hαpos.ne']
    rw [Function.iterate_succ_apply']
    rcases hs : divstep^[k] (1, f, g) with ⟨δ, f', g'⟩
    rw [hs] at ih hinv
    have hof : Odd f' := hinv.1
    dsimp only [divstep]
    split_ifs with h1 h2
    · have hdiv : (((g' - f') / 2 : ℤ) : ℝ) = ((g' : ℝ) - (f' : ℝ)) / 2 := by
        have h2' := mod_two_eq_zero_of_odd_sub hof h1.2
        have : 2 * ((g' - f') / 2) = g' - f' := by omega
        have : (2 : ℝ) * (((g' - f') / 2 : ℤ) : ℝ) = (g' : ℝ) - (f' : ℝ) := by exact_mod_cast this
        linarith
      have hS := divHull_step_S h1.1 ih
      convert hS using 1
      ext
      · simp [matApply, divS, hsc]; ring
      · simp [matApply, divS, hsc, hdiv]; ring
    · have hδle : δ ≤ 0 := by omega
      have hdiv : (((g' + f') / 2 : ℤ) : ℝ) = ((g' : ℝ) + (f' : ℝ)) / 2 := by
        have h2' := mod_two_eq_zero_of_odd_add hof h2
        have : 2 * ((g' + f') / 2) = g' + f' := by omega
        have : (2 : ℝ) * (((g' + f') / 2 : ℤ) : ℝ) = (g' : ℝ) + (f' : ℝ) := by exact_mod_cast this
        linarith
      have hA := divHull_step_A hδle ih
      convert hA using 1
      ext
      · simp [matApply, divA, hsc]; ring
      · simp [matApply, divA, hsc, hdiv]; ring
    · have hg0 : g' % 2 = 0 := by omega
      have hdiv : ((g' / 2 : ℤ) : ℝ) = (g' : ℝ) / 2 := by
        have : 2 * (g' / 2) = g' := by omega
        have : (2 : ℝ) * ((g' / 2 : ℤ) : ℝ) = (g' : ℝ) := by exact_mod_cast this
        linarith
      have hE := divHull_step_E ih
      convert hE using 1
      ext
      · simp [matApply, divE, hsc]; ring
      · simp [matApply, divE, hsc, hdiv]; ring

lemma divstepAlpha_gt_bound : (10 / 13 : ℝ) < divstepAlpha := by
  have hhi := divR_interval_one.2
  have h13 : divR < (13 / 10 : ℝ) := lt_of_le_of_lt hhi (by norm_num)
  have hinv : divstepAlpha = 1 / divR := by unfold divR; field_simp [divstepAlpha_pos.ne']
  rw [hinv, lt_div_iff₀ divR_pos]
  linarith

/-- Integer-`δ` termination invariant for standard `divsteps`. -/
lemma divstep_term_invariant (k : ℕ) (f g : ℤ) (hf : Odd f) (q : ℝ) (hq : 0 < q)
    (hinit : ((1667847 / q) • ((f : ℝ), (g : ℝ))) ∈ divH1) :
    let s := divstep^[k] (1, f, g)
    s.2.2 = 0 ∨
      (if 1 ≤ s.1 then 1 ≤ q * divstepAlpha ^ k * (2 * divstepAlpha) ^ (1 - s.1)
       else if s.1 = 0 then 1 ≤ ((1972689 : ℝ) / 1667847) * q * divstepAlpha ^ k
       else 1 ≤ q * divstepAlpha ^ k * (2 * divstepAlpha) ^ (s.1 + 1)) := by
  have hαpos := divstepAlpha_pos
  have h2α_gt1 : (1 : ℝ) < 2 * divstepAlpha := by linarith [divstepAlpha_gt_bound]
  have h2α2_ge1 : (1 : ℝ) ≤ 2 * divstepAlpha ^ 2 := by
    have := divstepAlpha_gt_bound
    nlinarith
  have h2αpos : (0 : ℝ) < 2 * divstepAlpha := by linarith
  induction k with
  | zero =>
    by_cases hg0 : g = 0
    · exact Or.inl hg0
    · right
      simp only [Function.iterate_zero, id_eq, le_refl, ↓reduceIte, pow_zero, mul_one, sub_self,
        zpow_zero]
      have hbd := divH1_snd_bound hinit
      have hg1 : (1 : ℝ) ≤ |(g : ℝ)| := by
        have : (1 : ℤ) ≤ |g| := Int.one_le_abs hg0
        exact_mod_cast this
      simp only [Prod.smul_snd, smul_eq_mul, abs_mul,
        abs_of_pos (div_pos (by norm_num : (0 : ℝ) < 1667847) hq)] at hbd
      have hle : 1667847 / q ≤ 1667847 := le_trans (le_mul_of_one_le_right (by positivity) hg1) hbd
      rw [div_le_iff₀ hq] at hle
      linarith
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases hs : divstep^[k] (1, f, g) with ⟨δ, f', g'⟩
    rw [hs] at ih
    rcases ih with hgz | hprev
    · left
      subst hgz
      exact divstep_zero_fixed
    · by_cases hgz' : (divstep (δ, f', g')).2.2 = 0
      · exact Or.inl hgz'
      · right
        have hg1 : (1 : ℝ) ≤ |((divstep (δ, f', g')).2.2 : ℝ)| := by
          have : (1 : ℤ) ≤ |(divstep (δ, f', g')).2.2| := Int.one_le_abs hgz'
          exact_mod_cast this
        have hhull := divstep_hull_invariant (k + 1) f g hf q hq hinit
        rw [Function.iterate_succ_apply', hs] at hhull
        by_cases hge1 : 1 ≤ (divstep (δ, f', g')).1
        · simp only [hge1, ↓reduceIte]
          have hbd := divHull_snd_bound_pos (by omega : 0 < (divstep (δ, f', g')).1) hhull
          have hsc_pos : 0 < 1667847 / (q * divstepAlpha ^ (k + 1)) := by positivity
          simp only [Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_pos hsc_pos] at hbd
          have hle : 1667847 / (q * divstepAlpha ^ (k + 1)) ≤
              1667847 * (2 * divstepAlpha) ^ (1 - (divstep (δ, f', g')).1) := le_trans (by nlinarith) hbd
          rw [div_le_iff₀ (by positivity)] at hle
          nlinarith
        · by_cases h0 : (divstep (δ, f', g')).1 = 0
          · simp only [hge1, ↓reduceIte]
            simp only [h0, ↓reduceIte]
            dsimp only at hhull
            rw [h0] at hhull
            simp only [divHull, show (0 : ℤ) ≠ 1 by omega, ↓reduceIte] at hhull
            have hbd := divH0_snd_bound hhull
            have hsc_pos : 0 < 1667847 / (q * divstepAlpha ^ (k + 1)) := by positivity
            simp only [Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_pos hsc_pos] at hbd
            have hle : 1667847 / (q * divstepAlpha ^ (k + 1)) ≤ 1972689 := le_trans (by nlinarith) hbd
            rw [div_le_iff₀ (by positivity)] at hle
            have h1 : (1667847 : ℝ) ≤ 1667847 * (((1972689 : ℝ) / 1667847) * q * divstepAlpha ^ (k + 1)) := by
              linarith
            linarith
          · simp only [hge1, h0, ↓reduceIte]
            have hneg' : (divstep (δ, f', g')).1 ≤ -1 := by omega
            have hcases : (1 ≤ δ ∧ (divstep (δ, f', g')).1 = 1 - δ) ∨
                          (δ ≤ -2 ∧ (divstep (δ, f', g')).1 = δ + 1) := by
              dsimp only [divstep] at hneg' ⊢
              split_ifs at hneg' ⊢ <;> omega
            rcases hcases with ⟨hs1, hdeq⟩ | ⟨hsm2, hdeq⟩
            · simp only [hs1, ↓reduceIte] at hprev
              have hexp :
                  q * divstepAlpha ^ (k + 1) * (2 * divstepAlpha) ^ ((divstep (δ, f', g')).1 + 1) =
                  (2 * divstepAlpha ^ 2) * (q * divstepAlpha ^ k * (2 * divstepAlpha) ^ (1 - δ)) := by
                rw [hdeq, pow_succ, zpow_add₀ h2αpos.ne', zpow_one]; ring
              rw [hexp]
              nlinarith
            · have hn1 : ¬ 1 ≤ δ := by omega
              have hn0 : δ ≠ 0 := by omega
              simp only [hn1, hn0, ↓reduceIte] at hprev
              have hexp :
                  q * divstepAlpha ^ (k + 1) * (2 * divstepAlpha) ^ ((divstep (δ, f', g')).1 + 1) =
                  (2 * divstepAlpha ^ 2) * (q * divstepAlpha ^ k * (2 * divstepAlpha) ^ (δ + 1)) := by
                rw [hdeq, pow_succ, zpow_add₀ h2αpos.ne', zpow_one]; ring
              rw [hexp]
              nlinarith

/-- Complete proof of Theorem 3 (`divstep_universal_termination`). -/
theorem divstep_universal_termination_proof (M : ℕ) (hM : 1 ≤ M) (f g : ℤ)
    (hf : Odd f) (hg0 : 0 ≤ g) (hgf : g ≤ f) (hfM : f ≤ M) (k : ℕ)
    (hk : (1204 / 1000 : ℝ) * (M : ℝ) * divstepAlpha ^ k < 1 ∨
      (Even k ∧ (1018 / 1000 : ℝ) * (M : ℝ) * divstepAlpha ^ k < 1)) :
    let res := divstep^[k] (1, f, g)
    res.2.2 = 0 ∧ res.2.1.natAbs = Int.gcd f g := by
  set q : ℝ := (407 / 400 : ℝ) * (M : ℝ)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hq : 0 < q := by positivity
  have hinit : ((1667847 / q) • ((f : ℝ), (g : ℝ))) ∈ divH1 := by
    have hconv := convex_convexHull ℝ (evalPt '' {p | p ∈ divH1Verts})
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
        (a / (a + b)) • ((400 * 1667847 : ℝ) / 407, 0) +
        (b / (a + b)) • ((400 * 1667847 : ℝ) / 407, (400 * 1667847 : ℝ) / 407))) ∈ divH1 := by
      refine hconv divH1_zero_mem ?_ hc0 (by linarith) (by ring)
      split_ifs with hz
      · exact divH1_zero_mem
      · have habp : 0 < a + b := lt_of_le_of_ne (by linarith) (Ne.symm hz)
        exact hconv divH1_tri_10 divH1_tri_11 (div_nonneg ha0 habp.le)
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
        have hlin : (a + b) * (a / (a + b) * ((400 * 1667847 : ℝ) / 407) +
            b / (a + b) * ((400 * 1667847 : ℝ) / 407)) = (a + b) * ((400 * 1667847 : ℝ) / 407) := by
          field_simp [hz]
        rw [hlin]
        dsimp only [q, a, b]
        push_cast
        field_simp [hMne]
        ring
      · simp only [Prod.smul_snd, Prod.snd_add, Prod.snd_zero, smul_eq_mul, mul_zero, zero_add]
        have hlin : (a + b) * (b / (a + b) * ((400 * 1667847 : ℝ) / 407)) =
            b * ((400 * 1667847 : ℝ) / 407) := by
          field_simp [hz]
        rw [hlin]
        dsimp only [q, b]
        field_simp [hMne]
  have hterm := divstep_term_invariant k f g hf q hq hinit
  have hinv := divstep_iter_invariants k 1 f g hf
  have h2α_ge1 : (1 : ℝ) ≤ 2 * divstepAlpha := by linarith [divstepAlpha_gt_bound]
  have hαk_pos : 0 < divstepAlpha ^ k := pow_pos divstepAlpha_pos k
  have hgz : (divstep^[k] (1, f, g)).2.2 = 0 := by
    rcases hterm with hgz | hcond
    · exact hgz
    · exfalso
      -- Note: `q * α^k < 1` in BOTH branches of `hk`!
      have hqα_lt1 : q * divstepAlpha ^ k < 1 := by
        rcases hk with hgen | ⟨_, hev⟩
        · have hle : q ≤ (1204 / 1000 : ℝ) * (M : ℝ) := by dsimp only [q]; linarith
          nlinarith
        · have hle : q ≤ (1018 / 1000 : ℝ) * (M : ℝ) := by dsimp only [q]; linarith
          nlinarith
      by_cases hge1 : 1 ≤ (divstep^[k] (1, f, g)).1
      · simp only [hge1, ↓reduceIte] at hcond
        have hpow_le : (2 * divstepAlpha) ^ (1 - (divstep^[k] (1, f, g)).1) ≤ 1 :=
          zpow_le_one_of_nonpos₀ h2α_ge1 (by omega)
        nlinarith [mul_pos hq hαk_pos]
      · by_cases h0 : (divstep^[k] (1, f, g)).1 = 0
        · simp only [hge1, ↓reduceIte] at hcond
          simp only [h0, ↓reduceIte] at hcond
          rcases hk with hgen | ⟨hevk, _⟩
          · have hprod : ((1972689 : ℝ) / 1667847) * q ≤ (1204 / 1000 : ℝ) * (M : ℝ) := by
              dsimp only [q]
              have hc : ((1972689 : ℝ) / 1667847) * (407 / 400 : ℝ) ≤ (1204 / 1000 : ℝ) := by norm_num
              have := mul_le_mul_of_nonneg_right hc hMpos.le
              linarith
            nlinarith
          · -- Parity contradiction: `Even k` implies `δ_k % 2 = 1`, contradicting `δ_k = 0`!
            have hpar := hinv.2.2
            rw [h0] at hpar
            rcases hevk with ⟨m, hm⟩
            omega
        · simp only [hge1, h0, ↓reduceIte] at hcond
          have hpow_le : (2 * divstepAlpha) ^ ((divstep^[k] (1, f, g)).1 + 1) ≤ 1 :=
            zpow_le_one_of_nonpos₀ h2α_ge1 (by omega)
          nlinarith [mul_pos hq hαk_pos]
  refine ⟨hgz, ?_⟩
  have hgcd := hinv.2.1
  rw [hgz, Int.gcd_zero_right] at hgcd
  exact hgcd

/-- Complete proof of Theorem 4 (`divstep_secp256k1_and_p521`). -/
theorem divstep_secp256k1_and_p521_proof :
    (∀ f g : ℤ, Odd f → 0 ≤ g → g ≤ f → f ≤ 2 ^ 256 →
      let res := divstep^[725] (1, f, g)
      res.2.2 = 0 ∧ res.2.1.natAbs = Int.gcd f g) ∧
    (∀ f g : ℤ, Odd f → 0 ≤ g → g ≤ f → f ≤ 2 ^ 521 →
      let res := divstep^[1474] (1, f, g)
      res.2.2 = 0 ∧ res.2.1.natAbs = Int.gcd f g) := by
  have hr_lo : (10467 / 8192 : ℝ) < divR :=
    lt_of_lt_of_le (by norm_num) divR_interval_one.1
  have hr17 : (1007 / 1000 : ℝ) * (2 : ℝ) ^ 6 < (10467 / 8192 : ℝ) ^ 17 := by norm_num
  have hbern21 : (1147 / 1000 : ℝ) ≤ (1007 / 1000 : ℝ) ^ 21 := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ (7 / 1000 : ℝ) by norm_num) 21
    norm_num at this ⊢
  have hα_mul : ∀ (C : ℝ) (k : ℕ), (0 : ℝ) < C → C < divR ^ k → C * divstepAlpha ^ k < 1 := by
    intro C k _ hC
    have hmul := mul_lt_mul_of_pos_right hC (pow_pos divstepAlpha_pos k)
    have h1 : divR ^ k * divstepAlpha ^ k = 1 := by
      rw [← mul_pow]; unfold divR; rw [one_div_mul_cancel divstepAlpha_pos.ne', one_pow]
    rwa [h1] at hmul
  constructor
  · -- 256-bit `secp256k1`: `725 = 42 * 17 + 11` steps.
    intro f g hf hg0 hgf hf256
    refine divstep_universal_termination_proof (2 ^ 256) (by norm_num) f g hf hg0 hgf
      (by exact_mod_cast hf256) 725 (Or.inl ?_)
    have hcast : ((2 ^ 256 : ℕ) : ℝ) = (2 : ℝ) ^ 256 := by rw [Nat.cast_pow, Nat.cast_ofNat]
    rw [hcast]
    refine hα_mul _ 725 (by positivity) ?_
    have h42 : (1007 / 1000 : ℝ) ^ 42 * (2 : ℝ) ^ 252 < (10467 / 8192 : ℝ) ^ 714 := by
      have := pow_lt_pow_left₀ hr17 (by positivity) (by norm_num : 42 ≠ 0)
      rw [mul_pow, ← pow_mul, ← pow_mul] at this
      simpa using this
    have h42b : (1147 / 1000 : ℝ) ^ 2 ≤ (1007 / 1000 : ℝ) ^ 42 := by
      have := pow_le_pow_left₀ (by norm_num) hbern21 2
      rw [← pow_mul] at this
      simpa using this
    have h42' : (1147 / 1000 : ℝ) ^ 2 * (2 : ℝ) ^ 252 < (10467 / 8192 : ℝ) ^ 714 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right h42b (by positivity)) h42
    have h11 : (1204 / 1000 : ℝ) * (2 : ℝ) ^ 4 < (1147 / 1000 : ℝ) ^ 2 * (10467 / 8192 : ℝ) ^ 11 := by
      norm_num
    have hpow725 : (10467 / 8192 : ℝ) ^ 725 < divR ^ 725 :=
      pow_lt_pow_left₀ hr_lo (by positivity) (by norm_num)
    calc (1204 / 1000 : ℝ) * (2 : ℝ) ^ 256
        = ((1204 / 1000 : ℝ) * (2 : ℝ) ^ 4) * (2 : ℝ) ^ 252 := by
          rw [show (256 : ℕ) = 4 + 252 by norm_num, pow_add]; set A := (2 : ℝ) ^ 252; ring
      _ < ((1147 / 1000 : ℝ) ^ 2 * (10467 / 8192 : ℝ) ^ 11) * (2 : ℝ) ^ 252 :=
          mul_lt_mul_of_pos_right h11 (by positivity)
      _ = ((1147 / 1000 : ℝ) ^ 2 * (2 : ℝ) ^ 252) * (10467 / 8192 : ℝ) ^ 11 := by
          set A := (2 : ℝ) ^ 252; ring
      _ < (10467 / 8192 : ℝ) ^ 714 * (10467 / 8192 : ℝ) ^ 11 :=
          mul_lt_mul_of_pos_right h42' (by positivity)
      _ = (10467 / 8192 : ℝ) ^ 725 := by rw [← pow_add]
      _ < divR ^ 725 := hpow725
  · -- 521-bit `P-521`: `1474 = 86 * 17 + 12` (even!) steps.
    intro f g hf hg0 hgf hf521
    have hwrap : ∀ n : ℕ, f ≤ (2 : ℤ) ^ n →
        (1018 / 1000 : ℝ) * (2 : ℝ) ^ n * divstepAlpha ^ 1474 < 1 →
        let res := divstep^[1474] (1, f, g)
        res.2.2 = 0 ∧ res.2.1.natAbs = Int.gcd f g := by
      intro n hfn hkn
      exact divstep_universal_termination_proof (2 ^ n) (Nat.one_le_pow n 2 (by norm_num)) f g hf hg0 hgf
        (by exact_mod_cast hfn) 1474 (Or.inr ⟨⟨737, rfl⟩, by simpa [Nat.cast_pow] using hkn⟩)
    refine hwrap 521 hf521 ?_
    refine hα_mul _ 1474 (mul_pos (by norm_num) (pow_pos (by norm_num) 521)) ?_
    have h86 : (1007 / 1000 : ℝ) ^ 86 * (2 : ℝ) ^ 516 < (10467 / 8192 : ℝ) ^ 1462 := by
      have := pow_lt_pow_left₀ hr17 (by positivity) (by norm_num : 86 ≠ 0)
      rw [mul_pow, ← pow_mul, ← pow_mul] at this
      simpa using this
    have h86b : (1147 / 1000 : ℝ) ^ 4 * (1007 / 1000 : ℝ) ^ 2 ≤ (1007 / 1000 : ℝ) ^ 86 := by
      have h84 := pow_le_pow_left₀ (by norm_num) hbern21 4
      rw [← pow_mul] at h84
      have hmul := mul_le_mul_of_nonneg_right h84 (show (0 : ℝ) ≤ (1007 / 1000 : ℝ) ^ 2 by positivity)
      rw [← pow_add] at hmul
      simpa using hmul
    have h86' : ((1147 / 1000 : ℝ) ^ 4 * (1007 / 1000 : ℝ) ^ 2) * (2 : ℝ) ^ 516 <
        (10467 / 8192 : ℝ) ^ 1462 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right h86b (by positivity)) h86
    have h12 : (1018 / 1000 : ℝ) * (2 : ℝ) ^ 5 <
        ((1147 / 1000 : ℝ) ^ 4 * (1007 / 1000 : ℝ) ^ 2) * (10467 / 8192 : ℝ) ^ 12 := by
      norm_num
    have hpow1474 : (10467 / 8192 : ℝ) ^ 1474 < divR ^ 1474 :=
      pow_lt_pow_left₀ hr_lo (by positivity) (by norm_num)
    calc (1018 / 1000 : ℝ) * (2 : ℝ) ^ 521
        = ((1018 / 1000 : ℝ) * (2 : ℝ) ^ 5) * (2 : ℝ) ^ 516 := by
          rw [show (521 : ℕ) = 5 + 516 by norm_num, pow_add]; generalize (2 : ℝ) ^ 516 = A; ring
      _ < (((1147 / 1000 : ℝ) ^ 4 * (1007 / 1000 : ℝ) ^ 2) * (10467 / 8192 : ℝ) ^ 12) * (2 : ℝ) ^ 516 :=
          mul_lt_mul_of_pos_right h12 (by positivity)
      _ = (((1147 / 1000 : ℝ) ^ 4 * (1007 / 1000 : ℝ) ^ 2) * (2 : ℝ) ^ 516) * (10467 / 8192 : ℝ) ^ 12 := by
          generalize (2 : ℝ) ^ 516 = A; ring
      _ < (10467 / 8192 : ℝ) ^ 1462 * (10467 / 8192 : ℝ) ^ 12 :=
          mul_lt_mul_of_pos_right h86' (by positivity)
      _ = (10467 / 8192 : ℝ) ^ 1474 := by rw [← pow_add]
      _ < divR ^ 1474 := hpow1474

end SafeGCD
