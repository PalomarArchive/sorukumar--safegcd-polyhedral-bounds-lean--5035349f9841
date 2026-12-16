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
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Shared 2D Polyhedral Convex-Hull, Spectral-Radius, and Integer GCD Utilities

Provides the common geometric and arithmetic infrastructure used across all four pillars:
- `det2` and the 2D Cramer convex-hull membership lemma (`mem_convexHull_of_cramer`).
- Linear-map invariance on centrally symmetric finite hulls (`image_convexHull_subset_of_symm`).
- Elementary complex spectral-radius bound (`spectral_radius_le_of_invariant_hull`) derived directly
  from an invariant bounded centrally symmetric convex body containing a neighborhood of the origin.
- Elementary `Int.gcd` invariance lemmas under halving and odd linear combinations.
-/

@[expose] public section

open scoped Pointwise

namespace SafeGCD

/-- Two-dimensional determinant `a₁ b₂ - a₂ b₁` on `ℝ × ℝ`. -/
def det2 (a b : ℝ × ℝ) : ℝ :=
  a.1 * b.2 - a.2 * b.1

/-- Apply a `2 × 2` real matrix to a point in `ℝ × ℝ`. -/
def matApply (M : Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (M 0 0 * p.1 + M 0 1 * p.2, M 1 0 * p.1 + M 1 1 * p.2)

/-- `matApply` packaged as an `ℝ`-linear map `ℝ × ℝ →ₗ[ℝ] ℝ × ℝ`. -/
def matLinearMap (M : Matrix (Fin 2) (Fin 2) ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun := matApply M
  map_add' p q := by
    ext <;> simp [matApply] <;> ring
  map_smul' c p := by
    ext <;> simp [matApply] <;> ring

lemma matApply_one (p : ℝ × ℝ) : matApply 1 p = p := by
  ext <;> simp [matApply]

lemma matApply_mul (M N : Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ × ℝ) :
    matApply (M * N) p = matApply M (matApply N p) := by
  ext <;> simp [matApply, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma matApply_smul (c : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ × ℝ) :
    matApply (c • M) p = c • matApply M p := by
  ext <;> simp [matApply] <;> ring

lemma matApply_neg (M : Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ × ℝ) :
    matApply M (-p) = -matApply M p :=
  (matLinearMap M).map_neg p

/-- Two-dimensional Cramer's rule: if `0, a, b ∈ convexHull ℝ S` with `det2 a b > 0` and
`det2 q b ≥ 0`, `det2 a q ≥ 0`, `det2 q b + det2 a q ≤ det2 a b`, then `q ∈ convexHull ℝ S`. -/
lemma mem_convexHull_of_cramer {S : Set (ℝ × ℝ)} {a b q : ℝ × ℝ}
    (h0 : (0 : ℝ × ℝ) ∈ convexHull ℝ S)
    (ha : a ∈ convexHull ℝ S) (hb : b ∈ convexHull ℝ S)
    (hD : 0 < det2 a b)
    (hd1 : 0 ≤ det2 q b) (hd2 : 0 ≤ det2 a q)
    (hsum : det2 q b + det2 a q ≤ det2 a b) :
    q ∈ convexHull ℝ S := by
  set D := det2 a b
  set t1 := det2 q b / D
  set t2 := det2 a q / D
  set t0 := 1 - t1 - t2
  have ht1 : 0 ≤ t1 := div_nonneg hd1 hD.le
  have ht2 : 0 ≤ t2 := div_nonneg hd2 hD.le
  have ht12 : t1 + t2 ≤ 1 := by
    rw [← add_div, div_le_one hD]
    exact hsum
  have ht0 : 0 ≤ t0 := by linarith
  have hconv : Convex ℝ (convexHull ℝ S) := convex_convexHull ℝ S
  have h1 : (t1 + t2) • (0 : ℝ × ℝ) + t0 • (0 : ℝ × ℝ) = 0 := by simp
  by_cases h12 : t1 + t2 = 0
  · have ht1z : t1 = 0 := by linarith
    have ht2z : t2 = 0 := by linarith
    have hd1z : det2 q b = 0 := (div_eq_zero_iff.mp ht1z).resolve_right hD.ne'
    have hd2z : det2 a q = 0 := (div_eq_zero_iff.mp ht2z).resolve_right hD.ne'
    have hq0 : q = (0 : ℝ × ℝ) := by
      have h1' : q.1 * D = 0 := by
        have : q.1 * det2 a b = a.1 * det2 q b + b.1 * det2 a q := by simp [det2]; ring
        rw [this, hd1z, hd2z]; ring
      have h2' : q.2 * D = 0 := by
        have : q.2 * det2 a b = a.2 * det2 q b + b.2 * det2 a q := by simp [det2]; ring
        rw [this, hd1z, hd2z]; ring
      ext
      · exact (mul_eq_zero.mp h1').resolve_right hD.ne'
      · exact (mul_eq_zero.mp h2').resolve_right hD.ne'
    rwa [hq0]
  · have h12pos : 0 < t1 + t2 := lt_of_le_of_ne (by linarith) (Ne.symm h12)
    have hcomb1 : (t1 / (t1 + t2)) • a + (t2 / (t1 + t2)) • b ∈ convexHull ℝ S :=
      hconv ha hb (div_nonneg ht1 h12pos.le) (div_nonneg ht2 h12pos.le)
        (by rw [← add_div, div_self h12pos.ne'])
    have hcomb2 : t0 • (0 : ℝ × ℝ) + (t1 + t2) • ((t1 / (t1 + t2)) • a + (t2 / (t1 + t2)) • b) ∈
        convexHull ℝ S :=
      hconv h0 hcomb1 ht0 h12pos.le (by ring)
    have heq : t0 • (0 : ℝ × ℝ) + (t1 + t2) • ((t1 / (t1 + t2)) • a + (t2 / (t1 + t2)) • b) = q := by
      have hDne : a.1 * b.2 - a.2 * b.1 ≠ 0 := hD.ne'
      have h12ne : t1 + t2 ≠ 0 := h12pos.ne'
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_zero, smul_eq_mul, mul_zero, zero_add]
        have : (t1 + t2) * (t1 / (t1 + t2) * a.1 + t2 / (t1 + t2) * b.1) = t1 * a.1 + t2 * b.1 := by
          field_simp [h12ne]
        rw [this]
        dsimp only [t1, t2, D, det2]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hDne]
        ring
      · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_zero, smul_eq_mul, mul_zero, zero_add]
        have : (t1 + t2) * (t1 / (t1 + t2) * a.2 + t2 / (t1 + t2) * b.2) = t1 * a.2 + t2 * b.2 := by
          field_simp [h12ne]
        rw [this]
        dsimp only [t1, t2, D, det2]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hDne]
        ring
    rwa [heq] at hcomb2

/-- Scaling `c • p` lies in `c • H` when `p ∈ H`. -/
lemma smul_mem_smul_set_of_mem {H : Set (ℝ × ℝ)} {p : ℝ × ℝ} (c : ℝ) (hp : p ∈ H) :
    c • p ∈ c • H :=
  ⟨p, hp, rfl⟩

/-- If `S` is nonempty and centrally symmetric (`∀ v ∈ S, -v ∈ S`), then `0 ∈ convexHull ℝ S`. -/
lemma zero_mem_convexHull_of_symm {S : Set (ℝ × ℝ)} {v : ℝ × ℝ}
    (hv : v ∈ S) (hneg : -v ∈ S) : (0 : ℝ × ℝ) ∈ convexHull ℝ S := by
  have h1 : v ∈ convexHull ℝ S := subset_convexHull ℝ S hv
  have h2 : -v ∈ convexHull ℝ S := subset_convexHull ℝ S hneg
  have h3 := (convex_convexHull ℝ S) h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  convert h3 using 1
  ext <;> simp

/-- If `S` is centrally symmetric, so is `convexHull ℝ S`. -/
lemma neg_mem_convexHull_of_symm {S : Set (ℝ × ℝ)} (hsym : ∀ v ∈ S, -v ∈ S)
    {p : ℝ × ℝ} (hp : p ∈ convexHull ℝ S) : -p ∈ convexHull ℝ S := by
  have hsub : (LinearMap.id (R := ℝ) (M := ℝ × ℝ) |> fun f => -f) '' S ⊆ convexHull ℝ S := by
    rintro _ ⟨v, hv, rfl⟩
    exact subset_convexHull ℝ S (hsym v hv)
  have himg := (LinearMap.image_convexHull (-LinearMap.id (R := ℝ) (M := ℝ × ℝ)) S).symm
  have hmem : (-LinearMap.id (R := ℝ) (M := ℝ × ℝ)) p ∈
      (-LinearMap.id (R := ℝ) (M := ℝ × ℝ)) '' convexHull ℝ S := ⟨p, hp, rfl⟩
  rw [← himg] at hmem
  exact convexHull_min hsub (convex_convexHull ℝ S) hmem

/-- Linear-map inclusion on convex hulls: it suffices to check all generators. -/
lemma matApply_mem_convexHull_of_verts {S T : Set (ℝ × ℝ)} (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hverts : ∀ v ∈ S, matApply M v ∈ convexHull ℝ T)
    {p : ℝ × ℝ} (hp : p ∈ convexHull ℝ S) :
    matApply M p ∈ convexHull ℝ T := by
  have himg := (LinearMap.image_convexHull (matLinearMap M) S).symm
  have hmem : matLinearMap M p ∈ matLinearMap M '' convexHull ℝ S := ⟨p, hp, rfl⟩
  rw [← himg] at hmem
  refine convexHull_min ?_ (convex_convexHull ℝ T) hmem
  rintro _ ⟨v, hv, rfl⟩
  exact hverts v hv

/-- Coordinate bound on a convex hull from a coordinate bound on its generators. -/
lemma abs_snd_le_of_mem_convexHull {S : Set (ℝ × ℝ)} {B : ℝ}
    (hB : ∀ v ∈ S, |v.2| ≤ B) {p : ℝ × ℝ} (hp : p ∈ convexHull ℝ S) :
    |p.2| ≤ B := by
  have hconv : Convex ℝ {q : ℝ × ℝ | |q.2| ≤ B} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    calc |(a • x + b • y).2| = |a * x.2 + b * y.2| := rfl
      _ ≤ |a * x.2| + |b * y.2| := abs_add_le _ _
      _ = a * |x.2| + b * |y.2| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * B + b * B := by nlinarith
      _ = B := by rw [← add_mul, hab, one_mul]
  exact convexHull_min hB hconv hp

/-- Both-coordinate bound on a convex hull from a bound on its generators. -/
lemma abs_coords_le_of_mem_convexHull {S : Set (ℝ × ℝ)} {B : ℝ}
    (hB : ∀ v ∈ S, |v.1| ≤ B ∧ |v.2| ≤ B) {p : ℝ × ℝ} (hp : p ∈ convexHull ℝ S) :
    |p.1| ≤ B ∧ |p.2| ≤ B := by
  have hconv : Convex ℝ {q : ℝ × ℝ | |q.1| ≤ B ∧ |q.2| ≤ B} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    constructor
    · calc |(a • x + b • y).1| = |a * x.1 + b * y.1| := rfl
        _ ≤ |a * x.1| + |b * y.1| := abs_add_le _ _
        _ = a * |x.1| + b * |y.1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * B + b * B := by nlinarith
        _ = B := by rw [← add_mul, hab, one_mul]
    · calc |(a • x + b • y).2| = |a * x.2 + b * y.2| := rfl
        _ ≤ |a * x.2| + |b * y.2| := abs_add_le _ _
        _ = a * |x.2| + b * |y.2| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * B + b * B := by nlinarith
        _ = B := by rw [← add_mul, hab, one_mul]
  exact convexHull_min hB hconv hp

/-- Any matrix `M` mapping a bounded centrally symmetric convex set `H` containing `(δ, 0)` and
`(0, δ)` (`δ > 0`) into `c • H` (`c > 0`) has all complex eigenvalues bounded in modulus by `c`. -/
lemma spectral_radius_le_of_invariant_hull {H : Set (ℝ × ℝ)} {δ R c : ℝ}
    (hconv : Convex ℝ H) (hsym : ∀ p ∈ H, -p ∈ H) (h0 : (0 : ℝ × ℝ) ∈ H)
    (hδ : 0 < δ) (_hR : 0 ≤ R) (hc : 0 < c)
    (h10 : (δ, 0) ∈ H) (h01 : (0, δ) ∈ H)
    (hbound : ∀ p ∈ H, |p.1| ≤ R ∧ |p.2| ≤ R)
    (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hinv : ∀ p ∈ H, matApply M p ∈ c • H)
    (μ : ℂ) (v : Fin 2 → ℂ) (hv : v ≠ 0)
    (heig : (M.map Complex.ofReal).mulVec v = μ • v) :
    ‖μ‖ ≤ c := by
  -- Step 1: `M^m` maps `H` into `(c^m) • H`.
  have hpow_inv : ∀ m : ℕ, ∀ p ∈ H, matApply (M ^ m) p ∈ (c ^ m) • H := by
    intro m
    induction m with
    | zero =>
      intro p hp
      rw [pow_zero, pow_zero, matApply_one, one_smul]
      exact hp
    | succ m ih =>
      intro p hp
      rw [pow_succ', pow_succ', matApply_mul]
      rcases ih p hp with ⟨q, hq, hqeq⟩
      rw [← hqeq, show matApply M ((c ^ m) • q) = (c ^ m) • matApply M q from
        (matLinearMap M).map_smul (c ^ m) q]
      rcases hinv q hq with ⟨w, hw, hweq⟩
      rw [← hweq, smul_smul, mul_comm (c ^ m) c]
      exact ⟨w, hw, rfl⟩
  -- Step 2: Every `x ∈ ℝ × ℝ` scales into `H` via `t = δ / (|x.1| + |x.2| + 1)`.
  have hnorm_bound : ∀ m : ℕ, ∀ x : ℝ × ℝ,
      |(matApply (M ^ m) x).1| + |(matApply (M ^ m) x).2| ≤
        (2 * R / δ) * c ^ m * (|x.1| + |x.2| + 1) := by
    intro m x
    set Sx := |x.1| + |x.2| + 1
    have hSx : 0 < Sx := by positivity
    set s1 := x.1 / Sx
    set s2 := x.2 / Sx
    have hs_sum : |s1| + |s2| ≤ 1 := by
      rw [abs_div, abs_div, abs_of_pos hSx, ← add_div, div_le_one hSx]
      linarith
    have hmem_ax : ∀ t : ℝ, |t| ≤ 1 → (t * δ, 0) ∈ H := by
      intro t ht
      have hpos : (δ, 0) ∈ H := h10
      have hneg : (-δ, 0) ∈ H := by simpa using hsym (δ, 0) h10
      have := hconv hpos hneg (show 0 ≤ (1 + t) / 2 by linarith [(abs_le.mp ht).1])
        (show 0 ≤ (1 - t) / 2 by linarith [(abs_le.mp ht).2]) (by ring)
      convert this using 1
      ext
      · simp; ring
      · simp
    have hmem_ay : ∀ t : ℝ, |t| ≤ 1 → (0, t * δ) ∈ H := by
      intro t ht
      have hpos : (0, δ) ∈ H := h01
      have hneg : (0, -δ) ∈ H := by simpa using hsym (0, δ) h01
      have := hconv hpos hneg (show 0 ≤ (1 + t) / 2 by linarith [(abs_le.mp ht).1])
        (show 0 ≤ (1 - t) / 2 by linarith [(abs_le.mp ht).2]) (by ring)
      convert this using 1
      ext
      · simp
      · simp; ring
    have hscaled : (δ / Sx) • x ∈ H := by
      have hx1 : (0 : ℝ) = |s1| + |s2| ∨ (0 : ℝ) < |s1| + |s2| := eq_or_lt_of_le (by positivity)
      rcases hx1 with hz | hpos
      · have hs1z : s1 = 0 := by
          have : |s1| ≤ 0 := by linarith [abs_nonneg s2]
          exact abs_eq_zero.mp (le_antisymm this (abs_nonneg s1))
        have hs2z : s2 = 0 := by
          have : |s2| ≤ 0 := by linarith [abs_nonneg s1]
          exact abs_eq_zero.mp (le_antisymm this (abs_nonneg s2))
        have hx1z : x.1 = 0 := (div_eq_zero_iff.mp hs1z).resolve_right hSx.ne'
        have hx2z : x.2 = 0 := (div_eq_zero_iff.mp hs2z).resolve_right hSx.ne'
        have : (δ / Sx) • x = (0, 0) := by ext <;> simp [hx1z, hx2z]
        rwa [this]
      · set u := |s1| + |s2|
        have hu1 : u ≤ 1 := hs_sum
        have h1 : (s1 / u * δ, 0) ∈ H := hmem_ax (s1 / u) (by
          rw [abs_div, abs_of_pos hpos, div_le_one hpos]; linarith [abs_nonneg s2])
        have h2 : (0, s2 / u * δ) ∈ H := hmem_ay (s2 / u) (by
          rw [abs_div, abs_of_pos hpos, div_le_one hpos]; linarith [abs_nonneg s1])
        have h12 : (|s1| / u) • (if 0 ≤ s1 then (δ, 0) else (-δ, 0)) +
            (|s2| / u) • (if 0 ≤ s2 then (0, δ) else (0, -δ)) ∈ H := by
          refine hconv ?_ ?_ (div_nonneg (abs_nonneg s1) hpos.le)
            (div_nonneg (abs_nonneg s2) hpos.le) (by rw [← add_div, div_self hpos.ne'])
          · split_ifs
            · exact h10
            · simpa using hsym (δ, 0) h10
          · split_ifs
            · exact h01
            · simpa using hsym (0, δ) h01
        have h3 := hconv h12 h0 (show (0 : ℝ) ≤ u from hpos.le) (show (0 : ℝ) ≤ 1 - u by linarith) (by ring)
        convert h3 using 1
        have hune : u ≠ 0 := hpos.ne'
        have h1eq : (if 0 ≤ s1 then |s1| else -|s1|) = s1 := by
          split_ifs with h
          · exact abs_of_nonneg h
          · rw [abs_of_neg (lt_of_not_ge h), neg_neg]
        have h2eq : (if 0 ≤ s2 then |s2| else -|s2|) = s2 := by
          split_ifs with h
          · exact abs_of_nonneg h
          · rw [abs_of_neg (lt_of_not_ge h), neg_neg]
        ext
        · simp only [Prod.smul_fst, Prod.fst_add, Prod.fst_zero, smul_eq_mul, mul_zero, add_zero]
          have hif : (if 0 ≤ s1 then (δ, (0 : ℝ)) else (-δ, 0)).1 = (if 0 ≤ s1 then δ else -δ) := by
            split_ifs <;> rfl
          have hif2 : (if 0 ≤ s2 then ((0 : ℝ), δ) else (0, -δ)).1 = 0 := by split_ifs <;> rfl
          rw [hif, hif2, mul_zero, add_zero]
          have hmul : |s1| / u * (if 0 ≤ s1 then δ else -δ) = s1 / u * δ := by
            split_ifs with h
            · rw [abs_of_nonneg h]
            · rw [abs_of_neg (lt_of_not_ge h)]; ring
          rw [hmul]
          dsimp only [s1]
          field_simp [hune, hSx.ne']
        · simp only [Prod.smul_snd, Prod.snd_add, Prod.snd_zero, smul_eq_mul, mul_zero, add_zero]
          have hif : (if 0 ≤ s1 then (δ, (0 : ℝ)) else (-δ, 0)).2 = 0 := by split_ifs <;> rfl
          have hif2 : (if 0 ≤ s2 then ((0 : ℝ), δ) else (0, -δ)).2 = (if 0 ≤ s2 then δ else -δ) := by
            split_ifs <;> rfl
          rw [hif, hif2, mul_zero, zero_add]
          have hmul : |s2| / u * (if 0 ≤ s2 then δ else -δ) = s2 / u * δ := by
            split_ifs with h
            · rw [abs_of_nonneg h]
            · rw [abs_of_neg (lt_of_not_ge h)]; ring
          rw [hmul]
          dsimp only [s2]
          field_simp [hune, hSx.ne']
    rcases hpow_inv m ((δ / Sx) • x) hscaled with ⟨w, hw, hweq⟩
    have hmap : matApply (M ^ m) ((δ / Sx) • x) = (δ / Sx) • matApply (M ^ m) x :=
      (matLinearMap (M ^ m)).map_smul (δ / Sx) x
    rw [hmap] at hweq
    have hbd := hbound w hw
    have hδSx : 0 < δ / Sx := div_pos hδ hSx
    have h1 : (δ / Sx) * |(matApply (M ^ m) x).1| ≤ c ^ m * R := by
      have he1 : (δ / Sx) * (matApply (M ^ m) x).1 = c ^ m * w.1 := by
        simpa using congrArg Prod.fst hweq.symm
      rw [← abs_of_pos hδSx, ← abs_mul, he1, abs_mul, abs_of_nonneg (pow_nonneg hc.le m)]
      exact mul_le_mul_of_nonneg_left hbd.1 (pow_nonneg hc.le m)
    have h2 : (δ / Sx) * |(matApply (M ^ m) x).2| ≤ c ^ m * R := by
      have he2 : (δ / Sx) * (matApply (M ^ m) x).2 = c ^ m * w.2 := by
        simpa using congrArg Prod.snd hweq.symm
      rw [← abs_of_pos hδSx, ← abs_mul, he2, abs_mul, abs_of_nonneg (pow_nonneg hc.le m)]
      exact mul_le_mul_of_nonneg_left hbd.2 (pow_nonneg hc.le m)
    have hsum : (δ / Sx) * (|(matApply (M ^ m) x).1| + |(matApply (M ^ m) x).2|) ≤
        2 * (c ^ m * R) := by linarith
    have := (le_div_iff₀' hδSx).mpr hsum
    calc |(matApply (M ^ m) x).1| + |(matApply (M ^ m) x).2|
        ≤ 2 * (c ^ m * R) / (δ / Sx) := this
      _ = (2 * R / δ) * c ^ m * Sx := by field_simp [hδ.ne', hSx.ne']
  -- Step 3: Apply to real & imaginary parts of complex eigenvector `v`.
  have heig_pow : ∀ m : ℕ, ((M ^ m).map Complex.ofReal).mulVec v = (μ ^ m) • v := by
    intro m
    induction m with
    | zero =>
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    | succ m ih =>
      have hmap_mul : (M ^ (m + 1)).map Complex.ofReal =
          (M.map Complex.ofReal) * ((M ^ m).map Complex.ofReal) := by
        rw [pow_succ']
        ext i j
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [hmap_mul, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig,
        smul_smul, pow_succ', mul_comm (μ ^ m) μ]
  set xr : ℝ × ℝ := ((v 0).re, (v 1).re)
  set xi : ℝ × ℝ := ((v 0).im, (v 1).im)
  have hre_im : ∀ m : ℕ,
      ((matApply (M ^ m) xr).1 = (μ ^ m * v 0).re ∧
       (matApply (M ^ m) xr).2 = (μ ^ m * v 1).re ∧
       (matApply (M ^ m) xi).1 = (μ ^ m * v 0).im ∧
       (matApply (M ^ m) xi).2 = (μ ^ m * v 1).im) := by
    intro m
    have h0' := congrFun (heig_pow m) 0
    have h1' := congrFun (heig_pow m) 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, Pi.smul_apply,
      smul_eq_mul] at h0' h1'
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [matApply, xr] using congrArg Complex.re h0'
    · simpa [matApply, xr] using congrArg Complex.re h1'
    · simpa [matApply, xi] using congrArg Complex.im h0'
    · simpa [matApply, xi] using congrArg Complex.im h1'
  have hvpos : 0 < ‖v 0‖ + ‖v 1‖ := by
    by_contra h
    push Not at h
    have h0z : v 0 = 0 := norm_le_zero_iff.mp (by linarith [norm_nonneg (v 1)])
    have h1z : v 1 = 0 := norm_le_zero_iff.mp (by linarith [norm_nonneg (v 0)])
    exact hv (funext fun i => by fin_cases i <;> assumption)
  set K := (2 * R / δ) * ((|xr.1| + |xr.2| + 1) + (|xi.1| + |xi.2| + 1)) / (‖v 0‖ + ‖v 1‖)
  have hratio : ∀ m : ℕ, (‖μ‖ / c) ^ m ≤ K := by
    intro m
    rcases hre_im m with ⟨hr0, hr1, hi0, hi1⟩
    have hstep1 : ‖μ‖ ^ m * (‖v 0‖ + ‖v 1‖) ≤
        |(matApply (M ^ m) xr).1| + |(matApply (M ^ m) xr).2| +
        (|(matApply (M ^ m) xi).1| + |(matApply (M ^ m) xi).2|) := by
      have ha : ‖μ ^ m * v 0‖ ≤ |(μ ^ m * v 0).re| + |(μ ^ m * v 0).im| :=
        Complex.norm_le_abs_re_add_abs_im _
      have hb : ‖μ ^ m * v 1‖ ≤ |(μ ^ m * v 1).re| + |(μ ^ m * v 1).im| :=
        Complex.norm_le_abs_re_add_abs_im _
      rw [norm_mul, norm_pow] at ha hb
      rw [hr0, hr1, hi0, hi1]
      linarith
    have hstep2 := add_le_add (hnorm_bound m xr) (hnorm_bound m xi)
    have hstep3 : ‖μ‖ ^ m * (‖v 0‖ + ‖v 1‖) ≤
        (2 * R / δ) * c ^ m * ((|xr.1| + |xr.2| + 1) + (|xi.1| + |xi.2| + 1)) := by
      linarith
    rw [div_pow, div_le_iff₀ (pow_pos hc m)]
    have hstep4 : ‖μ‖ ^ m ≤ K * c ^ m := by
      dsimp only [K]
      rw [div_mul_eq_mul_div, le_div_iff₀ hvpos]
      linarith
    exact hstep4
  by_contra hgt
  push Not at hgt
  set ε := ‖μ‖ / c - 1
  have hε : 0 < ε := by
    dsimp only [ε]
    rw [sub_pos, one_lt_div hc]
    exact hgt
  obtain ⟨m, hm⟩ := exists_nat_gt (K / ε)
  have hbern : 1 + (m : ℝ) * ε ≤ (1 + ε) ^ m := one_add_mul_le_pow (by linarith) m
  have h1e : 1 + ε = ‖μ‖ / c := by dsimp only [ε]; ring
  rw [h1e] at hbern
  have hKm : K < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm
  linarith [hratio m]

/-! ### Elementary `Int.gcd` Invariance Lemmas -/

lemma int_gcd_div_two_of_odd_left {f g : ℤ} (hf : Odd f) (hg : g % 2 = 0) :
    Int.gcd f (g / 2) = Int.gcd f g := by
  have h2g : 2 * (g / 2) = g := by omega
  have hcop : Nat.Coprime f.natAbs 2 := by
    rw [Nat.coprime_comm]
    refine Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr ?_
    intro hdvd
    have h2f : (2 : ℤ) ∣ f := Int.natCast_dvd.mpr hdvd
    rcases hf with ⟨k, rfl⟩
    omega
  change Nat.gcd f.natAbs (g / 2).natAbs = Nat.gcd f.natAbs g.natAbs
  have hnat : g.natAbs = 2 * (g / 2).natAbs := by
    have := congrArg Int.natAbs h2g
    simpa [Int.natAbs_mul] using this.symm
  rw [hnat, Nat.gcd_comm f.natAbs (2 * (g / 2).natAbs),
    hcop.symm.gcd_mul_left_cancel, Nat.gcd_comm]

lemma int_gcd_div_four_of_odd_left {f g : ℤ} (hf : Odd f) (hg : g % 4 = 0) :
    Int.gcd f (g / 4) = Int.gcd f g := by
  have h1 : (g / 2) % 2 = 0 := by omega
  have h2 : g % 2 = 0 := by omega
  have h3 : g / 4 = (g / 2) / 2 := by omega
  rw [h3, int_gcd_div_two_of_odd_left hf h1, int_gcd_div_two_of_odd_left hf h2]

lemma int_gcd_sub_left {f g : ℤ} : Int.gcd g (g - f) = Int.gcd f g := by
  have h1 : Int.gcd g (g - f) = Int.gcd g (-f) := by
    have := Int.gcd_add_mul_right_right (-f) g 1
    rw [Int.gcd_comm] at this
    rw [Int.gcd_comm g (-f)]
    simpa [sub_eq_add_neg, add_comm] using this
  rw [h1, Int.gcd_neg, Int.gcd_comm]

lemma int_gcd_add_left {f g : ℤ} : Int.gcd f (g + f) = Int.gcd f g := by
  simp [add_comm]

lemma int_gcd_add_comm_left {f g : ℤ} : Int.gcd g (g + f) = Int.gcd f g := by
  rw [add_comm, int_gcd_add_left, Int.gcd_comm]

lemma int_gcd_sub_right {f g : ℤ} : Int.gcd f (g - f) = Int.gcd f g := by
  simp [sub_eq_add_neg]

lemma odd_of_mod_two_ne_zero {x : ℤ} (hx : x % 2 ≠ 0) : Odd x := by
  refine ⟨x / 2, ?_⟩
  omega

lemma mod_two_eq_zero_of_odd_sub {f g : ℤ} (hf : Odd f) (hg : g % 2 ≠ 0) :
    (g - f) % 2 = 0 := by
  rcases hf with ⟨k, rfl⟩
  omega

lemma mod_two_eq_zero_of_odd_add {f g : ℤ} (hf : Odd f) (hg : g % 2 ≠ 0) :
    (g + f) % 2 = 0 := by
  rcases hf with ⟨k, rfl⟩
  omega

end SafeGCD
