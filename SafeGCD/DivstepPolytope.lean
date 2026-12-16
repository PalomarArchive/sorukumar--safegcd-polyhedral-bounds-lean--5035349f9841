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
# Exact 22/24-Vertex Algebraic Polytope Certificate for Standard `divsteps`

Constructs the exact centrally symmetric extremal polygons `divH1` (`22` vertices) and `divH0`
(`24` vertices) over `ℤ[r] / (r^28 - 561 r^14 + 16384)`, where `r = 1 / divstepAlpha` and
`divstepAlpha = ((561 + √249185) / 2^15)^(1/14)` is the exact 14-cycle spectral radius.

Every vertex coordinate is represented as a sparse polynomial `List (ℕ × ℤ)` (at most 2 nonzero
terms, uniformly scaled by `8192`). All 7 reduced matrix transitions (`E`, `A`, `Tp`, `Tm`, `S`,
`ESE`, `ASE`) are verified via exact polynomial equality on boundary vertices and certified 40-bit
rational interval Cramer inequalities on strict interior points, all checked purely in the Lean
kernel (`decide`, zero extra axioms).
-/

@[expose] public section

namespace SafeGCD

/-! ### Exact Algebraic Properties & 40-Bit Interval Table for `r = 1 / divstepAlpha` -/

noncomputable def divR : ℝ := 1 / divstepAlpha

lemma divstepAlpha_pos : 0 < divstepAlpha := by
  unfold divstepAlpha
  positivity

lemma divR_pos : 0 < divR := div_pos one_pos divstepAlpha_pos

lemma divstepAlpha_pow14 : divstepAlpha ^ 14 = (561 + Real.sqrt 249185) / (2 : ℝ) ^ 15 := by
  unfold divstepAlpha
  have hpos : (0 : ℝ) ≤ (561 + Real.sqrt 249185) / (2 : ℝ) ^ 15 := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hpos]
  norm_num

lemma divR_pow14 : divR ^ 14 = (561 - Real.sqrt 249185) / 2 := by
  have h14 := divstepAlpha_pow14
  have hs : Real.sqrt 249185 ^ 2 = 249185 := Real.sq_sqrt (by norm_num)
  have hne : (561 + Real.sqrt 249185 : ℝ) ≠ 0 := by positivity
  unfold divR
  rw [one_div_pow, h14, one_div_div]
  rw [div_eq_div_iff hne (by norm_num)]
  nlinarith

lemma divR_minpoly : divR ^ 28 = 561 * divR ^ 14 - 16384 := by
  have h14 := divR_pow14
  have hs : Real.sqrt 249185 ^ 2 = 249185 := Real.sq_sqrt (by norm_num)
  have h28 : divR ^ 28 = (divR ^ 14) ^ 2 := by ring
  rw [h28, h14]
  nlinarith

/-- 40-bit integer lower/upper bounds `rPowLo[k] / 2^40 ≤ divR ^ k ≤ rPowHi[k] / 2^40` (`k < 28`). -/
def rPowLo : List ℤ := [1099511627776, 1404860800231, 1795009546208, 2293507848215, 2930445835754, 3744270072139, 4784104248598, 6112714366348, 7810297389634, 9979322058682, 12750714061551, 16291758911417, 20816199559216, 26597138249170, 33983521393186, 43421202516673, 55479854667797, 70887356764888, 90573729495173, 115727272803719, 147866293518367, 188930752701166, 241399364702379, 308439216197292, 394096936442611, 503542958085156, 643383612483555, 822059898099868]

def rPowHi : List ℤ := [1099511627776, 1404860800232, 1795009546212, 2293507848222, 2930445835766, 3744270072158, 4784104248626, 6112714366389, 7810297389692, 9979322058765, 12750714061667, 16291758911578, 20816199559437, 26597138249472, 33983521393598, 43421202517231, 55479854668550, 70887356765902, 90573729496534, 115727272805541, 147866293520801, 188930752704412, 241399364706699, 308439216203033, 394096936450227, 503542958095246, 643383612496906, 822059898117513]

lemma divR_interval_one :
    ((1404860800231 : ℝ) / (2 : ℝ) ^ 40) ≤ divR ∧ divR ≤ ((1404860800232 : ℝ) / (2 : ℝ) ^ 40) := by
  have h14 := divR_pow14
  have hpos := divR_pos
  have hlo14 : ((1404860800231 : ℝ) / (2 : ℝ) ^ 40) ^ 14 < (561 - Real.sqrt 249185) / 2 := by
    have hlt : Real.sqrt 249185 < 561 - 2 * ((1404860800231 : ℝ) / (2 : ℝ) ^ 40) ^ 14 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  have hhi14 : (561 - Real.sqrt 249185) / 2 < ((1404860800232 : ℝ) / (2 : ℝ) ^ 40) ^ 14 := by
    have hgt : 561 - 2 * ((1404860800232 : ℝ) / (2 : ℝ) ^ 40) ^ 14 < Real.sqrt 249185 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  constructor
  · by_contra h
    push Not at h
    have := pow_le_pow_left₀ hpos.le h.le 14
    linarith
  · by_contra h
    push Not at h
    have := pow_le_pow_left₀ (by norm_num) h.le 14
    linarith

lemma rPow_bounds_all : ∀ k : ℕ, k < 28 →
    ((rPowLo.getD k 0 : ℝ) / (2 : ℝ) ^ 40) ≤ divR ^ k ∧
    divR ^ k ≤ ((rPowHi.getD k 0 : ℝ) / (2 : ℝ) ^ 40) := by
  have hstep_check :
      (List.range 27).all (fun k =>
        decide (0 ≤ rPowLo.getD k 0 ∧
                rPowLo.getD (k + 1) 0 * (2 ^ 40) ≤ rPowLo.getD k 0 * 1404860800231 ∧
                rPowHi.getD k 0 * 1404860800232 ≤ rPowHi.getD (k + 1) 0 * (2 ^ 40))) = true := by
    decide
  rw [List.all_eq_true] at hstep_check
  have h1 := divR_interval_one
  have hDpos : (0 : ℝ) < (2 : ℝ) ^ 40 := by positivity
  intro k
  induction k with
  | zero =>
    intro _
    simp [rPowLo, rPowHi]
    norm_num
  | succ k ih =>
    intro hk
    have hk27 : k < 27 := by omega
    have hprev := ih (by omega)
    have hck := hstep_check k (List.mem_range.mpr hk27)
    simp only [decide_eq_true_eq] at hck
    rcases hck with ⟨hlo_nn, hlo_rec, hhi_rec⟩
    have hlo_nnR : (0 : ℝ) ≤ (rPowLo.getD k 0 : ℝ) := by exact_mod_cast hlo_nn
    have hlo_recR : (rPowLo.getD (k + 1) 0 : ℝ) * (2 : ℝ) ^ 40 ≤
        (rPowLo.getD k 0 : ℝ) * (1404860800231 : ℝ) := by exact_mod_cast hlo_rec
    have hhi_recR : (rPowHi.getD k 0 : ℝ) * (1404860800232 : ℝ) ≤
        (rPowHi.getD (k + 1) 0 : ℝ) * (2 : ℝ) ^ 40 := by exact_mod_cast hhi_rec
    rw [pow_succ]
    constructor
    · have hmul : ((rPowLo.getD k 0 : ℝ) / (2 : ℝ) ^ 40) * ((1404860800231 : ℝ) / (2 : ℝ) ^ 40) ≤
          divR ^ k * divR :=
        mul_le_mul hprev.1 h1.1 (by positivity) (pow_nonneg divR_pos.le k)
      have hdiv : (rPowLo.getD (k + 1) 0 : ℝ) / (2 : ℝ) ^ 40 ≤
          ((rPowLo.getD k 0 : ℝ) / (2 : ℝ) ^ 40) * ((1404860800231 : ℝ) / (2 : ℝ) ^ 40) := by
        rw [div_mul_div_comm, div_le_div_iff₀ hDpos (mul_pos hDpos hDpos)]
        nlinarith
      exact le_trans hdiv hmul
    · have hmul : divR ^ k * divR ≤
          ((rPowHi.getD k 0 : ℝ) / (2 : ℝ) ^ 40) * ((1404860800232 : ℝ) / (2 : ℝ) ^ 40) :=
        mul_le_mul hprev.2 h1.2 divR_pos.le (by
          have : (0 : ℝ) ≤ divR ^ k := pow_nonneg divR_pos.le k
          linarith [hprev.2])
      have hdiv : ((rPowHi.getD k 0 : ℝ) / (2 : ℝ) ^ 40) * ((1404860800232 : ℝ) / (2 : ℝ) ^ 40) ≤
          (rPowHi.getD (k + 1) 0 : ℝ) / (2 : ℝ) ^ 40 := by
        rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hDpos hDpos) hDpos]
        nlinarith
      exact le_trans hmul hdiv

/-! ### Sparse Polynomial Engine Modulo `r^28 = 561 r^14 - 16384` -/

/-- Evaluate a sparse polynomial `List (ℕ × ℤ)` at `r : ℝ`. -/
def evalS (r : ℝ) : List (ℕ × ℤ) → ℝ
  | [] => 0
  | (e, c) :: rest => (c : ℝ) * r ^ e + evalS r rest

lemma evalS_append (r : ℝ) (a b : List (ℕ × ℤ)) :
    evalS r (a ++ b) = evalS r a + evalS r b := by
  induction a with
  | nil => simp [evalS]
  | cons x xs ih =>
    rcases x with ⟨e, c⟩
    simp [evalS, ih, add_assoc]

/-- Structurally recursive monomial reduction modulo `r^28 = 561 r^14 - 16384` (kernel-decidable!). -/
def redTermFuel : ℕ → ℕ → ℤ → List (ℕ × ℤ)
  | 0, e, c => [(e, c)]
  | fuel + 1, e, c =>
    if e < 28 then [(e, c)]
    else redTermFuel fuel (e - 14) (561 * c) ++ redTermFuel fuel (e - 28) (-16384 * c)

def redTerm (e : ℕ) (c : ℤ) : List (ℕ × ℤ) := redTermFuel (e / 14 + 1) e c

lemma evalS_redTermFuel : ∀ (fuel e : ℕ) (c : ℤ),
    evalS divR (redTermFuel fuel e c) = (c : ℝ) * divR ^ e := by
  intro fuel
  induction fuel with
  | zero => intro e c; simp [redTermFuel, evalS]
  | succ fuel ih =>
    intro e c
    unfold redTermFuel
    split_ifs with h
    · simp [evalS]
    · rw [evalS_append, ih, ih]
      push_cast
      have h1 : divR ^ e = divR ^ (e - 28) * divR ^ 28 := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have h2 : divR ^ (e - 14) = divR ^ (e - 28) * divR ^ 14 := by
        rw [← pow_add, show (e - 28) + 14 = e - 14 by omega]
      rw [h1, h2, divR_minpoly]
      ring

lemma evalS_redTerm (e : ℕ) (c : ℤ) : evalS divR (redTerm e c) = (c : ℝ) * divR ^ e :=
  evalS_redTermFuel (e / 14 + 1) e c

lemma redTermFuel_lt28 : ∀ (fuel e : ℕ) (c : ℤ),
    e < 28 + 14 * fuel → ∀ t ∈ redTermFuel fuel e c, t.1 < 28 := by
  intro fuel
  induction fuel with
  | zero =>
    intro e c hlt t ht
    simp only [redTermFuel, List.mem_singleton] at ht
    subst ht; omega
  | succ fuel ih =>
    intro e c hlt t ht
    unfold redTermFuel at ht
    split_ifs at ht with h
    · simp only [List.mem_singleton] at ht; subst ht; exact h
    · rw [List.mem_append] at ht
      rcases ht with ht | ht
      · exact ih (e - 14) (561 * c) (by omega) t ht
      · exact ih (e - 28) (-16384 * c) (by omega) t ht

lemma redTerm_lt28 (e : ℕ) (c : ℤ) : ∀ t ∈ redTerm e c, t.1 < 28 :=
  redTermFuel_lt28 (e / 14 + 1) e c (by omega)

def redPoly : List (ℕ × ℤ) → List (ℕ × ℤ)
  | [] => []
  | (e, c) :: rest => redTerm e c ++ redPoly rest

lemma evalS_redPoly (l : List (ℕ × ℤ)) : evalS divR (redPoly l) = evalS divR l := by
  induction l with
  | nil => simp [redPoly, evalS]
  | cons x xs ih =>
    rcases x with ⟨e, c⟩
    simp [redPoly, evalS, evalS_append, evalS_redTerm, ih]

lemma redPoly_lt28 (l : List (ℕ × ℤ)) : ∀ t ∈ redPoly l, t.1 < 28 := by
  induction l with
  | nil => simp [redPoly]
  | cons x xs ih =>
    rcases x with ⟨e, c⟩
    intro t ht
    simp only [redPoly, List.mem_append] at ht
    rcases ht with ht | ht
    · exact redTerm_lt28 e c t ht
    · exact ih t ht

def scalePoly (s : ℤ) : List (ℕ × ℤ) → List (ℕ × ℤ)
  | [] => []
  | (e, c) :: rest => (e, s * c) :: scalePoly s rest

lemma evalS_scalePoly (r : ℝ) (s : ℤ) (l : List (ℕ × ℤ)) :
    evalS r (scalePoly s l) = (s : ℝ) * evalS r l := by
  induction l with
  | nil => simp [scalePoly, evalS]
  | cons x xs ih =>
    rcases x with ⟨e, c⟩
    simp only [scalePoly, evalS, ih, Int.cast_mul]
    ring

def shiftPoly (k : ℕ) : List (ℕ × ℤ) → List (ℕ × ℤ)
  | [] => []
  | (e, c) :: rest => (e + k, c) :: shiftPoly k rest

lemma evalS_shiftPoly (r : ℝ) (k : ℕ) (l : List (ℕ × ℤ)) :
    evalS r (shiftPoly k l) = r ^ k * evalS r l := by
  induction l with
  | nil => simp [shiftPoly, evalS]
  | cons x xs ih =>
    rcases x with ⟨e, c⟩
    simp only [shiftPoly, evalS, ih, pow_add]
    ring

def addPoly (a b : List (ℕ × ℤ)) : List (ℕ × ℤ) := a ++ b
def subPoly (a b : List (ℕ × ℤ)) : List (ℕ × ℤ) := a ++ scalePoly (-1) b

lemma evalS_addPoly (r : ℝ) (a b : List (ℕ × ℤ)) :
    evalS r (addPoly a b) = evalS r a + evalS r b := evalS_append r a b

lemma evalS_subPoly (r : ℝ) (a b : List (ℕ × ℤ)) :
    evalS r (subPoly a b) = evalS r a - evalS r b := by
  simp [subPoly, evalS_append, evalS_scalePoly]; ring

def mulPoly : List (ℕ × ℤ) → List (ℕ × ℤ) → List (ℕ × ℤ)
  | [], _ => []
  | (e, c) :: xs, b => (scalePoly c (shiftPoly e b)) ++ mulPoly xs b

lemma evalS_mulPoly (r : ℝ) (a b : List (ℕ × ℤ)) :
    evalS r (mulPoly a b) = evalS r a * evalS r b := by
  induction a with
  | nil => simp [mulPoly, evalS]
  | cons x xs ih =>
    rcases x with ⟨e, c⟩
    simp only [mulPoly, evalS, evalS_append, evalS_scalePoly, evalS_shiftPoly, ih]
    ring

/-- Sum of coefficients with exponent `k` in a sparse list. -/
def coeffAt (k : ℕ) : List (ℕ × ℤ) → ℤ
  | [] => 0
  | (e, c) :: rest => (if e = k then c else 0) + coeffAt k rest

/-- Evaluate a list of length-28 canonical coefficients `coeffAt k l` for `k = 0..27`. -/
def evalRange (r : ℝ) (l : List (ℕ × ℤ)) : ℕ → ℝ
  | 0 => 0
  | n + 1 => evalRange r l n + (coeffAt n l : ℝ) * r ^ n

lemma evalRange_cons (r : ℝ) (e : ℕ) (c : ℤ) (rest : List (ℕ × ℤ)) (N : ℕ) :
    evalRange r ((e, c) :: rest) N =
      (if e < N then (c : ℝ) * r ^ e else 0) + evalRange r rest N := by
  induction N with
  | zero => simp [evalRange]
  | succ N ih =>
    simp only [evalRange, coeffAt, ih]
    by_cases hlt : e < N
    · have hne : e ≠ N := by omega
      have hlt' : e < N + 1 := by omega
      simp only [hlt, hlt', hne, ↓reduceIte, zero_add]
      ring
    · by_cases heq : e = N
      · subst heq
        simp only [lt_irrefl, ↓reduceIte, lt_add_iff_pos_right, Nat.zero_lt_one, Int.cast_add]
        ring
      · have hlt' : ¬ e < N + 1 := by omega
        simp only [hlt, hlt', heq, ↓reduceIte, zero_add]

lemma evalRange_eq_evalS (r : ℝ) (l : List (ℕ × ℤ)) (h : ∀ t ∈ l, t.1 < 28) :
    evalRange r l 28 = evalS r l := by
  induction l with
  | nil =>
    have : ∀ N, evalRange r [] N = 0 := fun N => by
      induction N with
      | zero => rfl
      | succ N ih => simp [evalRange, coeffAt, ih]
    exact this 28
  | cons x xs ih =>
    rcases x with ⟨e, c⟩
    have he : e < 28 := h (e, c) (by simp)
    have hxs : ∀ t ∈ xs, t.1 < 28 := fun t ht => h t (by simp [ht])
    simp only [evalRange_cons, he, ↓reduceIte, ih hxs, evalS]

/-- Canonical 28-coefficient vector of a sparse polynomial modulo `r^28 = 561 r^14 - 16384`. -/
def canonVec (l : List (ℕ × ℤ)) : List ℤ :=
  let red := redPoly l
  (List.range 28).map (fun k => coeffAt k red)

lemma evalS_eq_of_canonVec_eq {a b : List (ℕ × ℤ)} (h : canonVec a = canonVec b) :
    evalS divR a = evalS divR b := by
  have hcoeff : ∀ k < 28, coeffAt k (redPoly a) = coeffAt k (redPoly b) := by
    intro k hk
    have hget := congrArg (fun l => l[k]?) h
    simp only [canonVec, List.getElem?_map, List.getElem?_range hk, Option.map_some,
      Option.some.injEq] at hget
    exact hget
  have hrange : ∀ N ≤ 28, evalRange divR (redPoly a) N = evalRange divR (redPoly b) N := by
    intro N
    induction N with
    | zero => intro _; rfl
    | succ N ih =>
      intro hN
      simp only [evalRange, ih (by omega), hcoeff N (by omega)]
  calc evalS divR a = evalS divR (redPoly a) := (evalS_redPoly a).symm
    _ = evalRange divR (redPoly a) 28 := (evalRange_eq_evalS divR (redPoly a) (redPoly_lt28 a)).symm
    _ = evalRange divR (redPoly b) 28 := hrange 28 le_rfl
    _ = evalS divR (redPoly b) := evalRange_eq_evalS divR (redPoly b) (redPoly_lt28 b)
    _ = evalS divR b := evalS_redPoly b

/-- Certified 1-pass integer lower bound on `2^40 * evalS divR l` for reduced lists (`e < 28`). -/
def polyLowerBoundList : List (ℕ × ℤ) → ℤ
  | [] => 0
  | (e, c) :: rest =>
    (if 0 ≤ c then c * rPowLo.getD e 0 else c * rPowHi.getD e 0) + polyLowerBoundList rest

/-- Certified integer lower bound on `2^40 * evalS divR l`. -/
def polyLowerBound (l : List (ℕ × ℤ)) : ℤ := polyLowerBoundList (redPoly l)

lemma polyLowerBoundList_sound : ∀ l : List (ℕ × ℤ), (∀ t ∈ l, t.1 < 28) →
    (polyLowerBoundList l : ℝ) / (2 : ℝ) ^ 40 ≤ evalS divR l := by
  intro l
  induction l with
  | nil => intro _; simp [polyLowerBoundList, evalS]
  | cons x xs ih =>
    rcases x with ⟨e, c⟩
    intro hlt
    have he : e < 28 := hlt (e, c) (by simp)
    have hxs : ∀ t ∈ xs, t.1 < 28 := fun t ht => hlt t (by simp [ht])
    have hbd := rPow_bounds_all e he
    have hrest := ih hxs
    simp only [polyLowerBoundList, evalS, Int.cast_add, add_div]
    refine add_le_add ?_ hrest
    split_ifs with hc
    · have hcR : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
      push_cast
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hbd.1 hcR
    · have hcR : (c : ℝ) ≤ 0 := by
        have : c ≤ 0 := by omega
        exact_mod_cast this
      push_cast
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonpos_left hbd.2 hcR

lemma polyLowerBound_sound (l : List (ℕ × ℤ)) :
    (polyLowerBound l : ℝ) / (2 : ℝ) ^ 40 ≤ evalS divR l := by
  rw [← evalS_redPoly l]
  exact polyLowerBoundList_sound (redPoly l) (redPoly_lt28 l)

lemma evalS_pos_of_polyLowerBound_pos {l : List (ℕ × ℤ)} (h : 0 < polyLowerBound l) :
    0 < evalS divR l := by
  have h1 : (0 : ℝ) < (polyLowerBound l : ℝ) / (2 : ℝ) ^ 40 := by
    have : (0 : ℝ) < (polyLowerBound l : ℝ) := by exact_mod_cast h
    positivity
  exact lt_of_lt_of_le h1 (polyLowerBound_sound l)

/-! ### Exact 22-Vertex `H₁` and 24-Vertex `H₀` Polygons (Uniformly Scaled by `8192`) -/

abbrev SparsePt := List (ℕ × ℤ) × List (ℕ × ℤ)

noncomputable def evalPt (p : SparsePt) : ℝ × ℝ := (evalS divR p.1, evalS divR p.2)

def det2Sparse (a b : SparsePt) : List (ℕ × ℤ) :=
  subPoly (mulPoly a.1 b.2) (mulPoly a.2 b.1)

lemma evalS_det2Sparse (a b : SparsePt) :
    evalS divR (det2Sparse a b) = det2 (evalPt a) (evalPt b) := by
  simp [det2Sparse, det2, evalPt, evalS_subPoly, evalS_mulPoly]

def divH1Verts : List SparsePt := [
  ([(8, -411008), (22, 896)], [(8, -157088), (22, 544)]),
  ([(8, -391808), (22, 640)], [(8, -242784), (22, 608)]),
  ([(0, -2588672)], [(0, -1908736), (14, 8192)]),
  ([(6, -604672), (20, 512)], [(6, -411008), (20, 896)]),
  ([(6, -204288), (20, -512)], [(6, -391808), (20, 640)]),
  ([(12, -37256), (26, 8)], [(12, -88638), (26, 158)]),
  ([(4, -169984), (18, -2048)], [(4, -604672), (18, 512)]),
  ([(4, 954368), (18, -4096)], [(4, -204288), (18, -512)]),
  ([(10, 242784), (24, -608)], [(10, -37256), (24, 8)]),
  ([(2, 1908736), (16, -8192)], [(2, -169984), (16, -2048)]),
  ([(8, 411008), (22, -896)], [(8, -48416), (22, -96)]),
  ([(8, 411008), (22, -896)], [(8, 157088), (22, -544)]),
  ([(8, 391808), (22, -640)], [(8, 242784), (22, -608)]),
  ([(0, 2588672)], [(0, 1908736), (14, -8192)]),
  ([(6, 604672), (20, -512)], [(6, 411008), (20, -896)]),
  ([(6, 204288), (20, 512)], [(6, 391808), (20, -640)]),
  ([(12, 37256), (26, -8)], [(12, 88638), (26, -158)]),
  ([(4, 169984), (18, 2048)], [(4, 604672), (18, -512)]),
  ([(4, -954368), (18, 4096)], [(4, 204288), (18, 512)]),
  ([(10, -242784), (24, 608)], [(10, 37256), (24, -8)]),
  ([(2, -1908736), (16, 8192)], [(2, 169984), (16, 2048)]),
  ([(8, -411008), (22, 896)], [(8, 48416), (22, 96)])
]

def divH0Verts : List SparsePt := [
  ([(7, -411008), (21, 896)], [(7, 96832), (21, 192)]),
  ([(7, -391808), (21, 640)], [(7, -93760), (21, 576)]),
  ([(13, -88638), (27, 158)], [(13, -25691), (27, 75)]),
  ([(5, -604672), (19, 512)], [(5, -217344), (19, 1280)]),
  ([(5, -204288), (19, -512)], [(5, -579328), (19, 1792)]),
  ([(11, -37256), (25, 8)], [(11, -140020), (25, 308)]),
  ([(3, -169984), (17, -2048)], [(3, -1039360), (17, 3072)]),
  ([(9, -48416), (23, -96)], [(9, -229712), (23, 400)]),
  ([(11, 121392), (25, -304)], [(11, -67604), (25, 84)]),
  ([(3, 954368), (17, -4096)], [(3, -408576), (17, -1024)]),
  ([(9, 242784), (23, -608)], [(9, -74512), (23, 16)]),
  ([(1, 1908736), (15, -8192)], [(1, -339968), (15, -4096)]),
  ([(7, 411008), (21, -896)], [(7, -96832), (21, -192)]),
  ([(7, 391808), (21, -640)], [(7, 93760), (21, -576)]),
  ([(13, 88638), (27, -158)], [(13, 25691), (27, -75)]),
  ([(5, 604672), (19, -512)], [(5, 217344), (19, -1280)]),
  ([(5, 204288), (19, 512)], [(5, 579328), (19, -1792)]),
  ([(11, 37256), (25, -8)], [(11, 140020), (25, -308)]),
  ([(3, 169984), (17, 2048)], [(3, 1039360), (17, -3072)]),
  ([(9, 48416), (23, 96)], [(9, 229712), (23, -400)]),
  ([(11, -121392), (25, 304)], [(11, 67604), (25, -84)]),
  ([(3, -954368), (17, 4096)], [(3, 408576), (17, 1024)]),
  ([(9, -242784), (23, 608)], [(9, 74512), (23, -16)]),
  ([(1, -1908736), (15, 8192)], [(1, 339968), (15, 4096)])
]

def divH1 : Set (ℝ × ℝ) := convexHull ℝ (evalPt '' {p | p ∈ divH1Verts})
def divH0 : Set (ℝ × ℝ) := convexHull ℝ (evalPt '' {p | p ∈ divH0Verts})

lemma divH1_zero_mem : (0 : ℝ × ℝ) ∈ divH1 := by
  have hmem0 : divH1Verts[0]! ∈ divH1Verts := by decide
  have hmem11 : divH1Verts[11]! ∈ divH1Verts := by decide
  have hnegx : canonVec (addPoly (divH1Verts[0]!).1 (divH1Verts[11]!).1) = canonVec [] := by decide
  have hnegy : canonVec (addPoly (divH1Verts[0]!).2 (divH1Verts[11]!).2) = canonVec [] := by decide
  have hx := evalS_eq_of_canonVec_eq hnegx
  have hy := evalS_eq_of_canonVec_eq hnegy
  simp only [evalS_addPoly, evalS] at hx hy
  refine zero_mem_convexHull_of_symm (v := evalPt (divH1Verts[0]!)) ?_ ?_
  · exact ⟨divH1Verts[0]!, hmem0, rfl⟩
  · refine ⟨divH1Verts[11]!, hmem11, ?_⟩
    ext
    · simp only [evalPt, Prod.fst_neg]; linarith
    · simp only [evalPt, Prod.snd_neg]; linarith

lemma divH0_zero_mem : (0 : ℝ × ℝ) ∈ divH0 := by
  have hmem0 : divH0Verts[0]! ∈ divH0Verts := by decide
  have hmem12 : divH0Verts[12]! ∈ divH0Verts := by decide
  have hnegx : canonVec (addPoly (divH0Verts[0]!).1 (divH0Verts[12]!).1) = canonVec [] := by decide
  have hnegy : canonVec (addPoly (divH0Verts[0]!).2 (divH0Verts[12]!).2) = canonVec [] := by decide
  have hx := evalS_eq_of_canonVec_eq hnegx
  have hy := evalS_eq_of_canonVec_eq hnegy
  simp only [evalS_addPoly, evalS] at hx hy
  refine zero_mem_convexHull_of_symm (v := evalPt (divH0Verts[0]!)) ?_ ?_
  · exact ⟨divH0Verts[0]!, hmem0, rfl⟩
  · refine ⟨divH0Verts[12]!, hmem12, ?_⟩
    ext
    · simp only [evalPt, Prod.fst_neg]; linarith
    · simp only [evalPt, Prod.snd_neg]; linarith

lemma divH1_symm {p : ℝ × ℝ} (hp : p ∈ divH1) : -p ∈ divH1 := by
  refine neg_mem_convexHull_of_symm ?_ hp
  rintro _ ⟨v, hv, rfl⟩
  have hchk : divH1Verts.all (fun q =>
      divH1Verts.any (fun w =>
        decide (canonVec (addPoly q.1 w.1) = canonVec [] ∧
                canonVec (addPoly q.2 w.2) = canonVec []))) = true := by decide
  rw [List.all_eq_true] at hchk
  have hv' := hchk v hv
  rw [List.any_eq_true] at hv'
  rcases hv' with ⟨w, hw, hweq⟩
  simp only [decide_eq_true_eq] at hweq
  have hx := evalS_eq_of_canonVec_eq hweq.1
  have hy := evalS_eq_of_canonVec_eq hweq.2
  simp only [evalS_addPoly, evalS] at hx hy
  refine ⟨w, hw, ?_⟩
  ext
  · simp only [evalPt, Prod.fst_neg]; linarith
  · simp only [evalPt, Prod.snd_neg]; linarith

/-- Check that `(q / D)` (`D > 0`) either matches exact vertex `idx` of `dst` (`isVert = true`)
or lies in the strict interior of sector `idx` of `dst` (`isVert = false`). -/
def checkSparsePoint (q : SparsePt) (D : ℤ) (dst : List SparsePt) (isVert : Bool) (idx : ℕ) : Bool :=
  if isVert then
    match dst[idx]? with
    | some v =>
      decide (canonVec q.1 = canonVec (scalePoly D v.1) ∧
              canonVec q.2 = canonVec (scalePoly D v.2))
    | none => false
  else
    match dst[idx]?, dst[(idx + 1) % dst.length]? with
    | some a, some b =>
      let detV := det2Sparse a b
      let d1 := det2Sparse q b
      let d2 := det2Sparse a q
      let d3 := subPoly (scalePoly D detV) (addPoly d1 d2)
      decide (0 < polyLowerBound detV ∧ 0 < polyLowerBound d1 ∧
              0 < polyLowerBound d2 ∧ 0 < polyLowerBound d3)
    | _, _ => false

lemma mem_convexHull_of_checkSparsePoint {dst : List SparsePt}
    (h0 : (0 : ℝ × ℝ) ∈ convexHull ℝ (evalPt '' {p | p ∈ dst}))
    {q : SparsePt} {D : ℤ} (hD : 0 < D) {isVert : Bool} {idx : ℕ}
    (hchk : checkSparsePoint q D dst isVert idx = true) :
    ((evalPt q).1 / (D : ℝ), (evalPt q).2 / (D : ℝ)) ∈ convexHull ℝ (evalPt '' {p | p ∈ dst}) := by
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  unfold checkSparsePoint at hchk
  cases isVert
  · simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    cases ha : dst[idx]? with
    | none => simp [ha] at hchk
    | some a =>
      cases hb : dst[(idx + 1) % dst.length]? with
      | none => simp [ha, hb] at hchk
      | some b =>
        simp only [ha, hb, decide_eq_true_eq] at hchk
        rcases hchk with ⟨hDpos, hd1pos, hd2pos, hd3pos⟩
        have ha_mem : evalPt a ∈ convexHull ℝ (evalPt '' {p | p ∈ dst}) :=
          subset_convexHull ℝ _ ⟨a, List.mem_of_getElem? ha, rfl⟩
        have hb_mem : evalPt b ∈ convexHull ℝ (evalPt '' {p | p ∈ dst}) :=
          subset_convexHull ℝ _ ⟨b, List.mem_of_getElem? hb, rfl⟩
        have hV := evalS_pos_of_polyLowerBound_pos hDpos
        have h1 := evalS_pos_of_polyLowerBound_pos hd1pos
        have h2 := evalS_pos_of_polyLowerBound_pos hd2pos
        have h3 := evalS_pos_of_polyLowerBound_pos hd3pos
        rw [evalS_det2Sparse] at hV h1 h2
        simp only [evalS_subPoly, evalS_scalePoly, evalS_addPoly, evalS_det2Sparse] at h3
        have hq1 : det2 ((evalPt q).1 / (D : ℝ), (evalPt q).2 / (D : ℝ)) (evalPt b) =
            det2 (evalPt q) (evalPt b) / (D : ℝ) := by simp [det2]; ring
        have hq2 : det2 (evalPt a) ((evalPt q).1 / (D : ℝ), (evalPt q).2 / (D : ℝ)) =
            det2 (evalPt a) (evalPt q) / (D : ℝ) := by simp [det2]; ring
        refine mem_convexHull_of_cramer h0 ha_mem hb_mem hV ?_ ?_ ?_
        · rw [hq1]; exact div_nonneg h1.le hDR.le
        · rw [hq2]; exact div_nonneg h2.le hDR.le
        · rw [hq1, hq2, ← add_div, div_le_iff₀ hDR]; linarith
  · simp only [↓reduceIte] at hchk
    cases hv : dst[idx]? with
    | none => simp [hv] at hchk
    | some v =>
      simp only [hv, decide_eq_true_eq] at hchk
      have hx := evalS_eq_of_canonVec_eq hchk.1
      have hy := evalS_eq_of_canonVec_eq hchk.2
      simp only [evalS_scalePoly] at hx hy
      have heq : ((evalPt q).1 / (D : ℝ), (evalPt q).2 / (D : ℝ)) = evalPt v := by
        ext
        · simp only [evalPt]; rw [hx, mul_div_cancel_left₀ _ hDR.ne']
        · simp only [evalPt]; rw [hy, mul_div_cancel_left₀ _ hDR.ne']
      rw [heq]
      exact subset_convexHull ℝ _ ⟨v, List.mem_of_getElem? hv, rfl⟩

/-- Apply a sparse-monomial matrix `[[(e00, c00), (e01, c01)], [(e10, c10), (e11, c11)]]` to `p`. -/
def applySparseMat (c00 c01 c10 c11 : ℤ) (e : ℕ) (p : SparsePt) : SparsePt :=
  (addPoly (scalePoly c00 (shiftPoly e p.1)) (scalePoly c01 (shiftPoly e p.2)),
   addPoly (scalePoly c10 (shiftPoly e p.1)) (scalePoly c11 (shiftPoly e p.2)))

def checkSparseMat (c00 c01 c10 c11 : ℤ) (e : ℕ) (D : ℤ)
    (src dst : List SparsePt) (wits : List (Bool × ℕ)) : Bool :=
  decide (src.length = wits.length) &&
  (src.zip wits).all fun (p, (isv, idx)) =>
    checkSparsePoint (applySparseMat c00 c01 c10 c11 e p) D dst isv idx

lemma matApply_mem_of_checkSparseMat {src dst : List SparsePt}
    (h0 : (0 : ℝ × ℝ) ∈ convexHull ℝ (evalPt '' {p | p ∈ dst}))
    (M : Matrix (Fin 2) (Fin 2) ℝ) (c00 c01 c10 c11 : ℤ) (e : ℕ) (D : ℤ) (hD : 0 < D)
    (hm00 : M 0 0 = (c00 : ℝ) * divR ^ e / (D : ℝ))
    (hm01 : M 0 1 = (c01 : ℝ) * divR ^ e / (D : ℝ))
    (hm10 : M 1 0 = (c10 : ℝ) * divR ^ e / (D : ℝ))
    (hm11 : M 1 1 = (c11 : ℝ) * divR ^ e / (D : ℝ))
    (wits : List (Bool × ℕ))
    (hchk : checkSparseMat c00 c01 c10 c11 e D src dst wits = true)
    {p : ℝ × ℝ} (hp : p ∈ convexHull ℝ (evalPt '' {q | q ∈ src})) :
    matApply M p ∈ convexHull ℝ (evalPt '' {q | q ∈ dst}) := by
  refine matApply_mem_convexHull_of_verts M ?_ hp
  rintro _ ⟨v, hv, rfl⟩
  simp only [checkSparseMat, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨hlen, hall⟩
  obtain ⟨i, hi, hvi⟩ := List.getElem_of_mem hv
  have hmem_zip : (v, wits[i]'(by omega)) ∈ src.zip wits := by
    have hidx : i < (src.zip wits).length := by simp [List.length_zip, hlen]; omega
    have hz := List.getElem_mem (l := src.zip wits) (n := i) hidx
    simpa [List.getElem_zip, hvi] using hz
  have hpt := hall (v, wits[i]'(by omega)) hmem_zip
  have hmem := mem_convexHull_of_checkSparsePoint h0 hD hpt
  convert hmem using 1
  ext
  · simp only [matApply, evalPt, applySparseMat, evalS_addPoly, evalS_scalePoly, evalS_shiftPoly,
      hm00, hm01]
    ring
  · simp only [matApply, evalPt, applySparseMat, evalS_addPoly, evalS_scalePoly, evalS_shiftPoly,
      hm10, hm11]
    ring

/-! ### The Seven Exact Certified Matrix Inclusions for Standard `divsteps` -/

noncomputable def divE : Matrix (Fin 2) (Fin 2) ℝ := !![divR, 0; 0, divR / 2]
noncomputable def divS : Matrix (Fin 2) (Fin 2) ℝ := !![0, divR; -divR / 2, divR / 2]
noncomputable def divA : Matrix (Fin 2) (Fin 2) ℝ := !![divR, 0; divR / 2, divR / 2]
noncomputable def divTp : Matrix (Fin 2) (Fin 2) ℝ := !![divR ^ 2 / 2, divR ^ 2 / 8; 0, divR ^ 2 / 2]
noncomputable def divTm : Matrix (Fin 2) (Fin 2) ℝ := !![divR ^ 2 / 2, -divR ^ 2 / 8; 0, divR ^ 2 / 2]
noncomputable def divESE : Matrix (Fin 2) (Fin 2) ℝ := divE * divS * divE
noncomputable def divASE : Matrix (Fin 2) (Fin 2) ℝ := divA * divS * divE

set_option maxRecDepth 8192 in
lemma divE_mem {p : ℝ × ℝ} (hp : p ∈ divH0) : matApply divE p ∈ divH1 :=
  matApply_mem_of_checkSparseMat divH1_zero_mem divE 8 0 0 4 1 8 (by norm_num)
    (by simp [divE]) (by simp [divE]) (by simp [divE]) (by simp [divE]; ring)
    [(true, 21), (false, 21), (false, 21), (false, 21), (false, 3), (false, 4), (false, 4), (false, 4), (false, 6), (true, 7), (true, 8), (true, 9), (true, 10), (false, 10), (false, 10), (false, 10), (false, 14), (false, 15), (false, 15), (false, 15), (false, 17), (true, 18), (true, 19), (true, 20)] (by decide) hp

set_option maxRecDepth 8192 in
lemma divA_mem {p : ℝ × ℝ} (hp : p ∈ divH0) : matApply divA p ∈ divH1 :=
  matApply_mem_of_checkSparseMat divH1_zero_mem divA 8 0 4 4 1 8 (by norm_num)
    (by simp [divA]) (by simp [divA]) (by simp [divA]; ring) (by simp [divA]; ring)
    [(true, 0), (true, 1), (true, 2), (true, 3), (true, 4), (true, 5), (true, 6), (false, 6), (false, 10), (false, 10), (false, 10), (false, 10), (true, 11), (true, 12), (true, 13), (true, 14), (true, 15), (true, 16), (true, 17), (false, 17), (false, 21), (false, 21), (false, 21), (false, 21)] (by decide) hp

set_option maxRecDepth 8192 in
lemma divTp_mem {p : ℝ × ℝ} (hp : p ∈ divH1) : matApply divTp p ∈ divH1 :=
  matApply_mem_of_checkSparseMat divH1_zero_mem divTp 4 1 0 4 2 8 (by norm_num)
    (by simp [divTp]; ring) (by simp [divTp]) (by simp [divTp]) (by simp [divTp]; ring)
    [(false, 21), (false, 0), (false, 0), (false, 0), (false, 3), (false, 3), (false, 3), (false, 6), (false, 7), (false, 8), (false, 9), (false, 10), (false, 11), (false, 11), (false, 11), (false, 14), (false, 14), (false, 14), (false, 17), (false, 18), (false, 19), (false, 20)] (by decide) hp

set_option maxRecDepth 8192 in
lemma divTm_mem {p : ℝ × ℝ} (hp : p ∈ divH1) : matApply divTm p ∈ divH1 :=
  matApply_mem_of_checkSparseMat divH1_zero_mem divTm 4 (-1) 0 4 2 8 (by norm_num)
    (by simp [divTm]; ring) (by simp [divTm]) (by simp [divTm]) (by simp [divTm]; ring)
    [(false, 0), (false, 3), (false, 3), (false, 3), (false, 6), (false, 6), (false, 6), (false, 7), (false, 8), (false, 9), (false, 10), (false, 11), (false, 14), (false, 14), (false, 14), (false, 17), (false, 17), (false, 17), (false, 18), (false, 19), (false, 20), (false, 21)] (by decide) hp

set_option maxRecDepth 8192 in
lemma divS_mem {p : ℝ × ℝ} (hp : p ∈ divH1) : matApply divS p ∈ divH0 :=
  matApply_mem_of_checkSparseMat divH0_zero_mem divS 0 8 (-4) 4 1 8 (by norm_num)
    (by simp [divS]) (by simp [divS]) (by simp [divS]; ring) (by simp [divS]; ring)
    [(false, 19), (true, 22), (true, 23), (true, 0), (true, 1), (true, 2), (true, 3), (true, 4), (true, 5), (true, 6), (true, 7), (false, 7), (true, 10), (true, 11), (true, 12), (true, 13), (true, 14), (true, 15), (true, 16), (true, 17), (true, 18), (true, 19)] (by decide) hp

set_option maxRecDepth 8192 in
lemma divESE_mem {p : ℝ × ℝ} (hp : p ∈ divH1) : matApply divESE p ∈ divH0 :=
  matApply_mem_of_checkSparseMat divH0_zero_mem divESE 0 4 (-2) 1 3 8 (by norm_num)
    (by simp [divESE, divE, divS, Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [divESE, divE, divS, Matrix.mul_apply, Fin.sum_univ_two]; ring)
    (by simp [divESE, divE, divS, Matrix.mul_apply, Fin.sum_univ_two]; ring)
    (by simp [divESE, divE, divS, Matrix.mul_apply, Fin.sum_univ_two]; ring)
    [(false, 19), (true, 20), (true, 21), (false, 21), (false, 0), (false, 0), (false, 0), (false, 3), (false, 4), (false, 5), (false, 5), (false, 7), (true, 8), (true, 9), (false, 9), (false, 12), (false, 12), (false, 12), (false, 15), (false, 16), (false, 17), (false, 17)] (by decide) hp

set_option maxRecDepth 8192 in
lemma divASE_mem {p : ℝ × ℝ} (hp : p ∈ divH1) : matApply divASE p ∈ divH0 :=
  matApply_mem_of_checkSparseMat divH0_zero_mem divASE 0 4 (-2) 3 3 8 (by norm_num)
    (by simp [divASE, divA, divS, divE, Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [divASE, divA, divS, divE, Matrix.mul_apply, Fin.sum_univ_two]; ring)
    (by simp [divASE, divA, divS, divE, Matrix.mul_apply, Fin.sum_univ_two]; ring)
    (by simp [divASE, divA, divS, divE, Matrix.mul_apply, Fin.sum_univ_two]; ring)
    [(false, 19), (false, 0), (false, 0), (false, 0), (false, 3), (false, 3), (false, 3), (false, 4), (false, 5), (false, 7), (false, 7), (false, 7), (false, 12), (false, 12), (false, 12), (false, 15), (false, 15), (false, 15), (false, 16), (false, 17), (false, 19), (false, 19)] (by decide) hp

/-! ### Certified Coordinate Caps and Initial Triangle/Square Inclusions for `divsteps` -/

lemma divH1_snd_bound {p : ℝ × ℝ} (hp : p ∈ divH1) : |p.2| ≤ 1667847 := by
  refine abs_snd_le_of_mem_convexHull ?_ hp
  rintro _ ⟨v, hv, rfl⟩
  have hchk : divH1Verts.all (fun q =>
      decide (0 < polyLowerBound (subPoly [(0, 1667847)] q.2) ∧
              0 < polyLowerBound (addPoly [(0, 1667847)] q.2))) = true := by decide
  rw [List.all_eq_true] at hchk
  have hv' := hchk v hv
  simp only [decide_eq_true_eq] at hv'
  have h1 := evalS_pos_of_polyLowerBound_pos hv'.1
  have h2 := evalS_pos_of_polyLowerBound_pos hv'.2
  simp only [evalS_subPoly, evalS_addPoly, evalS, pow_zero, mul_one, add_zero] at h1 h2
  push_cast at h1 h2
  simp only [evalPt]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma divH0_snd_bound {p : ℝ × ℝ} (hp : p ∈ divH0) : |p.2| ≤ 1972689 := by
  refine abs_snd_le_of_mem_convexHull ?_ hp
  rintro _ ⟨v, hv, rfl⟩
  have hchk : divH0Verts.all (fun q =>
      decide (0 < polyLowerBound (subPoly [(0, 1972689)] q.2) ∧
              0 < polyLowerBound (addPoly [(0, 1972689)] q.2))) = true := by decide
  rw [List.all_eq_true] at hchk
  have hv' := hchk v hv
  simp only [decide_eq_true_eq] at hv'
  have h1 := evalS_pos_of_polyLowerBound_pos hv'.1
  have h2 := evalS_pos_of_polyLowerBound_pos hv'.2
  simp only [evalS_subPoly, evalS_addPoly, evalS, pow_zero, mul_one, add_zero] at h1 h2
  push_cast at h1 h2
  simp only [evalPt]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma divH1_coords_bound {p : ℝ × ℝ} (hp : p ∈ divH1) : |p.1| ≤ 2722847 ∧ |p.2| ≤ 2722847 := by
  refine abs_coords_le_of_mem_convexHull ?_ hp
  rintro _ ⟨v, hv, rfl⟩
  have hchk : divH1Verts.all (fun q =>
      decide (0 < polyLowerBound (subPoly [(0, 2722847)] q.1) ∧
              0 < polyLowerBound (addPoly [(0, 2722847)] q.1) ∧
              0 < polyLowerBound (subPoly [(0, 2722847)] q.2) ∧
              0 < polyLowerBound (addPoly [(0, 2722847)] q.2))) = true := by decide
  rw [List.all_eq_true] at hchk
  have hv' := hchk v hv
  simp only [decide_eq_true_eq] at hv'
  have hx1 := evalS_pos_of_polyLowerBound_pos hv'.1
  have hx2 := evalS_pos_of_polyLowerBound_pos hv'.2.1
  have hy1 := evalS_pos_of_polyLowerBound_pos hv'.2.2.1
  have hy2 := evalS_pos_of_polyLowerBound_pos hv'.2.2.2
  simp only [evalS_subPoly, evalS_addPoly, evalS, pow_zero, mul_one, add_zero] at hx1 hx2 hy1 hy2
  push_cast at hx1 hx2 hy1 hy2
  simp only [evalPt]
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

lemma divH1_tri_10 : ((400 * 1667847 : ℝ) / 407, 0) ∈ divH1 := by
  have h := mem_convexHull_of_checkSparsePoint divH1_zero_mem
    (q := ([(0, 667138800)], [])) (D := 407) (by norm_num)
    (isVert := false) (idx := 10) (by decide)
  change ((400 * 1667847 : ℝ) / 407, 0) ∈ convexHull ℝ (evalPt '' {p | p ∈ divH1Verts})
  convert h using 1
  ext
  · simp only [evalPt, evalS, pow_zero, mul_one, add_zero]; norm_num
  · simp only [evalPt, evalS, zero_div]

lemma divH1_tri_11 : ((400 * 1667847 : ℝ) / 407, (400 * 1667847 : ℝ) / 407) ∈ divH1 := by
  have h := mem_convexHull_of_checkSparsePoint divH1_zero_mem
    (q := ([(0, 667138800)], [(0, 667138800)])) (D := 407) (by norm_num)
    (isVert := false) (idx := 14) (by decide)
  change ((400 * 1667847 : ℝ) / 407, (400 * 1667847 : ℝ) / 407) ∈ convexHull ℝ (evalPt '' {p | p ∈ divH1Verts})
  convert h using 1
  ext
  · simp only [evalPt, evalS, pow_zero, mul_one, add_zero]; norm_num
  · simp only [evalPt, evalS, pow_zero, mul_one, add_zero]; norm_num

lemma divH1_sq_01 : (0, (1000 * 1667847 : ℝ) / 1233) ∈ divH1 := by
  have h := mem_convexHull_of_checkSparsePoint divH1_zero_mem
    (q := ([], [(0, 1667847000)])) (D := 1233) (by norm_num)
    (isVert := false) (idx := 17) (by decide)
  change (0, (1000 * 1667847 : ℝ) / 1233) ∈ convexHull ℝ (evalPt '' {p | p ∈ divH1Verts})
  convert h using 1
  ext
  · simp only [evalPt, evalS, zero_div]
  · simp only [evalPt, evalS, pow_zero, mul_one, add_zero]; norm_num

end SafeGCD
