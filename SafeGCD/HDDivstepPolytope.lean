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
# Compact Exact-Integer Polyhedral Certificate for `hddivsteps` (`α = 3701 / 5000`)

Constructs centrally symmetric 52-vertex exact-integer invariant polygons `hdH12` (`δ = +1/2`)
and `hdHm12` (`δ = -1/2`) at rational contraction rate `hdAlpha = 3701 / 5000 = 0.7402`.
All eight reduced matrix inclusions (`S`, `Tp`, `Tm`, `E`, `A`, `SE`, `ESE²`, `ASE²`), the
coordinate bound `|g| ≤ 100000` on `hdH12`, and the initial triangle inclusion
`C_tri ≤ 1102 / 1000` are verified purely by kernel reduction (`decide`, zero extra axioms).
-/

@[expose] public section

namespace SafeGCD

/-- Certified rational contraction rate for `hddivsteps`: `3701 / 5000 = 0.7402`. -/
noncomputable def hdAlpha : ℝ := 3701 / 5000

/-- Reciprocal `1 / hdAlpha = 5000 / 3701`. -/
noncomputable def hdR : ℝ := 5000 / 3701

/-- Embed an integer lattice point into `ℝ × ℝ`. -/
def intPt (p : ℤ × ℤ) : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))

/-- Exact 2D integer determinant. -/
def det2Int (a b : ℤ × ℤ) : ℤ := a.1 * b.2 - a.2 * b.1

/-- Check via exact integer Cramer inequalities that `(qx / D, qy / D)` lies in `conv(0, a, b)`. -/
def checkSectorInt (qx qy D : ℤ) (a b : ℤ × ℤ) : Bool :=
  let detV := det2Int a b
  let d1 := det2Int (qx, qy) b
  let d2 := det2Int a (qx, qy)
  decide (0 < detV ∧ 0 ≤ d1 ∧ 0 ≤ d2 ∧ d1 + d2 ≤ D * detV)

/-- Verify a point `(qx / D, qy / D)` at a witnessed sector index `idx` of `verts`. -/
def checkPointAtSector (qx qy D : ℤ) (verts : List (ℤ × ℤ)) (idx : ℕ) : Bool :=
  match verts[idx]?, verts[(idx + 1) % verts.length]? with
  | some a, some b => checkSectorInt qx qy D a b
  | _, _ => false

/-- Verify a scaled integer matrix inclusion `src → dst` against witnessed sector indices. -/
def checkMatWitness (m00 m01 m10 m11 D : ℤ) (src dst : List (ℤ × ℤ)) (secs : List ℕ) : Bool :=
  decide (src.length = secs.length) &&
  (src.zip secs).all fun (p, idx) =>
    checkPointAtSector (m00 * p.1 + m01 * p.2) (m10 * p.1 + m11 * p.2) D dst idx

/-- 52 exact integer vertices of `H_{1/2}` (scaled so `max |g| = 100000`). -/
def hdH12Verts : List (ℤ × ℤ) := [
  (-135102, -24099), (-133652, -33187), (-121975, -60781), (-120990, -62521),
  (-114736, -71086), (-111378, -74607), (-93975, -88765), (-88979, -91960),
  (-77722, -97152), (-67266, -99763), (-64325, -100000), (-49798, -98926),
  (-45777, -98127), (-24275, -93055), (-14479, -90332), (29658, -76218),
  (40919, -72165), (63035, -63035), (79991, -54555), (83952, -52170),
  (99884, -40388), (103480, -37127), (113386, -26508), (119787, -17968),
  (123006, -10717), (134782, 21952), (135102, 24099), (133652, 33187),
  (121975, 60781), (120990, 62521), (114736, 71086), (111378, 74607),
  (93975, 88765), (88979, 91960), (77722, 97152), (67266, 99763),
  (64325, 100000), (49798, 98926), (45777, 98127), (24275, 93055),
  (14479, 90332), (-29658, 76218), (-40919, 72165), (-63035, 63035),
  (-79991, 54555), (-83952, 52170), (-99884, 40388), (-103480, 37127),
  (-113386, 26508), (-119787, 17968), (-123006, 10717), (-134782, -21952)
]

/-- 52 exact integer vertices of `H_{-1/2}`. -/
def hdHm12Verts : List (ℤ × ℤ) := [
  (-91263, 13074), (-90283, 305), (-89554, -2999), (-84925, -20308),
  (-82440, -28006), (-69559, -61846), (-65860, -70274), (-57528, -86292),
  (-49789, -97896), (-47612, -100424), (-36859, -109587), (-33884, -111380),
  (-24192, -115576), (-16398, -117521), (-9781, -117150), (20034, -112989),
  (21993, -112302), (30287, -106831), (52073, -87754), (59208, -80761),
  (62140, -77231), (73932, -59789), (76593, -54962), (83926, -39242),
  (88664, -26599), (91047, -15865), (91263, -13074), (90283, -305),
  (89554, 2999), (84925, 20308), (82440, 28006), (69559, 61846),
  (65860, 70274), (57528, 86292), (49789, 97896), (47612, 100424),
  (36859, 109587), (33884, 111380), (24192, 115576), (16398, 117521),
  (9781, 117150), (-20034, 112989), (-21993, 112302), (-30287, 106831),
  (-52073, 87754), (-59208, 80761), (-62140, 77231), (-73932, 59789),
  (-76593, 54962), (-83926, 39242), (-88664, 26599), (-91047, 15865)
]

/-- Real convex hull `H_{1/2}` (unnormalized, `max |g| = 100000`). -/
def hdH12 : Set (ℝ × ℝ) := convexHull ℝ (intPt '' {p | p ∈ hdH12Verts})

/-- Real convex hull `H_{-1/2}`. -/
def hdHm12 : Set (ℝ × ℝ) := convexHull ℝ (intPt '' {p | p ∈ hdHm12Verts})

lemma hdH12_zero_mem : (0 : ℝ × ℝ) ∈ hdH12 := by
  refine zero_mem_convexHull_of_symm (v := intPt (-135102, -24099)) ?_ ?_
  · exact ⟨(-135102, -24099), by decide, rfl⟩
  · refine ⟨(135102, 24099), by decide, ?_⟩
    ext <;> simp [intPt]

lemma hdHm12_zero_mem : (0 : ℝ × ℝ) ∈ hdHm12 := by
  refine zero_mem_convexHull_of_symm (v := intPt (-91263, 13074)) ?_ ?_
  · exact ⟨(-91263, 13074), by decide, rfl⟩
  · refine ⟨(91263, -13074), by decide, ?_⟩
    ext <;> simp [intPt]

lemma mem_convexHull_of_checkPointAtSector {verts : List (ℤ × ℤ)}
    (h0 : (0 : ℝ × ℝ) ∈ convexHull ℝ (intPt '' {p | p ∈ verts}))
    {qx qy D : ℤ} (hD : 0 < D) {idx : ℕ}
    (hchk : checkPointAtSector qx qy D verts idx = true) :
    ((qx : ℝ) / (D : ℝ), (qy : ℝ) / (D : ℝ)) ∈ convexHull ℝ (intPt '' {p | p ∈ verts}) := by
  unfold checkPointAtSector at hchk
  cases ha : verts[idx]? with
  | none => simp [ha] at hchk
  | some a =>
    cases hb : verts[(idx + 1) % verts.length]? with
    | none => simp [ha, hb] at hchk
    | some b =>
      simp only [ha, hb, checkSectorInt, decide_eq_true_eq] at hchk
      rcases hchk with ⟨hdet, hd1, hd2, hsum⟩
      have ha_mem : intPt a ∈ convexHull ℝ (intPt '' {p | p ∈ verts}) :=
        subset_convexHull ℝ _ ⟨a, List.mem_of_getElem? ha, rfl⟩
      have hb_mem : intPt b ∈ convexHull ℝ (intPt '' {p | p ∈ verts}) :=
        subset_convexHull ℝ _ ⟨b, List.mem_of_getElem? hb, rfl⟩
      have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
      have hdetR : (0 : ℝ) < det2 (intPt a) (intPt b) := by
        have : (0 : ℝ) < ((det2Int a b : ℤ) : ℝ) := by exact_mod_cast hdet
        simpa [det2, det2Int, intPt] using this
      have hd1R : (0 : ℝ) ≤ det2 ((qx : ℝ) / (D : ℝ), (qy : ℝ) / (D : ℝ)) (intPt b) := by
        have h1 : (0 : ℝ) ≤ ((det2Int (qx, qy) b : ℤ) : ℝ) := by exact_mod_cast hd1
        have heq : det2 ((qx : ℝ) / (D : ℝ), (qy : ℝ) / (D : ℝ)) (intPt b) =
            ((det2Int (qx, qy) b : ℤ) : ℝ) / (D : ℝ) := by
          simp only [det2, det2Int, intPt]; push_cast; ring
        rw [heq]
        exact div_nonneg h1 hDR.le
      have hd2R : (0 : ℝ) ≤ det2 (intPt a) ((qx : ℝ) / (D : ℝ), (qy : ℝ) / (D : ℝ)) := by
        have h2 : (0 : ℝ) ≤ ((det2Int a (qx, qy) : ℤ) : ℝ) := by exact_mod_cast hd2
        have heq : det2 (intPt a) ((qx : ℝ) / (D : ℝ), (qy : ℝ) / (D : ℝ)) =
            ((det2Int a (qx, qy) : ℤ) : ℝ) / (D : ℝ) := by
          simp only [det2, det2Int, intPt]; push_cast; ring
        rw [heq]
        exact div_nonneg h2 hDR.le
      have hsumR : det2 ((qx : ℝ) / (D : ℝ), (qy : ℝ) / (D : ℝ)) (intPt b) +
          det2 (intPt a) ((qx : ℝ) / (D : ℝ), (qy : ℝ) / (D : ℝ)) ≤
          det2 (intPt a) (intPt b) := by
        have hs : ((det2Int (qx, qy) b + det2Int a (qx, qy) : ℤ) : ℝ) ≤
            ((D * det2Int a b : ℤ) : ℝ) := by exact_mod_cast hsum
        have hL : det2 ((qx : ℝ) / (D : ℝ), (qy : ℝ) / (D : ℝ)) (intPt b) +
            det2 (intPt a) ((qx : ℝ) / (D : ℝ), (qy : ℝ) / (D : ℝ)) =
            ((det2Int (qx, qy) b + det2Int a (qx, qy) : ℤ) : ℝ) / (D : ℝ) := by
          simp only [det2, det2Int, intPt]; push_cast; ring
        have hR : ((D * det2Int a b : ℤ) : ℝ) / (D : ℝ) = det2 (intPt a) (intPt b) := by
          simp only [det2, det2Int, intPt]; push_cast; field_simp [hDR.ne']
        rw [hL, ← hR]
        exact div_le_div_of_nonneg_right hs hDR.le
      exact mem_convexHull_of_cramer h0 ha_mem hb_mem hdetR hd1R hd2R hsumR

lemma matApply_mem_of_checkMatWitness {src dst : List (ℤ × ℤ)}
    (h0 : (0 : ℝ × ℝ) ∈ convexHull ℝ (intPt '' {p | p ∈ dst}))
    (M : Matrix (Fin 2) (Fin 2) ℝ) (m00 m01 m10 m11 D : ℤ) (hD : 0 < D)
    (hm00 : M 0 0 = (m00 : ℝ) / (D : ℝ)) (hm01 : M 0 1 = (m01 : ℝ) / (D : ℝ))
    (hm10 : M 1 0 = (m10 : ℝ) / (D : ℝ)) (hm11 : M 1 1 = (m11 : ℝ) / (D : ℝ))
    (secs : List ℕ) (hchk : checkMatWitness m00 m01 m10 m11 D src dst secs = true)
    {p : ℝ × ℝ} (hp : p ∈ convexHull ℝ (intPt '' {q | q ∈ src})) :
    matApply M p ∈ convexHull ℝ (intPt '' {q | q ∈ dst}) := by
  refine matApply_mem_convexHull_of_verts M ?_ hp
  rintro _ ⟨v, hv, rfl⟩
  simp only [checkMatWitness, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨hlen, hall⟩
  obtain ⟨i, hi, hvi⟩ := List.getElem_of_mem hv
  have his : i < secs.length := by omega
  have hmem_zip : (v, secs[i]) ∈ src.zip secs := by
    rw [← hvi]
    have hidx : i < (src.zip secs).length := by simp [List.length_zip, hlen]; omega
    have hz := List.getElem_mem (l := src.zip secs) (n := i) hidx
    simpa [List.getElem_zip] using hz
  have hpt := hall (v, secs[i]) hmem_zip
  have hmem := mem_convexHull_of_checkPointAtSector h0 hD hpt
  convert hmem using 1
  ext
  · simp only [matApply, intPt, hm00, hm01]; push_cast; ring
  · simp only [matApply, intPt, hm10, hm11]; push_cast; ring

/-! ### The Eight Certified Matrix Inclusions for `hddivsteps` -/

noncomputable def hdE : Matrix (Fin 2) (Fin 2) ℝ := !![hdR, 0; 0, hdR / 2]
noncomputable def hdS : Matrix (Fin 2) (Fin 2) ℝ := !![0, hdR; -hdR / 2, hdR / 2]
noncomputable def hdA : Matrix (Fin 2) (Fin 2) ℝ := !![hdR, 0; hdR / 2, hdR / 2]
noncomputable def hdTp : Matrix (Fin 2) (Fin 2) ℝ := !![hdR ^ 2 / 2, hdR ^ 2 / 16; 0, hdR ^ 2 / 2]
noncomputable def hdTm : Matrix (Fin 2) (Fin 2) ℝ := !![hdR ^ 2 / 2, -hdR ^ 2 / 16; 0, hdR ^ 2 / 2]
noncomputable def hdSE : Matrix (Fin 2) (Fin 2) ℝ := hdS * hdE
noncomputable def hdESE2 : Matrix (Fin 2) (Fin 2) ℝ := hdE * hdS * hdE * hdE
noncomputable def hdASE2 : Matrix (Fin 2) (Fin 2) ℝ := hdA * hdS * hdE * hdE

lemma hdS_mem {p : ℝ × ℝ} (hp : p ∈ hdH12) : matApply hdS p ∈ hdH12 :=
  matApply_mem_of_checkMatWitness hdH12_zero_mem hdS (0) (5000) (-2500) (2500) (3701)
    (by norm_num)
    (by simp [hdS, hdR])
    (by simp only [hdS, hdR, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)
    (by simp only [hdS, hdR, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)
    (by simp only [hdS, hdR, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_one]; norm_num)
    [41, 42, 45, 45, 47, 47, 50, 50, 50, 51, 51, 0, 1, 1, 1, 5, 5, 6, 7, 8, 10, 10, 12, 12, 13, 14, 15, 16, 19, 19, 21, 21, 24, 24, 24, 25, 25, 26, 27, 27, 27, 31, 31, 32, 33, 34, 36, 36, 38, 38, 39, 40] (by decide) hp

lemma hdTp_mem {p : ℝ × ℝ} (hp : p ∈ hdH12) : matApply hdTp p ∈ hdH12 :=
  matApply_mem_of_checkMatWitness hdH12_zero_mem hdTp (12500000) (1562500) (0) (12500000) (13697401)
    (by norm_num)
    (by simp only [hdTp, hdR, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero]; norm_num)
    (by simp only [hdTp, hdR, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)
    (by simp [hdTp, hdR])
    (by simp only [hdTp, hdR, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_one]; norm_num)
    [51, 0, 1, 1, 3, 3, 5, 5, 7, 8, 8, 10, 10, 12, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 27, 29, 29, 31, 31, 33, 34, 34, 36, 36, 38, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50] (by decide) hp

lemma hdTm_mem {p : ℝ × ℝ} (hp : p ∈ hdH12) : matApply hdTm p ∈ hdH12 :=
  matApply_mem_of_checkMatWitness hdH12_zero_mem hdTm (12500000) (-1562500) (0) (12500000) (13697401)
    (by norm_num)
    (by simp only [hdTm, hdR, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero]; norm_num)
    (by simp only [hdTm, hdR, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)
    (by simp [hdTm, hdR])
    (by simp only [hdTm, hdR, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_one]; norm_num)
    [0, 1, 3, 3, 5, 5, 7, 7, 8, 10, 10, 12, 12, 14, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 29, 31, 31, 33, 33, 34, 36, 36, 38, 38, 40, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51] (by decide) hp

lemma hdE_mem {p : ℝ × ℝ} (hp : p ∈ hdHm12) : matApply hdE p ∈ hdH12 :=
  matApply_mem_of_checkMatWitness hdH12_zero_mem hdE (5000) (0) (0) (2500) (3701)
    (by norm_num)
    (by simp only [hdE, hdR, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero]; norm_num)
    (by simp [hdE, hdR])
    (by simp [hdE, hdR])
    (by simp only [hdE, hdR, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_one]; norm_num)
    [50, 50, 50, 50, 51, 1, 3, 5, 6, 7, 9, 10, 12, 12, 13, 14, 15, 15, 17, 18, 18, 19, 20, 21, 23, 24, 24, 24, 24, 24, 25, 27, 29, 31, 32, 33, 35, 36, 38, 38, 39, 40, 41, 41, 43, 44, 44, 45, 46, 47, 49, 50] (by decide) hp

lemma hdA_mem {p : ℝ × ℝ} (hp : p ∈ hdHm12) : matApply hdA p ∈ hdH12 :=
  matApply_mem_of_checkMatWitness hdH12_zero_mem hdA (5000) (0) (2500) (2500) (3701)
    (by norm_num)
    (by simp only [hdA, hdR, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero]; norm_num)
    (by simp [hdA, hdR])
    (by simp only [hdA, hdR, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)
    (by simp only [hdA, hdR, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_one]; norm_num)
    [1, 2, 2, 4, 5, 5, 7, 8, 8, 10, 11, 11, 12, 13, 14, 15, 15, 16, 21, 22, 23, 24, 24, 27, 27, 27, 27, 28, 28, 30, 31, 31, 33, 34, 34, 36, 37, 37, 38, 39, 40, 41, 41, 42, 47, 48, 49, 50, 50, 1, 1, 1] (by decide) hp

lemma hdSE_mem {p : ℝ × ℝ} (hp : p ∈ hdH12) : matApply hdSE p ∈ hdHm12 :=
  matApply_mem_of_checkMatWitness hdHm12_zero_mem hdSE (0) (12500000) (-12500000) (6250000) (13697401)
    (by norm_num)
    (by simp [hdSE, hdS, hdE, hdR, Matrix.mul_apply, Fin.sum_univ_two])
    (by simp only [hdSE, hdS, hdE, hdR, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)
    (by simp only [hdSE, hdS, hdE, hdR, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)
    (by simp only [hdSE, hdS, hdE, hdR, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)
    [42, 43, 44, 44, 46, 46, 48, 48, 49, 50, 0, 0, 2, 3, 3, 5, 5, 6, 8, 8, 9, 11, 11, 12, 14, 15, 16, 17, 18, 18, 20, 20, 22, 22, 23, 24, 26, 26, 28, 29, 29, 31, 31, 32, 34, 34, 35, 37, 37, 38, 40, 41] (by decide) hp

lemma hdESE2_mem {p : ℝ × ℝ} (hp : p ∈ hdH12) : matApply hdESE2 p ∈ hdHm12 :=
  matApply_mem_of_checkMatWitness hdHm12_zero_mem hdESE2 (0) (156250000000000) (-156250000000000) (39062500000000) (187618794154801)
    (by norm_num)
    (by simp [hdESE2, hdE, hdS, hdR, Matrix.mul_apply, Fin.sum_univ_two])
    (by simp only [hdESE2, hdE, hdS, hdR, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)
    (by simp only [hdESE2, hdE, hdS, hdR, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)
    (by simp only [hdESE2, hdE, hdS, hdR, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)
    [41, 42, 43, 44, 44, 45, 47, 48, 48, 49, 49, 50, 50, 0, 2, 4, 4, 6, 7, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 18, 19, 21, 22, 22, 23, 23, 24, 24, 26, 28, 30, 30, 32, 33, 33, 35, 36, 37, 38, 39, 40] (by decide) hp

lemma hdASE2_mem {p : ℝ × ℝ} (hp : p ∈ hdH12) : matApply hdASE2 p ∈ hdHm12 :=
  matApply_mem_of_checkMatWitness hdHm12_zero_mem hdASE2 (0) (156250000000000) (-156250000000000) (117187500000000) (187618794154801)
    (by norm_num)
    (by simp [hdASE2, hdA, hdS, hdE, hdR, Matrix.mul_apply, Fin.sum_univ_two])
    (by simp only [hdASE2, hdA, hdS, hdE, hdR, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)
    (by simp only [hdASE2, hdA, hdS, hdE, hdR, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)
    (by simp only [hdASE2, hdA, hdS, hdE, hdR, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)
    [42, 43, 45, 46, 46, 47, 49, 50, 0, 2, 2, 3, 3, 4, 4, 6, 6, 7, 9, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 20, 21, 23, 24, 26, 28, 28, 29, 29, 30, 30, 32, 32, 33, 35, 35, 36, 37, 38, 39, 40, 41] (by decide) hp

lemma hdH12_snd_bound {p : ℝ × ℝ} (hp : p ∈ hdH12) : |p.2| ≤ 100000 := by
  refine abs_snd_le_of_mem_convexHull ?_ hp
  rintro _ ⟨v, hv, rfl⟩
  have hchk : hdH12Verts.all (fun q => decide (-100000 ≤ q.2 ∧ q.2 ≤ 100000)) = true := by decide
  rw [List.all_eq_true] at hchk
  have hv' := hchk v hv
  simp only [decide_eq_true_eq] at hv'
  have h1 : (-100000 : ℝ) ≤ (v.2 : ℝ) := by exact_mod_cast hv'.1
  have h2 : (v.2 : ℝ) ≤ 100000 := by exact_mod_cast hv'.2
  exact abs_le.mpr ⟨h1, h2⟩

lemma hdH12_tri_10 : ((100000000 : ℝ) / 1102, 0) ∈ hdH12 := by
  have h := mem_convexHull_of_checkPointAtSector hdH12_zero_mem (qx := 100000000) (qy := 0) (D := 1102)
    (by norm_num) (idx := 24) (by decide)
  simpa [hdH12] using h

lemma hdH12_tri_11 : ((100000000 : ℝ) / 1102, (100000000 : ℝ) / 1102) ∈ hdH12 := by
  have h := mem_convexHull_of_checkPointAtSector hdH12_zero_mem (qx := 100000000) (qy := 100000000) (D := 1102)
    (by norm_num) (idx := 32) (by decide)
  simpa [hdH12] using h

end SafeGCD
