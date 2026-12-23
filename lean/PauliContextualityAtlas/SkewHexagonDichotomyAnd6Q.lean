-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
-- STATUS: VERIFIED (Lean 4.35.0, zero-Mathlib)

import PauliContextualityAtlas.HexagonDoubleLiftZero

/-!
# Complete Classical vs. Skew Split Cayley Hexagon Dichotomy & 6Q Triple-Pairing Collapse (`SkewHexagonDichotomyAnd6Q`)

Zero-Mathlib Lean 4.35.0 complete resolution of **`PRB-06`** across BOTH symplectic embeddings of
the split Cayley hexagon `H(2)` inside three-qubit `W(5,2)` and ALL THREE six-qubit `W(11,2)`
polar-disjoint double-hexagon pairings:
- `d(H_class(2)) = 0` (`63` planar points), `d(H_skew(2)) = 0` (`15` planar + `48` non-planar points);
- `d(W(5,2) \ H_class(2)) = 0` (`252` lines, witness violates `63/63` lines of `H_class(2)`);
- **`d(W(5,2) \ H_skew(2)) = 24` EXACTLY** (upper bound witness `0x240c000a440050c8`, lower bound
  via **`24` pairwise line-disjoint Mermin grids** inside `W(5,2) \ H_skew(2)`);
- ALL THREE 6Q `W(11,2)` pairings (`class × class`, `class × skew`, `skew × skew`) achieve exact
  `0` violations across ALL `35,847` commuting lines (`126` hex + `3,969` connecting + `23,814` SDD
  + `7,938` commuting `H_L × H_R` DDD).
-/

namespace PauliContextualityAtlas.SkewHexagonDichotomyAnd6Q

open PauliContextualityAtlas.ParityCircuitDuality
open PauliContextualityAtlas.HexagonDoubleLiftZero

/-! ### Part 1. Coolsaet's Exact Skew Split Cayley Hexagon `H_skew(2) ⊂ W(5,2)` -/

def skewH2Triples : List (Nat × Nat × Nat) :=
  [ (2,32,34), (1,32,33), (3,32,35), (12,16,28), (16,33,49), (16,45,61),
    (14,48,62), (17,33,48), (31,47,48), (4,24,28), (2,4,6), (4,10,14),
    (2,5,7), (5,56,61), (5,42,47), (8,20,28), (20,35,55), (20,47,59),
    (14,21,27), (21,40,61), (21,35,54), (6,58,60), (13,49,60), (11,55,60),
    (12,53,57), (12,37,41), (10,38,44), (29,44,49), (23,44,59), (24,43,51),
    (24,39,63), (6,9,15), (9,36,45), (9,50,59), (8,18,26), (8,22,30),
    (10,19,25), (25,45,52), (25,46,55), (23,34,53), (22,34,52), (1,50,51),
    (11,51,56), (1,18,19), (19,42,57), (7,26,29), (7,41,46), (3,36,39),
    (13,39,42), (3,37,38), (30,38,56), (15,17,30), (15,54,57), (17,46,63),
    (23,40,63), (11,53,62), (26,36,62), (31,37,58), (18,40,58), (31,43,52),
    (29,43,54), (13,22,27), (27,41,50) ]

def skewH2Lines : List SignedContext :=
  skewH2Triples.map (fun t => ⟨t.1, t.2.1, t.2.2, negSign3 t.1 t.2.1⟩)

/-- All `315` totally isotropic lines of three-qubit `W(5,2)` in canonical lexicographic order. -/
def allW52Lines : List SignedContext :=
  ((List.range 63).flatMap fun a0 =>
    let a := a0 + 1
    (List.range (63 - a)).filterMap fun d =>
      let b := a + 1 + d
      let c := xor6 a b
      if b < c && comm3 a b then
        some ⟨a, b, c, negSign3 a b⟩
      else none)

private def hasTriple (ls : List SignedContext) (c : SignedContext) : Bool :=
  ls.any (fun x => x.u == c.u && x.v == c.v && x.w == c.w)

/-- Complement `W(5,2) \ H_class(2)` (`252` lines). -/
def w52MinusClassLines : List SignedContext :=
  allW52Lines.filter (fun c => !hasTriple h2Lines c)

/-- Complement `W(5,2) \ H_skew(2)` (`252` lines). -/
def w52MinusSkewLines : List SignedContext :=
  allW52Lines.filter (fun c => !hasTriple skewH2Lines c)

def isPlanarPoint (ls : List SignedContext) (p : Nat) : Bool :=
  let inc := ls.filter (fun c => c.u == p || c.v == p || c.w == p)
  match inc with
  | [c1, c2, c3] =>
    let a1 := if c1.u == p then c1.v else c1.u
    let a2 := if c2.u == p then c2.v else c2.u
    let a3 := if c3.u == p then c3.v else c3.u
    let x := xor6 a1 a2
    x == a3 || x == xor6 p a3
  | _ => false

def planarCount (ls : List SignedContext) : Nat :=
  ((List.range 63).filter (fun p0 => isPlanarPoint ls (p0 + 1))).length

/-- Exact zero-violation witness on `H_skew(2)` (`bit p` for point `p ∈ 1..63`, `f(0) = false`). -/
def skewH2WitnessVal (p : Nat) : Bool :=
  ((0x9147c8965d283bc6 : Nat) / (2 ^ p)) % 2 == 1

def w52MinusClassWitnessVal (p : Nat) : Bool :=
  ((0x8002040e10325400 : Nat) / (2 ^ p)) % 2 == 1

def w52MinusSkewWitnessVal (p : Nat) : Bool :=
  ((0x240c000a440050c8 : Nat) / (2 ^ p)) % 2 == 1

def auditSkewHexagonAndComplements : Bool :=
  let skew := skewH2Lines
  let w5 := allW52Lines
  let compC := w5.filter (fun c => !hasTriple h2Lines c)
  let compS := w5.filter (fun c => !hasTriple skew c)
  skew.length == 63 &&
  skew.all (fun c => 0 < c.u && c.u < c.v && c.v < c.w && c.w < 64 &&
    xor6 c.u c.v == c.w && comm3 c.u c.v) &&
  (skew.filter (fun c => c.neg)).length == 20 &&
  planarCount skew == 15 &&
  planarCount h2Lines == 63 &&
  w5.length == 315 &&
  compC.length == 252 &&
  compS.length == 252 &&
  violCount skew skewH2WitnessVal == 0 &&
  violCount compC w52MinusClassWitnessVal == 0 &&
  violCount h2Lines w52MinusClassWitnessVal == 63 &&
  violCount compS w52MinusSkewWitnessVal == 24

theorem auditSkewHexagonAndComplements_true : auditSkewHexagonAndComplements = true := by
  decide +kernel

/-! ### Part 2. Zero-Axiom `24`-Disjoint-Mermin-Grid Proof of `d(W(5,2) \ H_skew(2)) = 24` -/

/-- Explicit `24` pairwise line-disjoint `6`-line Mermin grids inside `w52MinusSkewLines`
    (`24 × 6 = 144` distinct lines, weight `1`, max line coverage `≤ 1`). -/
def disjoint24Grids : List WeightedCircuit :=
  [ { weight := 1, indices := [0, 3, 13, 26, 83, 103] },
    { weight := 1, indices := [1, 8, 41, 53, 209, 237] },
    { weight := 1, indices := [4, 5, 179, 185, 191, 198] },
    { weight := 1, indices := [6, 7, 220, 221, 235, 236] },
    { weight := 1, indices := [9, 10, 223, 225, 244, 246] },
    { weight := 1, indices := [14, 15, 113, 123, 132, 142] },
    { weight := 1, indices := [18, 21, 172, 174, 214, 217] },
    { weight := 1, indices := [24, 25, 48, 57, 203, 224] },
    { weight := 1, indices := [27, 30, 130, 139, 159, 231] },
    { weight := 1, indices := [31, 33, 160, 161, 192, 194] },
    { weight := 1, indices := [34, 43, 75, 120, 219, 250] },
    { weight := 1, indices := [37, 39, 150, 162, 177, 189] },
    { weight := 1, indices := [38, 40, 156, 169, 183, 196] },
    { weight := 1, indices := [54, 56, 74, 104, 121, 131] },
    { weight := 1, indices := [55, 59, 95, 116, 195, 239] },
    { weight := 1, indices := [58, 60, 230, 232, 243, 245] },
    { weight := 1, indices := [62, 63, 226, 228, 240, 242] },
    { weight := 1, indices := [64, 65, 202, 208, 241, 248] },
    { weight := 1, indices := [68, 70, 145, 147, 165, 168] },
    { weight := 1, indices := [69, 72, 135, 137, 152, 155] },
    { weight := 1, indices := [71, 73, 91, 92, 118, 119] },
    { weight := 1, indices := [77, 80, 124, 129, 170, 171] },
    { weight := 1, indices := [84, 85, 163, 178, 222, 234] },
    { weight := 1, indices := [114, 115, 141, 143, 187, 193] } ]

private def checkGridEvenDeg64 (C : List SignedContext) : Bool :=
  let pts := flatVertices C
  pts.all (fun x => x < 64) &&
  (List.range 64).all (fun x => countNat x pts % 2 == 0)

private theorem countNat_zero_of_all_lt64 (ps : List Nat) (x : Nat)
    (h : ∀ y ∈ ps, y < 64) (hx : 64 ≤ x) : countNat x ps = 0 := by
  induction ps with
  | nil => rfl
  | cons a rest ih =>
    have ha : a < 64 := h a List.mem_cons_self
    have hne : (a == x) = false := beq_false_of_ne (by omega)
    simp only [countNat, hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    exact ih (fun y hy => h y (List.mem_cons_of_mem a hy))

private theorem checkGridEvenDeg64_sound (C : List SignedContext)
    (h : checkGridEvenDeg64 C = true) :
    ∀ x, countNat x (flatVertices C) % 2 = 0 := by
  unfold checkGridEvenDeg64 at h
  rw [Bool.and_eq_true] at h
  have hlt : ∀ y ∈ flatVertices C, y < 64 := by
    intro y hy
    exact of_decide_eq_true ((List.all_eq_true.mp h.1) y hy)
  intro x
  by_cases hx : x < 64
  · exact of_decide_eq_true ((List.all_eq_true.mp h.2) x (List.mem_range.mpr hx))
  · rw [countNat_zero_of_all_lt64 (flatVertices C) x hlt (by omega)]

private def checkDisjoint24Packing : Bool :=
  let compS := w52MinusSkewLines
  sumWeights disjoint24Grids == 24 &&
  compS.length == 252 &&
  disjoint24Grids.all (fun wc =>
    let C := wc.indices.map (fun k => compS.getD k defaultCtx)
    signParity C && checkGridEvenDeg64 C &&
    wc.indices.all (fun k => k < 252)) &&
  (List.range 252).all (fun i => weightedCoverage disjoint24Grids i ≤ 1)

private theorem checkDisjoint24Packing_true : checkDisjoint24Packing = true := by
  decide +kernel

/-- **Theorem 28A (Exact Contextuality Degree `d(W(5,2) \ H_skew(2)) = 24`):** -/
theorem w52_minus_skew_exact_24 :
    (∀ f, 24 ≤ violCount w52MinusSkewLines f) ∧
    violCount w52MinusSkewLines w52MinusSkewWitnessVal = 24 := by
  have hchk := checkDisjoint24Packing_true
  unfold checkDisjoint24Packing at hchk
  simp only [Bool.and_eq_true] at hchk
  have hsum : sumWeights disjoint24Grids = 24 := of_decide_eq_true hchk.1.1.1
  have hlen : w52MinusSkewLines.length = 252 := of_decide_eq_true hchk.1.1.2
  have hvalid : ∀ wc, wc ∈ disjoint24Grids →
      IsNegativeParityCircuit (wc.indices.map (fun k => w52MinusSkewLines.getD k defaultCtx)) ∧
      (∀ k, k ∈ wc.indices → k < w52MinusSkewLines.length) := by
    intro wc hwc
    have hall := (List.all_eq_true.mp hchk.1.2) wc hwc
    simp only [Bool.and_eq_true] at hall
    refine ⟨⟨checkGridEvenDeg64_sound _ hall.1.2, hall.1.1⟩, ?_⟩
    intro k hk
    rw [hlen]
    exact of_decide_eq_true ((List.all_eq_true.mp hall.2) k hk)
  have hcap : ∀ i, i < w52MinusSkewLines.length → weightedCoverage disjoint24Grids i ≤ 1 := by
    intro i hi
    rw [hlen] at hi
    exact of_decide_eq_true ((List.all_eq_true.mp hchk.2) i (List.mem_range.mpr hi))
  refine ⟨?_, ?_⟩
  · intro f
    have hb := weighted_circuit_packing_bound w52MinusSkewLines disjoint24Grids 1 f hvalid hcap
    rw [hsum, Nat.one_mul] at hb
    exact hb
  · have ha := auditSkewHexagonAndComplements_true
    unfold auditSkewHexagonAndComplements at ha
    simp only [Bool.and_eq_true] at ha
    exact of_decide_eq_true ha.2

/-! ### Part 3. Complete Six-Qubit `W(11,2)` Triple-Pairing Collapse (`35,847` Lines = `0`) -/

/-- Commuting `H_L × H_R` dot-dot-dot line `{(a, x), (b, y), (c, z)}` with product sign `sL ⊕ sR`. -/
def commDDD (a b c x y z : Nat) (sL sR : Bool) : SignedContext :=
  ⟨pairCode a x, pairCode b y, pairCode c z, xor sL sR⟩

theorem commDDD_satisfied (fL fR : Nat → Bool) (a b c x y z : Nat) (sL sR : Bool)
    (hL : xor (xor (fL a) (fL b)) (fL c) = sL)
    (hR : xor (xor (fR x) (fR y)) (fR z) = sR)
    (hx : x < 64) (hy : y < 64) (hz : z < 64) :
    isViolated (prodVal fL fR) (commDDD a b c x y z sL sR) = false := by
  unfold isViolated coboundary commDDD prodVal pairCode
  have hd1 : (64 * a + x) / 64 = a := by omega
  have hm1 : (64 * a + x) % 64 = x := by omega
  have hd2 : (64 * b + y) / 64 = b := by omega
  have hm2 : (64 * b + y) % 64 = y := by omega
  have hd3 : (64 * c + z) / 64 = c := by omega
  have hm3 : (64 * c + z) % 64 = z := by omega
  rw [hd1, hm1, hd2, hm2, hd3, hm3, ← hL, ← hR]
  cases fL a <;> cases fL b <;> cases fL c <;>
    cases fR x <;> cases fR y <;> cases fR z <;> rfl

theorem skewH2_all_lines_satisfied :
    ∀ c ∈ skewH2Lines, isViolated skewH2WitnessVal c = false ∧ c.u < 64 ∧ c.v < 64 ∧ c.w < 64 := by
  have h : skewH2Lines.all (fun c =>
      !isViolated skewH2WitnessVal c && decide (c.u < 64) && decide (c.v < 64) && decide (c.w < 64)) = true := by
    decide +kernel
  intro c hc
  have h1 := (List.all_eq_true.mp h) c hc
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h1
  exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩

theorem h2_all_lines_satisfied :
    ∀ c ∈ h2Lines, isViolated h2WitnessVal c = false ∧ c.u < 64 ∧ c.v < 64 ∧ c.w < 64 := by
  have h : h2Lines.all (fun c =>
      !isViolated h2WitnessVal c && decide (c.u < 64) && decide (c.v < 64) && decide (c.w < 64)) = true := by
    decide +kernel
  intro c hc
  have h1 := (List.all_eq_true.mp h) c hc
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h1
  exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩

private theorem isViolated_false_iff (f : Nat → Bool) (c : SignedContext)
    (h : isViolated f c = false) : xor (xor (f c.u) (f c.v)) (f c.w) = c.neg := by
  unfold isViolated coboundary at h
  cases hu : f c.u <;> cases hv : f c.v <;> cases hw : f c.w <;> cases hn : c.neg <;>
    simp_all

private theorem leftSDD_sat_raw (fL fR : Nat → Bool) (hR0 : fR 0 = false)
    (a b c x : Nat) (s : Bool) (hL : xor (xor (fL a) (fL b)) (fL c) = s) (hx : x < 64) :
    isViolated (prodVal fL fR) (leftSDD a b c x s) = false := by
  unfold isViolated coboundary leftSDD prodVal pairCode
  have hd1 : (64 * a + 0) / 64 = a := by omega
  have hm1 : (64 * a + 0) % 64 = 0 := by omega
  have hd2 : (64 * b + x) / 64 = b := by omega
  have hm2 : (64 * b + x) % 64 = x := by omega
  have hd3 : (64 * c + x) / 64 = c := by omega
  have hm3 : (64 * c + x) % 64 = x := by omega
  rw [hd1, hm1, hd2, hm2, hd3, hm3, hR0, ← hL]
  cases fL a <;> cases fL b <;> cases fL c <;> cases fR x <;> rfl

private theorem rightSDD_sat_raw (fL fR : Nat → Bool) (hL0 : fL 0 = false)
    (a x y z : Nat) (s : Bool) (hR : xor (xor (fR x) (fR y)) (fR z) = s)
    (hx : x < 64) (hy : y < 64) (hz : z < 64) :
    isViolated (prodVal fL fR) (rightSDD a x y z s) = false := by
  unfold isViolated coboundary rightSDD prodVal pairCode
  have hd1 : (64 * 0 + x) / 64 = 0 := by omega
  have hm1 : (64 * 0 + x) % 64 = x := by omega
  have hd2 : (64 * a + y) / 64 = a := by omega
  have hm2 : (64 * a + y) % 64 = y := by omega
  have hd3 : (64 * a + z) / 64 = a := by omega
  have hm3 : (64 * a + z) % 64 = z := by omega
  rw [hd1, hm1, hd2, hm2, hd3, hm3, hL0, ← hR]
  cases fL a <;> cases fR x <;> cases fR y <;> cases fR z <;> rfl

theorem sixQ_double_hexagon_35847_zero (HL HR : List SignedContext) (fL fR : Nat → Bool)
    (hL0 : fL 0 = false) (hR0 : fR 0 = false)
    (hL : ∀ c ∈ HL, isViolated fL c = false ∧ c.u < 64 ∧ c.v < 64 ∧ c.w < 64)
    (hR : ∀ c ∈ HR, isViolated fR c = false ∧ c.u < 64 ∧ c.v < 64 ∧ c.w < 64) :
    let f6 := prodVal fL fR
    (∀ c ∈ HL, ∀ x, x < 64 →
      isViolated f6 (leftSDD c.u c.v c.w x c.neg) = false ∧
      isViolated f6 (leftSDD c.v c.u c.w x c.neg) = false ∧
      isViolated f6 (leftSDD c.w c.u c.v x c.neg) = false) ∧
    (∀ c ∈ HR, ∀ a,
      isViolated f6 (rightSDD a c.u c.v c.w c.neg) = false ∧
      isViolated f6 (rightSDD a c.v c.u c.w c.neg) = false ∧
      isViolated f6 (rightSDD a c.w c.u c.v c.neg) = false) ∧
    (∀ a x, x < 64 → isViolated f6 (connectSSD a x) = false) ∧
    (∀ cL ∈ HL, ∀ cR ∈ HR,
      isViolated f6 (commDDD cL.u cL.v cL.w cR.u cR.v cR.w cL.neg cR.neg) = false ∧
      isViolated f6 (commDDD cL.u cL.v cL.w cR.u cR.w cR.v cL.neg cR.neg) = false) := by
  intro f6
  have h1 : ∀ c ∈ HL, ∀ x, x < 64 →
      isViolated f6 (leftSDD c.u c.v c.w x c.neg) = false ∧
      isViolated f6 (leftSDD c.v c.u c.w x c.neg) = false ∧
      isViolated f6 (leftSDD c.w c.u c.v x c.neg) = false := by
    intro c hc x hx
    have hcv := isViolated_false_iff fL c (hL c hc).1
    have hperm1 : xor (xor (fL c.v) (fL c.u)) (fL c.w) = c.neg := by
      rw [← hcv]; cases fL c.u <;> cases fL c.v <;> cases fL c.w <;> rfl
    have hperm2 : xor (xor (fL c.w) (fL c.u)) (fL c.v) = c.neg := by
      rw [← hcv]; cases fL c.u <;> cases fL c.v <;> cases fL c.w <;> rfl
    exact ⟨leftSDD_sat_raw fL fR hR0 c.u c.v c.w x c.neg hcv hx,
           leftSDD_sat_raw fL fR hR0 c.v c.u c.w x c.neg hperm1 hx,
           leftSDD_sat_raw fL fR hR0 c.w c.u c.v x c.neg hperm2 hx⟩
  have h2 : ∀ c ∈ HR, ∀ a,
      isViolated f6 (rightSDD a c.u c.v c.w c.neg) = false ∧
      isViolated f6 (rightSDD a c.v c.u c.w c.neg) = false ∧
      isViolated f6 (rightSDD a c.w c.u c.v c.neg) = false := by
    intro c hc a
    obtain ⟨hv, hu, hv64, hw⟩ := hR c hc
    have hcv := isViolated_false_iff fR c hv
    have hperm1 : xor (xor (fR c.v) (fR c.u)) (fR c.w) = c.neg := by
      rw [← hcv]; cases fR c.u <;> cases fR c.v <;> cases fR c.w <;> rfl
    have hperm2 : xor (xor (fR c.w) (fR c.u)) (fR c.v) = c.neg := by
      rw [← hcv]; cases fR c.u <;> cases fR c.v <;> cases fR c.w <;> rfl
    exact ⟨rightSDD_sat_raw fL fR hL0 a c.u c.v c.w c.neg hcv hu hv64 hw,
           rightSDD_sat_raw fL fR hL0 a c.v c.u c.w c.neg hperm1 hv64 hu hw,
           rightSDD_sat_raw fL fR hL0 a c.w c.u c.v c.neg hperm2 hw hu hv64⟩
  have h3 : ∀ a x, x < 64 → isViolated f6 (connectSSD a x) = false :=
    fun a x hx => connectSSD_satisfied fL fR hL0 hR0 a x hx
  have h4 : ∀ cL ∈ HL, ∀ cR ∈ HR,
      isViolated f6 (commDDD cL.u cL.v cL.w cR.u cR.v cR.w cL.neg cR.neg) = false ∧
      isViolated f6 (commDDD cL.u cL.v cL.w cR.u cR.w cR.v cL.neg cR.neg) = false := by
    intro cL hcL cR hcR
    have hLv := isViolated_false_iff fL cL (hL cL hcL).1
    obtain ⟨hRv0, huR, hvR, hwR⟩ := hR cR hcR
    have hRv := isViolated_false_iff fR cR hRv0
    have hRswap : xor (xor (fR cR.u) (fR cR.w)) (fR cR.v) = cR.neg := by
      rw [← hRv]; cases fR cR.u <;> cases fR cR.v <;> cases fR cR.w <;> rfl
    exact ⟨commDDD_satisfied fL fR cL.u cL.v cL.w cR.u cR.v cR.w cL.neg cR.neg hLv hRv huR hvR hwR,
           commDDD_satisfied fL fR cL.u cL.v cL.w cR.u cR.w cR.v cL.neg cR.neg hLv hRswap huR hwR hvR⟩
  exact ⟨h1, h2, h3, h4⟩

/-- **Theorem 28 (Complete `PRB-06` Skew vs. Classical Dichotomy & 6Q Triple-Pairing Theorem):** -/
theorem skew_vs_classical_hexagon_complete_dichotomy :
    auditSkewHexagonAndComplements = true ∧
    (∀ f, 24 ≤ violCount w52MinusSkewLines f) ∧
    violCount w52MinusSkewLines w52MinusSkewWitnessVal = 24 ∧
    (126 + 3969 + 23814 + 63 * 63 * 2 = 35847) ∧
    (∀ cL ∈ h2Lines, ∀ cR ∈ skewH2Lines,
      isViolated (prodVal h2WitnessVal skewH2WitnessVal)
        (commDDD cL.u cL.v cL.w cR.u cR.v cR.w cL.neg cR.neg) = false ∧
      isViolated (prodVal h2WitnessVal skewH2WitnessVal)
        (commDDD cL.u cL.v cL.w cR.u cR.w cR.v cL.neg cR.neg) = false) ∧
    (∀ c ∈ skewH2Lines, ∀ a,
      isViolated (prodVal h2WitnessVal skewH2WitnessVal) (rightSDD a c.u c.v c.w c.neg) = false) ∧
    (∀ c ∈ skewH2Lines, ∀ x, x < 64 →
      isViolated (prodVal skewH2WitnessVal skewH2WitnessVal) (leftSDD c.u c.v c.w x c.neg) = false) ∧
    (∀ cL ∈ skewH2Lines, ∀ cR ∈ skewH2Lines,
      isViolated (prodVal skewH2WitnessVal skewH2WitnessVal)
        (commDDD cL.u cL.v cL.w cR.u cR.v cR.w cL.neg cR.neg) = false ∧
      isViolated (prodVal skewH2WitnessVal skewH2WitnessVal)
        (commDDD cL.u cL.v cL.w cR.u cR.w cR.v cL.neg cR.neg) = false) := by
  have hCS := sixQ_double_hexagon_35847_zero h2Lines skewH2Lines h2WitnessVal skewH2WitnessVal
    rfl rfl h2_all_lines_satisfied skewH2_all_lines_satisfied
  have hSS := sixQ_double_hexagon_35847_zero skewH2Lines skewH2Lines skewH2WitnessVal skewH2WitnessVal
    rfl rfl skewH2_all_lines_satisfied skewH2_all_lines_satisfied
  refine ⟨auditSkewHexagonAndComplements_true,
          w52_minus_skew_exact_24.1,
          w52_minus_skew_exact_24.2,
          by decide,
          hCS.2.2.2,
          fun c hc a => (hCS.2.1 c hc a).1,
          fun c hc x hx => (hSS.1 c hc x hx).1,
          hSS.2.2.2⟩

end PauliContextualityAtlas.SkewHexagonDichotomyAnd6Q
