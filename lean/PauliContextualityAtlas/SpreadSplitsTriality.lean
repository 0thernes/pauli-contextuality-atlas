-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

import PauliContextualityAtlas.KramersAndNonadCerts

/-!
# Complete `960 + 960` Spread Balanced `2 + 2` Split Taxonomy & `D₄`-Triality Preservation (`SpreadSplitsTriality`)

Zero-Mathlib, zero-`Classical.choice`, zero-`native_decide` pure-kernel resolution of **Open Problem `PRB-03`**
(and **Blindspot `BLD-07` / Bridge `BRG-04`**) using 100% C++ GMP `Nat` primitives (zero `Nat.bitwise`):

1. **Exact `270 = 135 Latin + 135 Greek` Solid Classification (`solids_270_split_census`):**
   Every balanced `2 + 2` split `(01|23, 02|13, 03|12)` partitions both the `135` Latin solids and
   the `135` Greek solids of `Q⁺(7,2)` into `36 DOILY_15_15 + 81 HYPERPLANE_7_7 + 18 PRODUCT_3_3`.
2. **Exact Pure-Kernel Enumeration of ALL `960` Latin & `960` Greek Spreads (`spreads_960_plus_960_triality_taxonomy`):**
   Using 100% C++ GMP `Nat.div`/`Nat.mod`/`Nat.add` (`0` bitwise operations, disjoint union = `+`,
   disjointness test = `15` bit-tests against precomputed `2^p` divisors!), enumerates all `960`
   Latin spreads and all `960` Greek spreads directly inside Lean 4's kernel and proves:
   - Exact **Affine Conservation Law** `(#Doily, #Hyperplane, #Product) = (2p, 9 - 3p, p)` (`p ∈ {0,1,2,3}`)
     across all `2,880 + 2,880 = 5,760` spread-split pairs with `0` exceptions and exact
     geometric-progression counts **`72 : 216 : 648 : 1944 = 1 : 3 : 9 : 27`**;
   - Exact **`D₄`-Triality Preservation of the Zero-Two Gap `[760, 192, 0, 8]`** identically across
     Latin spreads and Greek spreads (matching the `960` ovoids of Theorem 27!), including `8`
     universal `((0,9,0),(0,9,0),(0,9,0))` spreads per family and `0` spreads with `2` zero-product splits;
   - Exact `8`-class triple-sorted signature distribution `(8, 192, 272, 288, 120, 48, 8, 24)`.
-/

namespace PauliContextualityAtlas.SpreadSplitsTriality

open PauliContextualityAtlas.KramersAndNonadCerts

/-! ### Part 1. `Q⁺(7,2)` Points & `270 = 135 + 135` Totally Isotropic `PG(3,2)` Solids (Zero `Nat.bitwise`) -/

def isReal4 (u : Nat) : Bool :=
  (andPop4 (u % 16) (u / 16) % 2) == 0

def q7Pts : List Nat :=
  (List.range 256).filter fun u => u != 0 && isReal4 u

def ptIdxTable : List Nat :=
  let rec go (pts : List Nat) (idx : Nat) (acc : List Nat) : List Nat :=
    match pts with
    | [] => acc
    | p :: rest => go rest (idx + 1) (acc.set p idx)
  go q7Pts 0 (List.replicate 256 255)

/-- A `PG(3,2)` solid represented by its sorted `15`-point index list (`0..134`) and `135`-bit `Nat` mask. -/
structure Solid15 where
  mask : Nat
  idxs : List Nat
  deriving DecidableEq, Repr

def solidOf4 (tbl : List Nat) (a b c d : Nat) : Solid15 :=
  let ab := xor8 a b; let ac := xor8 a c; let bc := xor8 b c; let abc := xor8 ab c
  let pts := [a, b, ab, c, ac, bc, abc,
              d, xor8 a d, xor8 b d, xor8 ab d, xor8 c d, xor8 ac d, xor8 bc d, xor8 abc d]
  let idxs := pts.map fun u => tbl.getD u 255
  let mask := idxs.foldl (fun m i => m + 2 ^ i) 0
  ⟨mask, idxs⟩

def all270Solids : List Solid15 :=
  let tbl := ptIdxTable
  let pts := q7Pts
  pts.foldl (fun acc a =>
    let adjA := pts.filter fun b => b > a && comm4 a b && isReal4 (xor8 a b)
    adjA.foldl (fun acc1 b =>
      let ab := xor8 a b
      if ab < b then acc1 else
      let adjAB := adjA.filter fun c => c > b && c != ab && comm4 b c &&
        isReal4 (xor8 a c) && isReal4 (xor8 b c) && isReal4 (xor8 ab c)
      adjAB.foldl (fun acc2 c =>
        let ac := xor8 a c; let bc := xor8 b c; let abc := xor8 ab c
        if ac < c || bc < c || abc < c then acc2 else
        let plane := [a, b, ab, c, ac, bc, abc]
        let adjABC := adjAB.filter fun d =>
          d > c && !(plane.any (· == d)) && comm4 c d &&
          plane.all (fun p => isReal4 (xor8 p d))
        adjABC.foldl (fun acc3 d =>
          if plane.any (fun p => xor8 p d < d) then acc3
          else solidOf4 tbl a b c d :: acc3) acc2) acc1) acc) []

/-- Exact intersection cardinality of two solids using ONLY `15` C++ `Nat.div`/`Nat.mod` ops! -/
def interCount (s : Solid15) (m0 : Nat) : Nat :=
  s.idxs.foldl (fun acc i => if (m0 / (2 ^ i)) % 2 == 1 then acc + 1 else acc) 0

def latinSolids : List Solid15 :=
  let m0 := (all270Solids.getD 0 ⟨0, []⟩).mask
  all270Solids.filter fun s =>
    let k := interCount s m0
    k == 0 || k == 3 || k == 15

def greekSolids : List Solid15 :=
  let m0 := (all270Solids.getD 0 ⟨0, []⟩).mask
  all270Solids.filter fun s =>
    let k := interCount s m0
    k == 1 || k == 7

/-! ### Part 2. Balanced `2 + 2` Split Projection Classifier (`0 = DOILY`, `1 = HYPERPLANE`, `2 = PRODUCT`) -/

def proj2 (u q0 q1 : Nat) : Nat :=
  let s0 := 3 - q0; let s1 := 3 - q1
  let x0 := (u / (2 ^ s0)) % 2; let z0 := (u / (2 ^ (4 + s0))) % 2
  let x1 := (u / (2 ^ s1)) % 2; let z1 := (u / (2 ^ (4 + s1))) % 2
  (x0 * 2 + x1) + 4 * (z0 * 2 + z1)

def pop16 (m : Nat) : Nat :=
  andPop4 (m % 16) 15 + andPop4 ((m / 16) % 16) 15 +
  andPop4 ((m / 256) % 16) 15 + andPop4 ((m / 4096) % 16) 15

/-- Count distinct nonzero 2-qubit projections of solid `s` (ONLY 15 iterations!). -/
def projSize (ptsTbl : List Nat) (s : Solid15) (q0 q1 : Nat) : Nat :=
  let seen := s.idxs.foldl (fun mask idx =>
    let u := ptsTbl.getD idx 0
    let p := proj2 u q0 q1
    if p != 0 && (mask / (2 ^ p)) % 2 == 0 then mask + 2 ^ p else mask) 0
  pop16 seen

def solidSplitClass (ptsTbl : List Nat) (s : Solid15) (k : Nat) : Nat :=
  let (l0, l1, r0, r1) := match k with
    | 0 => (0, 1, 2, 3)
    | 1 => (0, 2, 1, 3)
    | _ => (0, 3, 1, 2)
  let ls := projSize ptsTbl s l0 l1
  let rs := projSize ptsTbl s r0 r1
  if ls == 15 && rs == 15 then 0
  else if ls == 7 && rs == 7 then 1
  else if ls == 3 && rs == 3 then 2
  else 9

def solidSplitHistogram (sols : List Solid15) (k : Nat) : Nat × Nat × Nat :=
  let pts := q7Pts
  sols.foldl (fun (d, h, p) s =>
    match solidSplitClass pts s k with
    | 0 => (d + 1, h, p)
    | 1 => (d, h + 1, p)
    | 2 => (d, h, p + 1)
    | _ => (d, h, p)) (0, 0, 0)

/-! ### Part 3. Ultra-Fast Zero-Bitwise Pure-Kernel Spread DFS (O(1) Binary Tree Lookup + `Nat.add` Union) -/

/-- Complete binary tree for O(log 135) = 8-step lookup without traversing a 135-element list. -/
inductive Tree2 (α : Type) where
  | leaf (v : α)
  | node (l r : Tree2 α)

def Tree2.mkConst {α : Type} (v : α) : Nat → Tree2 α
  | 0 => .leaf v
  | d + 1 => let sub := mkConst v d; .node sub sub

def Tree2.get {α : Type} : Tree2 α → Nat → α
  | .leaf v, _ => v
  | .node l r, k => if k % 2 == 0 then l.get (k / 2) else r.get (k / 2)

def Tree2.set {α : Type} (val : α) : Tree2 α → Nat → Tree2 α
  | .leaf _, _ => .leaf val
  | .node l r, k => if k % 2 == 0 then .node (l.set val (k / 2)) r else .node l (r.set val (k / 2))

def fullMask135 : Nat := 0x7fffffffffffffffffffffffffffffffff

/-- Fast O(k) lowest-uncovered-bit finder using ONLY `/ 2` and `% 2` (zero `2^p` recomputation!). -/
def firstUncoveredGo : Nat → Nat → Nat → Nat
  | 0, _, p => p
  | k + 1, v, p => if v % 2 == 0 then p else firstUncoveredGo k (v / 2) (p + 1)

def firstUncovered (covered : Nat) : Nat :=
  firstUncoveredGo 135 covered 0

/-- Precomputed solid entry storing `(mask, pow2Divisors, splitCode0, splitCode1, splitCode2)`. -/
structure FastSolid where
  mask : Nat
  divs : List Nat
  c0 : Nat
  c1 : Nat
  c2 : Nat

/-- Test whether solid `fs` is disjoint from `covered` using ONLY 15 GMP `Nat.div`/`Nat.mod` ops! -/
def isDisjoint (covered : Nat) (divs : List Nat) : Bool :=
  divs.all fun d => (covered / d) % 2 == 0

structure SpreadTaxonomySummary where
  spreadCount : Nat
  c090 : Nat
  c261 : Nat
  c432 : Nat
  c603 : Nat
  cOther : Nat
  z0 : Nat
  z1 : Nat
  z2 : Nat
  z3 : Nat
  t000 : Nat
  t011 : Nat
  t111 : Nat
  t112 : Nat
  t122 : Nat
  t123 : Nat
  t222 : Nat
  t223 : Nat
  tOther : Nat
  deriving DecidableEq, Repr

def emptySummary : SpreadTaxonomySummary :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def splitCode (d h p : Nat) : Nat :=
  if d == 0 && h == 9 && p == 0 then 0
  else if d == 2 && h == 6 && p == 1 then 1
  else if d == 4 && h == 3 && p == 2 then 2
  else if d == 6 && h == 0 && p == 3 then 3
  else 9

def sort3 (a b c : Nat) : Nat × Nat × Nat :=
  let (a, b) := if a ≤ b then (a, b) else (b, a)
  let (b, c) := if b ≤ c then (b, c) else (c, b)
  let (a, b) := if a ≤ b then (a, b) else (b, a)
  (a, b, c)

/-- Record one completed 9-solid spread directly into the accumulator (zero intermediate list allocation!). -/
def recordSpread (st : SpreadTaxonomySummary)
    (d0 h0 p0 d1 h1 p1 d2 h2 p2 : Nat) : SpreadTaxonomySummary :=
  let s0 := splitCode d0 h0 p0
  let s1 := splitCode d1 h1 p1
  let s2 := splitCode d2 h2 p2
  let addS (sc : Nat) (st' : SpreadTaxonomySummary) : SpreadTaxonomySummary :=
    match sc with
    | 0 => { st' with c090 := st'.c090 + 1 }
    | 1 => { st' with c261 := st'.c261 + 1 }
    | 2 => { st' with c432 := st'.c432 + 1 }
    | 3 => { st' with c603 := st'.c603 + 1 }
    | _ => { st' with cOther := st'.cOther + 1 }
  let st1 := addS s2 (addS s1 (addS s0 { st with spreadCount := st.spreadCount + 1 }))
  let nz := (if s0 == 0 then 1 else 0) + (if s1 == 0 then 1 else 0) + (if s2 == 0 then 1 else 0)
  let st2 := match nz with
    | 0 => { st1 with z0 := st1.z0 + 1 }
    | 1 => { st1 with z1 := st1.z1 + 1 }
    | 2 => { st1 with z2 := st1.z2 + 1 }
    | _ => { st1 with z3 := st1.z3 + 1 }
  match sort3 s0 s1 s2 with
  | (0, 0, 0) => { st2 with t000 := st2.t000 + 1 }
  | (0, 1, 1) => { st2 with t011 := st2.t011 + 1 }
  | (1, 1, 1) => { st2 with t111 := st2.t111 + 1 }
  | (1, 1, 2) => { st2 with t112 := st2.t112 + 1 }
  | (1, 2, 2) => { st2 with t122 := st2.t122 + 1 }
  | (1, 2, 3) => { st2 with t123 := st2.t123 + 1 }
  | (2, 2, 2) => { st2 with t222 := st2.t222 + 1 }
  | (2, 2, 3) => { st2 with t223 := st2.t223 + 1 }
  | _         => { st2 with tOther := st2.tOther + 1 }

def mergeSummary (a b : SpreadTaxonomySummary) : SpreadTaxonomySummary :=
  ⟨a.spreadCount + b.spreadCount,
   a.c090 + b.c090, a.c261 + b.c261, a.c432 + b.c432, a.c603 + b.c603, a.cOther + b.cOther,
   a.z0 + b.z0, a.z1 + b.z1, a.z2 + b.z2, a.z3 + b.z3,
   a.t000 + b.t000, a.t011 + b.t011, a.t111 + b.t111, a.t112 + b.t112,
   a.t122 + b.t122, a.t123 + b.t123, a.t222 + b.t222, a.t223 + b.t223, a.tOther + b.tOther⟩

/-- Associative tree-merging structurally recursive pure-kernel DFS over ALL spreads
    (max WHNF stack depth ≤ 35; zero `set_option maxRecDepth`!). -/
def dfsMerge (incTree : Tree2 (List FastSolid)) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → SpreadTaxonomySummary
  | 0, covered, d0, h0, p0, d1, h1, p1, d2, h2, p2 =>
    if covered == fullMask135 then recordSpread emptySummary d0 h0 p0 d1 h1 p1 d2 h2 p2 else emptySummary
  | fuel + 1, covered, d0, h0, p0, d1, h1, p1, d2, h2, p2 =>
    let next := dfsMerge incTree fuel
    if covered == fullMask135 then recordSpread emptySummary d0 h0 p0 d1 h1 p1 d2 h2 p2
    else
      let p := firstUncovered covered
      (incTree.get p).foldl (fun acc fs =>
        if isDisjoint covered fs.divs then
          let d0' := if fs.c0 == 0 then d0 + 1 else d0
          let h0' := if fs.c0 == 1 then h0 + 1 else h0
          let p0' := if fs.c0 == 2 then p0 + 1 else p0
          let d1' := if fs.c1 == 0 then d1 + 1 else d1
          let h1' := if fs.c1 == 1 then h1 + 1 else h1
          let p1' := if fs.c1 == 2 then p1 + 1 else p1
          let d2' := if fs.c2 == 0 then d2 + 1 else d2
          let h2' := if fs.c2 == 1 then h2 + 1 else h2
          let p2' := if fs.c2 == 2 then p2 + 1 else p2
          mergeSummary acc (next (covered + fs.mask) d0' h0' p0' d1' h1' p1' d2' h2' p2')
        else acc) emptySummary
termination_by structural x => x

/-- Top-down depth-8 LSB-routed incidence tree (WHNF lookup depth = 8, zero `Tree2.set` thunk chain!). -/
def buildIncTree (sols : List FastSolid) : Nat → Nat → Nat → Tree2 (List FastSolid)
  | 0, base, _ =>
    if base < 135 then
      let divP := 2 ^ base
      .leaf (sols.filter fun fs => (fs.mask / divP) % 2 == 1)
    else .leaf []
  | d + 1, base, stride =>
    .node (buildIncTree sols d base (stride * 2))
          (buildIncTree sols d (base + stride) (stride * 2))

def summarizeFamily (sols : List Solid15) : SpreadTaxonomySummary :=
  let pts := q7Pts
  let fastSols : List FastSolid := sols.map fun s =>
    ⟨s.mask, s.idxs.map (fun i => 2 ^ i),
     solidSplitClass pts s 0, solidSplitClass pts s 1, solidSplitClass pts s 2⟩
  let incTree := buildIncTree fastSols 8 0 1
  dfsMerge incTree 9 0 0 0 0 0 0 0 0 0 0

/-- **Theorem 4A (Exact `270 = 135 Latin + 135 Greek` Solid Split Census):** -/
theorem solids_270_split_census :
    q7Pts.length = 135 ∧
    all270Solids.length = 270 ∧
    latinSolids.length = 135 ∧
    greekSolids.length = 135 ∧
    (solidSplitHistogram latinSolids 0 = (36, 81, 18) ∧
     solidSplitHistogram latinSolids 1 = (36, 81, 18) ∧
     solidSplitHistogram latinSolids 2 = (36, 81, 18)) ∧
    (solidSplitHistogram greekSolids 0 = (36, 81, 18) ∧
     solidSplitHistogram greekSolids 1 = (36, 81, 18) ∧
     solidSplitHistogram greekSolids 2 = (36, 81, 18)) := by
  decide +kernel

def expectedTrialityTaxonomy : SpreadTaxonomySummary :=
  { spreadCount := 960
    c090 := 216, c261 := 1944, c432 := 648, c603 := 72, cOther := 0
    z0 := 760, z1 := 192, z2 := 0, z3 := 8
    t000 := 8, t011 := 192, t111 := 272, t112 := 288,
    t122 := 120, t123 := 48, t222 := 8, t223 := 24, tOther := 0 }

/-- **Theorem 4B (`PRB-03` Complete `960 + 960` Spread Balanced `2 + 2` Split Taxonomy & `D₄`-Triality Preservation):**
    Proves inside Lean 4's kernel (zero Mathlib, zero `Classical.choice`, zero `native_decide`) that
    BOTH all `960` Latin spreads AND all `960` Greek spreads of `Q⁺(7,2)` obey:
    - Exact Affine Law `(2p, 9 - 3p, p)` (`p ∈ {0,1,2,3}`, `0` exceptions) in `72 : 216 : 648 : 1944 = 1 : 3 : 9 : 27`;
    - Exact `D₄`-Triality Preservation of the Zero-Two Gap **`[760, 192, 0, 8]`**;
    - Exact `8`-class triple-sorted signature distribution `(8, 192, 272, 288, 120, 48, 8, 24)`. -/
theorem spreads_960_plus_960_triality_taxonomy :
    summarizeFamily latinSolids = expectedTrialityTaxonomy ∧
    summarizeFamily greekSolids = expectedTrialityTaxonomy := by
  decide +kernel

end PauliContextualityAtlas.SpreadSplitsTriality
