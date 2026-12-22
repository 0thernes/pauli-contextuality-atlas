-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

import PauliContextualityAtlas.KramersAndNonadCerts

/-!
# Shared Base for `960 + 960` Spread Balanced `2 + 2` Split Taxonomy (`SpreadSplitsBase`)

Defines the `135` points of `Q⁺(7,2)`, the `270 = 135 Latin + 135 Greek` totally isotropic
`PG(3,2)` solids (using three unboxed 45-bit scalar limbs `< 2⁴⁵` and canonical minimal 4-bases),
the balanced `2 + 2` split classifier, the base-`4096` packed spread DFS `dfsPacked`, and proves
**Theorem 4A (`solids_270_split_census`)** strictly in `[propext]`.
-/

namespace PauliContextualityAtlas.SpreadSplitsTriality

open PauliContextualityAtlas.KramersAndNonadCerts

/-- Complete binary tree for O(log N) = 8-step lookup without linear list scans. -/
inductive Tree2 (α : Type) where
  | leaf (v : α)
  | node (l r : Tree2 α)

def Tree2.get {α : Type} : Tree2 α → Nat → α
  | .leaf v, _ => v
  | .node l r, k => if k % 2 == 0 then l.get (k / 2) else r.get (k / 2)

/-- Top-down depth-8 LSB-routed table builder (`O(8)` lookup, zero `Tree2.set` thunk chain). -/
def buildTree2 {α : Type} (f : Nat → α) : Nat → Nat → Nat → Tree2 α
  | 0, base, _ => .leaf (f base)
  | d + 1, base, stride =>
    .node (buildTree2 f d base (stride * 2))
          (buildTree2 f d (base + stride) (stride * 2))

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

def ptIdxTree : Tree2 Nat :=
  let tbl := ptIdxTable
  buildTree2 (fun u => tbl.getD u 255) 8 0 1

def q7PtsTree : Tree2 Nat :=
  let pts := q7Pts
  buildTree2 (fun i => pts.getD i 0) 8 0 1

/-- A `PG(3,2)` solid represented by three 45-bit unboxed limbs `(m0, m1, m2)` (`< 2⁴⁵`) and its `15` point indices (`0..134`). -/
structure Solid15 where
  m0 : Nat
  m1 : Nat
  m2 : Nat
  idxs : List Nat
  deriving DecidableEq, Repr

def solidOf4 (tbl : Tree2 Nat) (a b c d : Nat) : Solid15 :=
  let ab := xor8 a b; let ac := xor8 a c; let bc := xor8 b c; let abc := xor8 ab c
  let pts := [a, b, ab, c, ac, bc, abc,
              d, xor8 a d, xor8 b d, xor8 ab d, xor8 c d, xor8 ac d, xor8 bc d, xor8 abc d]
  let idxs := pts.map tbl.get
  let (m0, m1, m2) := idxs.foldl (fun (r0, r1, r2) i =>
    if i < 45 then (r0 + 2 ^ i, r1, r2)
    else if i < 90 then (r0, r1 + 2 ^ (i - 45), r2)
    else (r0, r1, r2 + 2 ^ (i - 90))) (0, 0, 0)
  ⟨m0, m1, m2, idxs⟩

/-- Exhaustive enumeration of all `270` totally isotropic `PG(3,2)` solids of `Q⁺(7,2)`. -/
def all270Solids : List Solid15 :=
  let tbl := ptIdxTree
  let pts := q7Pts
  (pts.filter (· < 32)).foldl (fun acc a =>
    let adjA := pts.filter fun b => b > a && comm4 a b
    (adjA.filter (· < 64)).foldl (fun acc1 b =>
      let ab := xor8 a b
      if ab < b then acc1 else
      let adjAB := adjA.filter fun c => c > b && c != ab && comm4 b c
      (adjAB.filter (· < 128)).foldl (fun acc2 c =>
        let ac := xor8 a c; let bc := xor8 b c; let abc := xor8 ab c
        if ac < c || bc < c || abc < c then acc2 else
        let plane := [a, b, ab, c, ac, bc, abc]
        let adjABC := adjAB.filter fun d =>
          d > c && !(plane.any (· == d)) && comm4 c d
        adjABC.foldl (fun acc3 d =>
          if plane.any (fun p => xor8 p d < d) then acc3
          else solidOf4 tbl a b c d :: acc3) acc2) acc1) acc) []

def interCount (s : Solid15) (b0 b1 b2 : Nat) : Nat :=
  s.idxs.foldl (fun acc i =>
    let bit :=
      if i < 45 then (b0 / (2 ^ i)) % 2
      else if i < 90 then (b1 / (2 ^ (i - 45))) % 2
      else (b2 / (2 ^ (i - 90))) % 2
    acc + bit) 0

def latinSolids : List Solid15 :=
  let sols := all270Solids
  let ref := sols.getD 0 ⟨0, 0, 0, []⟩
  sols.filter fun s =>
    let k := interCount s ref.m0 ref.m1 ref.m2
    k == 0 || k == 3 || k == 15

def greekSolids : List Solid15 :=
  let sols := all270Solids
  let ref := sols.getD 0 ⟨0, 0, 0, []⟩
  sols.filter fun s =>
    let k := interCount s ref.m0 ref.m1 ref.m2
    k == 1 || k == 7

def proj2 (u q0 q1 : Nat) : Nat :=
  let s0 := 3 - q0; let s1 := 3 - q1
  let x0 := (u / (2 ^ s0)) % 2; let z0 := (u / (2 ^ (4 + s0))) % 2
  let x1 := (u / (2 ^ s1)) % 2; let z1 := (u / (2 ^ (4 + s1))) % 2
  (x0 * 2 + x1) + 4 * (z0 * 2 + z1)

def pop16 (m : Nat) : Nat :=
  andPop4 (m % 16) 15 + andPop4 ((m / 16) % 16) 15 +
  andPop4 ((m / 256) % 16) 15 + andPop4 ((m / 4096) % 16) 15

def projSize (ptsTree : Tree2 Nat) (s : Solid15) (q0 q1 : Nat) : Nat :=
  let seen := s.idxs.foldl (fun mask idx =>
    let u := ptsTree.get idx
    let p := proj2 u q0 q1
    if p != 0 && (mask / (2 ^ p)) % 2 == 0 then mask + 2 ^ p else mask) 0
  pop16 seen

def solidSplitClass (ptsTree : Tree2 Nat) (s : Solid15) (k : Nat) : Nat :=
  let (l0, l1, r0, r1) := match k with
    | 0 => (0, 1, 2, 3)
    | 1 => (0, 2, 1, 3)
    | _ => (0, 3, 1, 2)
  let ls := projSize ptsTree s l0 l1
  let rs := projSize ptsTree s r0 r1
  if ls == 15 && rs == 15 then 0
  else if ls == 7 && rs == 7 then 1
  else if ls == 3 && rs == 3 then 2
  else 9

def solidSplitHistogram (sols : List Solid15) (k : Nat) : Nat × Nat × Nat :=
  let pts := q7PtsTree
  sols.foldl (fun (d, h, p) s =>
    match solidSplitClass pts s k with
    | 0 => (d + 1, h, p)
    | 1 => (d, h + 1, p)
    | 2 => (d, h, p + 1)
    | _ => (d, h, p)) (0, 0, 0)

def mask45 : Nat := 35184372088831

def firstUncovered45 : Nat → Nat → Nat → Nat
  | 0, _, p => p
  | k + 1, v, p => if v % 2 == 0 then p else firstUncovered45 k (v / 2) (p + 1)

def firstUncovered3 (c0 c1 c2 : Nat) : Nat :=
  if c0 != mask45 then firstUncovered45 45 c0 0
  else if c1 != mask45 then firstUncovered45 45 c1 45
  else firstUncovered45 45 c2 90

structure FastSolid where
  m0 : Nat
  m1 : Nat
  m2 : Nat
  d0 : List Nat
  d1 : List Nat
  d2 : List Nat
  delta : Nat

def isDisjoint3 (c0 c1 c2 : Nat) (fs : FastSolid) : Bool :=
  fs.d0.all (fun d => (c0 / d) % 2 == 0) &&
  fs.d1.all (fun d => (c1 / d) % 2 == 0) &&
  fs.d2.all (fun d => (c2 / d) % 2 == 0)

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

def splitCode12 (x : Nat) : Nat :=
  if x == 144 then 0
  else if x == 354 then 1
  else if x == 564 then 2
  else if x == 774 then 3
  else 9

def sort3 (a b c : Nat) : Nat × Nat × Nat :=
  let (a, b) := if a ≤ b then (a, b) else (b, a)
  let (b, c) := if b ≤ c then (b, c) else (c, b)
  let (a, b) := if a ≤ b then (a, b) else (b, a)
  (a, b, c)

def lanePow (lane : Nat) : Nat := 4096 ^ lane

def splitLane (sc : Nat) : Nat :=
  match sc with
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | _ => 5

def tripleLane (a b c : Nat) : Nat :=
  match a, b, c with
  | 0, 0, 0 => 10
  | 0, 1, 1 => 11
  | 1, 1, 1 => 12
  | 1, 1, 2 => 13
  | 1, 2, 2 => 14
  | 1, 2, 3 => 15
  | 2, 2, 2 => 16
  | 2, 2, 3 => 17
  | _, _, _ => 18

def encodeSpreadHit (counts : Nat) : Nat :=
  let s0 := splitCode12 (counts % 4096)
  let s1 := splitCode12 ((counts / 4096) % 4096)
  let s2 := splitCode12 (counts / 16777216)
  let nz := (if s0 == 0 then 1 else 0) + (if s1 == 0 then 1 else 0) + (if s2 == 0 then 1 else 0)
  let (a, b, c) := sort3 s0 s1 s2
  1 + lanePow (splitLane s0) + lanePow (splitLane s1) + lanePow (splitLane s2) +
  lanePow (6 + nz) + lanePow (tripleLane a b c)

def unpackSummary (v : Nat) : SpreadTaxonomySummary :=
  let g (lane : Nat) : Nat := (v / lanePow lane) % 4096
  ⟨g 0, g 1, g 2, g 3, g 4, g 5, g 6, g 7, g 8, g 9,
   g 10, g 11, g 12, g 13, g 14, g 15, g 16, g 17, g 18⟩

/-- Right-folded natural sum over a list (supports exact algebraic chunk splitting without `Classical.choice`). -/
def listSum {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs =>
    let v := f x
    let r := listSum f xs
    if v == 0 then r else v + r

theorem listSum_append {α : Type} (f : α → Nat) (a b : List α) :
    listSum f (a ++ b) = listSum f a + listSum f b := by
  induction a with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [List.cons_append, listSum, ih]
    cases h : (f x == 0) with
    | true => simp
    | false => simp [Nat.add_assoc]

theorem listSum_split5 {α : Type} (f : α → Nat) (xs : List α) :
    listSum f xs =
      listSum f (xs.take 3) +
      listSum f ((xs.drop 3).take 3) +
      listSum f ((xs.drop 6).take 3) +
      listSum f ((xs.drop 9).take 3) +
      listSum f (xs.drop 12) := by
  have h1 : xs = xs.take 3 ++ xs.drop 3 := (List.take_append_drop 3 xs).symm
  have h2 : xs.drop 3 = (xs.drop 3).take 3 ++ xs.drop 6 := by
    have := (List.take_append_drop 3 (xs.drop 3)).symm
    simpa [List.drop_drop] using this
  have h3 : xs.drop 6 = (xs.drop 6).take 3 ++ xs.drop 9 := by
    have := (List.take_append_drop 3 (xs.drop 6)).symm
    simpa [List.drop_drop] using this
  have h4 : xs.drop 9 = (xs.drop 9).take 3 ++ xs.drop 12 := by
    have := (List.take_append_drop 3 (xs.drop 9)).symm
    simpa [List.drop_drop] using this
  calc
    listSum f xs = listSum f (xs.take 3 ++ xs.drop 3) := by rw [← h1]
    _ = listSum f (xs.take 3) + listSum f (xs.drop 3) := listSum_append f _ _
    _ = listSum f (xs.take 3) + listSum f ((xs.drop 3).take 3 ++ xs.drop 6) := by rw [← h2]
    _ = listSum f (xs.take 3) + (listSum f ((xs.drop 3).take 3) + listSum f (xs.drop 6)) := by rw [listSum_append]
    _ = listSum f (xs.take 3) + (listSum f ((xs.drop 3).take 3) + listSum f ((xs.drop 6).take 3 ++ xs.drop 9)) := by rw [← h3]
    _ = listSum f (xs.take 3) + (listSum f ((xs.drop 3).take 3) + (listSum f ((xs.drop 6).take 3) + listSum f (xs.drop 9))) := by rw [listSum_append]
    _ = listSum f (xs.take 3) + (listSum f ((xs.drop 3).take 3) + (listSum f ((xs.drop 6).take 3) + listSum f ((xs.drop 9).take 3 ++ xs.drop 12))) := by rw [← h4]
    _ = listSum f (xs.take 3) + (listSum f ((xs.drop 3).take 3) + (listSum f ((xs.drop 6).take 3) + (listSum f ((xs.drop 9).take 3) + listSum f (xs.drop 12)))) := by rw [listSum_append]
    _ = _ := by simp only [Nat.add_assoc]

/-- Pure unboxed-scalar structurally recursive DFS over ALL spreads of a family. -/
def dfsPacked (incTree : Tree2 (List FastSolid)) : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, c0, c1, c2, counts =>
    if c0 == mask45 && c1 == mask45 && c2 == mask45 then encodeSpreadHit counts else 0
  | fuel + 1, c0, c1, c2, counts =>
    if c0 == mask45 && c1 == mask45 && c2 == mask45 then encodeSpreadHit counts
    else
      let p := firstUncovered3 c0 c1 c2
      listSum (fun fs =>
        if isDisjoint3 c0 c1 c2 fs then
          dfsPacked incTree fuel (c0 + fs.m0) (c1 + fs.m1) (c2 + fs.m2) (counts + fs.delta)
        else 0) (incTree.get p)
termination_by structural x => x

def buildIncTree (sols : List FastSolid) : Nat → Nat → Nat → Tree2 (List FastSolid)
  | 0, base, _ =>
    if base < 45 then
      let d := 2 ^ base
      .leaf (sols.filter fun fs => (fs.m0 / d) % 2 == 1)
    else if base < 90 then
      let d := 2 ^ (base - 45)
      .leaf (sols.filter fun fs => (fs.m1 / d) % 2 == 1)
    else if base < 135 then
      let d := 2 ^ (base - 90)
      .leaf (sols.filter fun fs => (fs.m2 / d) % 2 == 1)
    else .leaf []
  | d + 1, base, stride =>
    .node (buildIncTree sols d base (stride * 2))
          (buildIncTree sols d (base + stride) (stride * 2))

def toFastSolid (pts : Tree2 Nat) (s : Solid15) : FastSolid :=
  let d0 := (s.idxs.filter (· < 45)).map (fun i => 2 ^ i)
  let d1 := (s.idxs.filter (fun i => i ≥ 45 && i < 90)).map (fun i => 2 ^ (i - 45))
  let d2 := (s.idxs.filter (· ≥ 90)).map (fun i => 2 ^ (i - 90))
  let c0 := solidSplitClass pts s 0
  let c1 := solidSplitClass pts s 1
  let c2 := solidSplitClass pts s 2
  let delta := (16 ^ c0) + (16 ^ (3 + c1)) + (16 ^ (6 + c2))
  ⟨s.m0, s.m1, s.m2, d0, d1, d2, delta⟩

def familyIncTree (sols : List Solid15) : Tree2 (List FastSolid) :=
  buildIncTree (sols.map (toFastSolid q7PtsTree)) 8 0 1

def topBranchEval (incTree : Tree2 (List FastSolid)) (fs : FastSolid) : Nat :=
  if isDisjoint3 0 0 0 fs then
    dfsPacked incTree 8 (0 + fs.m0) (0 + fs.m1) (0 + fs.m2) (0 + fs.delta)
  else 0

def summarizeFamily (sols : List Solid15) : SpreadTaxonomySummary :=
  unpackSummary (dfsPacked (familyIncTree sols) 9 0 0 0 0)

/-- Exact algebraic reduction of `summarizeFamily` into 5 independent 3-solid chunks (each `192` spreads). -/
theorem summarizeFamily_split5 (sols : List Solid15) :
    summarizeFamily sols =
      let t := familyIncTree sols
      let root := t.get 0
      unpackSummary (
        listSum (topBranchEval t) (root.take 3) +
        listSum (topBranchEval t) ((root.drop 3).take 3) +
        listSum (topBranchEval t) ((root.drop 6).take 3) +
        listSum (topBranchEval t) ((root.drop 9).take 3) +
        listSum (topBranchEval t) (root.drop 12)) := by
  unfold summarizeFamily
  have hstep : dfsPacked (familyIncTree sols) 9 0 0 0 0 =
      listSum (topBranchEval (familyIncTree sols)) ((familyIncTree sols).get 0) := by
    change (if 0 == mask45 && 0 == mask45 && 0 == mask45 then encodeSpreadHit 0
      else listSum (topBranchEval (familyIncTree sols)) ((familyIncTree sols).get (firstUncovered3 0 0 0))) = _
    have h0 : (0 == mask45 && 0 == mask45 && 0 == mask45) = false := by decide +kernel
    have hp : firstUncovered3 0 0 0 = 0 := by decide +kernel
    rw [h0, hp]
    rfl
  rw [hstep, listSum_split5]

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

end PauliContextualityAtlas.SpreadSplitsTriality
