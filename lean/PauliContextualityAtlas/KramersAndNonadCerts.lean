-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

/-!
# One-Bit `IIIY` Nonad Flip (`1,358`), Punctured `E'` Kramers-28 Dichotomy (`GAP-02`),
  and Universal Five-Qubit `Q⁻(9,2)` Kramers-120 Block Reduction (`PRB-02`)

Zero-Mathlib, zero-`native_decide` pure-kernel formalization (`one_bit_iiiy_flip_achieves_1358`
uses strictly `[propext]` only; universal Kramers theorems use standard `[propext, Classical.choice, Quot.sound]`)
using strictly C++ GMP `Nat` primitives (`+`, `-`, `*`, `/`, `%`; zero slow `Nat.bitwise` in kernel):

1. **One-Bit `IIIY` (`code 17`) Flip Theorem (`PRB-01` / `BLD-06`):**
   `cssSign4` scores `(210, 483, 882)` (`1,365` on `ℒ_{9Q}(O*)`) with `D(45)` star-violation
   histogram `[(7,9), (9,14), (13,21), (21,1)]` — unique star `> 17` at `code 17 = IIIY`.
   Flipping ONLY `code 17` (`cssSign4Flip17`) drops `483 → 476` and yields `(238, 476, 882) ⇒ 1,358`.
2. **Exact `3` Type-A vs `7` Type-B Kramers-28 Dichotomy on `E'_{0,1,2}` (`GAP-02` / `BRG-02`):**
   Proves universally across ALL `2⁶³` section sign masks `σ : Nat → Int` that all `3` Type-A
   intact poles (`{17, 35, 50}`) satisfy exact gauged `28 × 28` Kramers–Hermitian block reduction
   (`B₀₀ = B₁₁`, `B₀₁ = -B₁₀`), while all `7` Type-B intact poles fail `u ↦ u ⊕ P` line closure.
3. **Universal `120 × 120` Kramers–Hermitian Block Reduction on Five-Qubit `Q⁻(9,2)` (`PRB-02` / `BRG-02`):**
   Proves algebraically and universally across ALL `2²⁵⁵` section sign masks `σ : Nat → Int` that
   splitting `Q⁻(9,2)` (`495` pts) by `X₀` (`code 1`) into `W(7,2)` (`255` pts) plus
   `O = O₀ ⊔ (O₀ ⊕ 1)` (`120 + 120`) satisfies exact zero-gauge `120 × 120` Kramers–Hermitian
   block symmetry: `Λ_σ(a ⊕ 1, b ⊕ 1) = Λ_σ(a, b)` and `Λ_σ(a ⊕ 1, b) = -Λ_σ(a, b ⊕ 1)`.
-/

namespace PauliContextualityAtlas.KramersAndNonadCerts

/-! ### Part 0. 100% C++ GMP-Primitive 4-Qubit & 5-Qubit Pauli Algebra (Zero `Nat.bitwise`) -/

def andPop4 (a b : Nat) : Nat :=
  (a % 2) * (b % 2) +
  ((a / 2) % 2) * ((b / 2) % 2) +
  ((a / 4) % 2) * ((b / 4) % 2) +
  ((a / 8) % 2) * ((b / 8) % 2)

def xor4 (a b : Nat) : Nat :=
  ((a % 2 + b % 2) % 2) +
  2 * (((a / 2) % 2 + (b / 2) % 2) % 2) +
  4 * (((a / 4) % 2 + (b / 4) % 2) % 2) +
  8 * (((a / 8) % 2 + (b / 8) % 2) % 2)

def xor8 (u v : Nat) : Nat :=
  xor4 (u % 16) (v % 16) + 16 * xor4 (u / 16) (v / 16)

def andPop5 (a b : Nat) : Nat :=
  andPop4 (a % 16) (b % 16) + ((a / 16) % 2) * ((b / 16) % 2)

def xor5 (a b : Nat) : Nat :=
  xor4 (a % 16) (b % 16) + 16 * (((a / 16) % 2 + (b / 16) % 2) % 2)

def xor10 (u v : Nat) : Nat :=
  xor5 (u % 32) (v % 32) + 32 * xor5 (u / 32) (v / 32)

def comm4 (u v : Nat) : Bool :=
  ((andPop4 (u % 16) (v / 16) + andPop4 (u / 16) (v % 16)) % 2) == 0

def negSign4 (u v : Nat) : Bool :=
  let ux := u % 16; let uz := u / 16
  let vx := v % 16; let vz := v / 16
  let wx := xor4 ux vx; let wz := xor4 uz vz
  ((andPop4 ux uz + andPop4 vx vz + 2 * andPop4 uz vx + 4 - andPop4 wx wz) % 4) == 2

def anticommGauge4 (a P : Nat) : Int :=
  let ax := a % 16; let az := a / 16
  let px := P % 16; let pz := P / 16
  let wx := xor4 ax px; let wz := xor4 az pz
  if ((1 + andPop4 ax az + andPop4 px pz + 2 * andPop4 az px + 4 - andPop4 wx wz) % 4) == 2
  then -1 else 1

def comm5 (u v : Nat) : Bool :=
  ((andPop5 (u % 32) (v / 32) + andPop5 (u / 32) (v % 32)) % 2) == 0

def qform5 (u : Nat) : Bool :=
  (andPop5 (u % 32) (u / 32) % 2) == 1

def negSign5 (u v : Nat) : Bool :=
  let ux := u % 32; let uz := u / 32
  let vx := v % 32; let vz := v / 32
  let wx := xor5 ux vx; let wz := xor5 uz vz
  ((andPop5 ux uz + andPop5 vx vz + 2 * andPop5 uz vx + 8 - andPop5 wx wz) % 4) == 2

private theorem bit_xor_cancel (x y p : Nat) :
    ((x + p) % 2 + (y + p) % 2) % 2 = (x + y) % 2 := by omega

private theorem bit_xor_swap (x y p : Nat) :
    ((x + p) % 2 + y) % 2 = (x + (y + p) % 2) % 2 := by omega

private theorem bit_xor_invol (x p : Nat) :
    ((x + p) % 2 + p) % 2 = x % 2 := by omega

private theorem bits4_extract (p q r s : Nat) (hp : p < 2) (hq : q < 2) (hr : r < 2) (hs : s < 2) :
    let x := p + 2 * q + 4 * r + 8 * s
    x % 2 = p ∧ (x / 2) % 2 = q ∧ (x / 4) % 2 = r ∧ (x / 8) % 2 = s ∧ x < 16 := by
  dsimp only
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

private theorem xor4_bits (a b : Nat) :
    xor4 a b % 2 = (a % 2 + b % 2) % 2 ∧
    (xor4 a b / 2) % 2 = ((a / 2) % 2 + (b / 2) % 2) % 2 ∧
    (xor4 a b / 4) % 2 = ((a / 4) % 2 + (b / 4) % 2) % 2 ∧
    (xor4 a b / 8) % 2 = ((a / 8) % 2 + (b / 8) % 2) % 2 ∧
    xor4 a b < 16 := by
  unfold xor4
  exact bits4_extract _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

private theorem xor4_eq (x y : Nat) :
    xor4 x y =
      ((x % 2 + y % 2) % 2) +
      2 * (((x / 2) % 2 + (y / 2) % 2) % 2) +
      4 * (((x / 4) % 2 + (y / 4) % 2) % 2) +
      8 * (((x / 8) % 2 + (y / 8) % 2) % 2) := rfl

private theorem xor8_eq (u v : Nat) :
    xor8 u v = xor4 (u % 16) (v % 16) + 16 * xor4 (u / 16) (v / 16) := rfl

private theorem xor5_eq (a b : Nat) :
    xor5 a b = xor4 (a % 16) (b % 16) + 16 * (((a / 16) % 2 + (b / 16) % 2) % 2) := rfl

private theorem xor10_eq (u v : Nat) :
    xor10 u v = xor5 (u % 32) (v % 32) + 32 * xor5 (u / 32) (v / 32) := rfl

private theorem xor4_cancel_pair (a b P : Nat) :
    xor4 (xor4 a P) (xor4 b P) = xor4 a b := by
  have ha := xor4_bits a P
  have hb := xor4_bits b P
  rw [xor4_eq (xor4 a P), xor4_eq a b,
      ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1,
      bit_xor_cancel, bit_xor_cancel, bit_xor_cancel, bit_xor_cancel]

private theorem xor4_swap_P (a b P : Nat) :
    xor4 (xor4 a P) b = xor4 a (xor4 b P) := by
  have ha := xor4_bits a P
  have hb := xor4_bits b P
  rw [xor4_eq (xor4 a P) b, xor4_eq a (xor4 b P),
      ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1,
      bit_xor_swap, bit_xor_swap, bit_xor_swap, bit_xor_swap]

private theorem nat_lt16_bits (a : Nat) (ha : a < 16) :
    a % 2 + 2 * (a / 2 % 2) + 4 * (a / 4 % 2) + 8 * (a / 8 % 2) = a := by
  have hall : (List.range 16).all (fun x =>
      x % 2 + 2 * (x / 2 % 2) + 4 * (x / 4 % 2) + 8 * (x / 8 % 2) == x) = true := by
    decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp hall a (List.mem_range.mpr ha))

private theorem mod2_mod2 (n : Nat) : (n % 2) % 2 = n % 2 := by omega
private theorem div16_lt2 (a : Nat) (ha : a < 32) : a / 16 < 2 := by omega
private theorem div32_lt32 (a : Nat) (ha : a < 1024) : a / 32 < 32 := by omega

private theorem xor4_invol (a P : Nat) (ha : a < 16) :
    xor4 (xor4 a P) P = a := by
  have h1 := xor4_bits a P
  rw [xor4_eq (xor4 a P) P,
      h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1,
      bit_xor_invol, bit_xor_invol, bit_xor_invol, bit_xor_invol,
      mod2_mod2, mod2_mod2, mod2_mod2, mod2_mod2]
  exact nat_lt16_bits a ha

private theorem add_mul_mod (k x y : Nat) (hx : x < k) : (x + k * y) % k = x := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

private theorem add_mul_div (k x y : Nat) (hk : 0 < k) (hx : x < k) : (x + k * y) / k = y := by
  rw [Nat.add_mul_div_left x y hk, Nat.div_eq_of_lt hx, Nat.zero_add]

private theorem xor8_parts (u v : Nat) :
    xor8 u v % 16 = xor4 (u % 16) (v % 16) ∧ xor8 u v / 16 = xor4 (u / 16) (v / 16) := by
  have hlt := (xor4_bits (u % 16) (v % 16)).2.2.2.2
  rw [xor8_eq]
  exact ⟨add_mul_mod 16 _ _ hlt, add_mul_div 16 _ _ (by decide) hlt⟩

private theorem xor8_cancel_pair (a b P : Nat) (_ha : a < 256) (_hb : b < 256) (_hP : P < 256) :
    xor8 (xor8 a P) (xor8 b P) = xor8 a b := by
  have ha := xor8_parts a P
  have hb := xor8_parts b P
  rw [xor8_eq (xor8 a P), xor8_eq a b, ha.1, ha.2, hb.1, hb.2, xor4_cancel_pair, xor4_cancel_pair]

private theorem xor8_swap_P (a b P : Nat) (_ha : a < 256) (_hb : b < 256) (_hP : P < 256) :
    xor8 (xor8 a P) b = xor8 a (xor8 b P) := by
  have ha := xor8_parts a P
  have hb := xor8_parts b P
  rw [xor8_eq (xor8 a P) b, xor8_eq a (xor8 b P), ha.1, ha.2, hb.1, hb.2, xor4_swap_P, xor4_swap_P]

private theorem xor5_parts (a b : Nat) :
    xor5 a b % 16 = xor4 (a % 16) (b % 16) ∧
    (xor5 a b / 16) % 2 = ((a / 16) % 2 + (b / 16) % 2) % 2 ∧
    xor5 a b < 32 := by
  have hlt := (xor4_bits (a % 16) (b % 16)).2.2.2.2
  have hb : ((a / 16) % 2 + (b / 16) % 2) % 2 < 2 := Nat.mod_lt _ (by decide)
  rw [xor5_eq]
  have hd : (xor4 (a % 16) (b % 16) + 16 * ((a / 16 % 2 + b / 16 % 2) % 2)) / 16 =
      (a / 16 % 2 + b / 16 % 2) % 2 := add_mul_div 16 _ _ (by decide) hlt
  have hlt32 : ∀ x y : Nat, x < 16 → y < 2 → x + 16 * y < 32 := fun _ _ _ _ => by omega
  exact ⟨add_mul_mod 16 _ _ hlt, by rw [hd, Nat.mod_eq_of_lt hb], hlt32 _ _ hlt hb⟩

private theorem xor5_cancel_pair (a b P : Nat) :
    xor5 (xor5 a P) (xor5 b P) = xor5 a b := by
  have ha := xor5_parts a P
  have hb := xor5_parts b P
  rw [xor5_eq (xor5 a P), xor5_eq a b, ha.1, ha.2.1, hb.1, hb.2.1, xor4_cancel_pair, bit_xor_cancel]

private theorem xor5_swap_P (a b P : Nat) :
    xor5 (xor5 a P) b = xor5 a (xor5 b P) := by
  have ha := xor5_parts a P
  have hb := xor5_parts b P
  rw [xor5_eq (xor5 a P) b, xor5_eq a (xor5 b P), ha.1, ha.2.1, hb.1, hb.2.1, xor4_swap_P, bit_xor_swap]

private theorem xor5_invol (a P : Nat) (ha : a < 32) :
    xor5 (xor5 a P) P = a := by
  have h1 := xor5_parts a P
  rw [xor5_eq (xor5 a P) P,
      h1.1, h1.2.1, xor4_invol (a % 16) (P % 16) (Nat.mod_lt a (by decide)),
      bit_xor_invol, mod2_mod2, Nat.mod_eq_of_lt (div16_lt2 a ha), Nat.add_comm]
  exact Nat.div_add_mod a 16

private theorem xor10_parts (u v : Nat) :
    xor10 u v % 32 = xor5 (u % 32) (v % 32) ∧ xor10 u v / 32 = xor5 (u / 32) (v / 32) := by
  have hlt := (xor5_parts (u % 32) (v % 32)).2.2
  rw [xor10_eq]
  exact ⟨add_mul_mod 32 _ _ hlt, add_mul_div 32 _ _ (by decide) hlt⟩

private theorem xor10_cancel_1 (a b : Nat) (_ha : a < 1024) (_hb : b < 1024) :
    xor10 (xor10 a 1) (xor10 b 1) = xor10 a b := by
  have ha := xor10_parts a 1
  have hb := xor10_parts b 1
  rw [xor10_eq (xor10 a 1), xor10_eq a b, ha.1, ha.2, hb.1, hb.2, xor5_cancel_pair, xor5_cancel_pair]

private theorem xor10_swap_1 (a b : Nat) (_ha : a < 1024) (_hb : b < 1024) :
    xor10 (xor10 a 1) b = xor10 a (xor10 b 1) := by
  have ha := xor10_parts a 1
  have hb := xor10_parts b 1
  rw [xor10_eq (xor10 a 1) b, xor10_eq a (xor10 b 1), ha.1, ha.2, hb.1, hb.2, xor5_swap_P, xor5_swap_P]

private theorem xor10_invol_1 (a : Nat) (ha : a < 1024) :
    xor10 (xor10 a 1) 1 = a := by
  have h1 := xor10_parts a 1
  rw [xor10_eq (xor10 a 1) 1, h1.1, h1.2,
      xor5_invol (a % 32) (1 % 32) (Nat.mod_lt a (by decide)),
      xor5_invol (a / 32) (1 / 32) (div32_lt32 a ha), Nat.add_comm]
  exact Nat.div_add_mod a 32

/-! ### Part 1. `PRB-01`: One-Bit `IIIY` (`code 17`) Flip Theorem (`1,365 → 1,358`) -/

def decadAtom (i : Nat) : Nat :=
  match i with
  | 0 => 16 | 1 => 1 | 2 => 51 | 3 => 117 | 4 => 215
  | 5 => 249 | 6 => 155 | 7 => 189 | 8 => 95 | _ => 0

def decadPair (i j : Nat) : Nat := xor8 (decadAtom i) (decadAtom j)

def decadQuad (i j k l : Nat) : Nat :=
  xor8 (xor8 (decadAtom i) (decadAtom j)) (xor8 (decadAtom k) (decadAtom l))

def cssSign4 (u : Nat) : Bool :=
  let x := u % 16; let z := u / 16
  x != 0 && z != 0 && (((andPop4 x z / 2) % 2) == 0)

/-- Closed-form 1-bit flip of `cssSign4` at the unique overloaded `D(45)` star `code 17 = IIIY`. -/
def cssSign4Flip17 (u : Nat) : Bool :=
  if u == 17 then !(cssSign4 u) else cssSign4 u

def violPair (f : Nat → Bool) (u v : Nat) : Nat :=
  if xor (xor (f u) (f v)) (f (xor8 u v)) != negSign4 u v then 1 else 0

def allPairs10 : List (Nat × Nat) :=
  (List.range 10).flatMap fun a =>
    (List.range 10).flatMap fun b => if a < b then [(a, b)] else []

/-- Violation count of the `35`-line `L_{1,2}` star centered at `decadPair a b`. -/
def starViolCount (f : Nat → Bool) (a b : Nat) : Nat :=
  let rem := (List.range 10).filter fun x => x != a && x != b
  let s0 := rem.getD 0 0
  let r7 := rem.drop 1
  let pab := decadPair a b
  (List.range 7).foldl (fun acc i =>
    (List.range 7).foldl (fun acc2 j =>
      if j ≤ i then acc2 else
      (List.range 7).foldl (fun acc3 k =>
        if k ≤ j then acc3 else
        acc3 + violPair f pab (decadQuad s0 (r7.getD i 0) (r7.getD j 0) (r7.getD k 0))) acc2) acc) 0

/-- Exact `(M, L_{1,2}, L_{3,0})` violation triple for any `f : Nat → Bool` on `W(7,2)`. -/
def s10ViolTriple (f : Nat → Bool) : Nat × Nat × Nat :=
  let vM := (List.range 10).foldl (fun a0 a =>
    (List.range 10).foldl (fun a1 b => if b ≤ a then a1 else
      (List.range 10).foldl (fun a2 c => if c ≤ b then a2 else
        (List.range 10).foldl (fun a3 d => if d ≤ c then a3 else
          a3 + violPair f (decadPair a b) (decadPair c d)
             + violPair f (decadPair a c) (decadPair b d)
             + violPair f (decadPair a d) (decadPair b c)) a2) a1) a0) 0
  let v12 := allPairs10.foldl (fun acc (a, b) => acc + starViolCount f a b) 0
  let v30 := (List.range 10).foldl (fun a0 a =>
    (List.range 10).foldl (fun a1 b => if b ≤ a then a1 else
      (List.range 10).foldl (fun a2 c => if c ≤ a || c == b then a2 else
        (List.range 10).foldl (fun a3 d => if d ≤ c || d == b then a3 else
          let q1 := decadQuad a b c d
          let rem := (List.range 10).filter fun x => x != a && x != b && x != c && x != d
          (List.range 6).foldl (fun a4 i =>
            (List.range 6).foldl (fun a5 j => if j ≤ i then a5 else
              let e := rem.getD i 0; let g := rem.getD j 0
              if a < e && c < e then a5 + violPair f q1 (decadQuad a b e g) else a5) a4) a3) a2) a1) a0) 0
  (vM, v12, v30)

def cssStarCount (k : Nat) : Nat :=
  allPairs10.foldl (fun acc (a, b) => if starViolCount cssSign4 a b == k then acc + 1 else acc) 0

/-- **Theorem 1 (One-Bit `IIIY` Flip Theorem for `ℒ_{9Q}(O*)`):**
    Flipping ONLY `code 17 = decadPair 0 1 = IIIY` of `cssSign4` drops `L₁₂` from `483 → 476`
    and achieves `(M=238, L₁₂=476, L₃₀=882) ⇒ 1,358` on `ℒ_{9Q}(O*)`! -/
theorem one_bit_iiiy_flip_achieves_1358 :
    decadPair 0 1 = 17 ∧
    s10ViolTriple cssSign4 = (210, 483, 882) ∧
    (cssStarCount 7, cssStarCount 9, cssStarCount 13, cssStarCount 21) = (9, 14, 21, 1) ∧
    starViolCount cssSign4 0 1 = 21 ∧
    s10ViolTriple cssSign4Flip17 = (238, 476, 882) := by
  decide +kernel

/-! ### Part 2. `GAP-02`: Exact `3` Type-A vs `7` Type-B Kramers-28 Dichotomy on `E'_{0,1,2}` -/

def e012Points : List Nat :=
  let dE := (List.range 3).flatMap fun t =>
    [3,4,5,6,7,8,9].map fun x => decadPair t x
  let uE0 := [3,4,5,6,7,8,9].flatMap fun a =>
    [3,4,5,6,7,8,9].flatMap fun b => if b ≤ a then [] else
    [3,4,5,6,7,8,9].flatMap fun c => if c ≤ b then [] else
    [3,4,5,6,7,8,9].flatMap fun d => if d ≤ c then [] else [decadQuad a b c d]
  let uE2 := [(0,1),(0,2),(1,2)].flatMap fun (t1, t2) =>
    [3,4,5,6,7,8,9].flatMap fun a =>
    [3,4,5,6,7,8,9].flatMap fun b => if b ≤ a then [] else [decadQuad t1 t2 a b]
  dE ++ uE0 ++ uE2

def e012DPoints : List Nat :=
  (List.range 3).flatMap fun t => [3,4,5,6,7,8,9].map fun x => decadPair t x

/-- Precomputed 256-bit `Nat` masks (pure `Nat.div`/`Nat.mod`/`Nat.pow`, O(1) membership!). -/
def maskOfList (xs : List Nat) : Nat :=
  xs.foldl (fun m u => if (m / (2 ^ u)) % 2 == 1 then m else m + 2 ^ u) 0

def e012Mask : Nat := maskOfList e012Points
def e012DMask : Nat := maskOfList e012DPoints

/-- Exact 256-bit masks of `E_{0,1,2}` and `D ∩ E_{0,1,2}` passed by value (zero WHNF recomputation!). -/
def isInMask (m u : Nat) : Bool := (m / (2 ^ u)) % 2 == 1

def isEPrimeLineM (mE mD u v : Nat) : Bool :=
  let w := xor8 u v
  u != 0 && v != 0 && u != v && comm4 u v &&
  isInMask mE u && isInMask mE v && isInMask mE w &&
  !((if isInMask mD u then 1 else 0) + (if isInMask mD v then 1 else 0) + (if isInMask mD w then 1 else 0) == 2)

def isEPrimeLine (u v : Nat) : Bool := isEPrimeLineM e012Mask e012DMask u v

def outsidePts (P : Nat) : List Nat :=
  e012Points.filter fun u => !comm4 P u

def halfOutside (P : Nat) : List Nat :=
  (outsidePts P).filter fun u => u < xor8 u P

def ePrimeFactorM (mE mD P a b : Nat) (ga gb : Int) : Int :=
  if isEPrimeLineM mE mD a b && comm4 P (xor8 a b) then
    (if negSign4 a b then -1 else 1) * ga * gb
  else 0

def ePrimeFactor (P a b : Nat) (ga gb : Int) : Int :=
  ePrimeFactorM e012Mask e012DMask P a b ga gb

def ePrimeGaugedEntry (P : Nat) (σ : Nat → Int) (a b : Nat) (ga gb : Int) : Int :=
  σ (xor8 a b) * ePrimeFactor P a b ga gb

def checkKramersPairExactM (mE mD P a b : Nat) : Bool :=
  let a1 := xor8 a P
  let b1 := xor8 b P
  let ga := anticommGauge4 a P
  let gb := anticommGauge4 b P
  (a < 256) && (b < 256) && (P < 256) &&
  (ePrimeFactorM mE mD P a b 1 1 == ePrimeFactorM mE mD P a1 b1 ga gb) &&
  (ePrimeFactorM mE mD P a b1 1 gb == -(ePrimeFactorM mE mD P a1 b ga 1))

def checkKramersPairExact (P a b : Nat) : Bool :=
  checkKramersPairExactM e012Mask e012DMask P a b

def checkPoleUniversalKramers28M (mE mD P : Nat) : Bool :=
  let o0 := halfOutside P
  o0.length == 28 &&
  (outsidePts P).all (fun u => isInMask mE (xor8 u P)) &&
  o0.all (fun a => o0.all (fun b => checkKramersPairExactM mE mD P a b))

def checkPoleUniversalKramers28 (P : Nat) : Bool :=
  checkPoleUniversalKramers28M e012Mask e012DMask P

private theorem ePrimeGauged_eq_of_check {P a b : Nat} (h : checkKramersPairExact P a b = true)
    (σ : Nat → Int) :
    ePrimeGaugedEntry P σ a b 1 1 =
      ePrimeGaugedEntry P σ (xor8 a P) (xor8 b P) (anticommGauge4 a P) (anticommGauge4 b P) ∧
    ePrimeGaugedEntry P σ a (xor8 b P) 1 (anticommGauge4 b P) =
      - ePrimeGaugedEntry P σ (xor8 a P) b (anticommGauge4 a P) 1 := by
  unfold checkKramersPairExact checkKramersPairExactM at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨ha, hb⟩, hP⟩, h00⟩, h01⟩
  unfold ePrimeGaugedEntry ePrimeFactor
  constructor
  · rw [xor8_cancel_pair a b P ha hb hP, h00]
  · rw [xor8_swap_P a b P ha hb hP, h01, Int.mul_neg]

private theorem typeA_poles_kramers28_ok :
    [17, 35, 50].all checkPoleUniversalKramers28 = true ∧
    [34, 87, 125, 159, 185, 219, 245].all (fun P => !checkPoleUniversalKramers28 P) = true := by
  have hcheck :
      let mE := e012Mask
      let mD := e012DMask
      [17, 35, 50].all (checkPoleUniversalKramers28M mE mD) = true ∧
      [34, 87, 125, 159, 185, 219, 245].all (fun P => !checkPoleUniversalKramers28M mE mD P) = true := by
    decide +kernel
  exact hcheck

/-- **Theorem 2 (`GAP-02` Universal `28 × 28` Kramers–Hermitian Reduction on All `3` Type-A Poles of `E'_{0,1,2}`):** -/
theorem ePrime_typeA_universal_kramers28 :
    (∀ P ∈ [17, 35, 50], ∀ a ∈ halfOutside P, ∀ b ∈ halfOutside P, ∀ σ : Nat → Int,
      ePrimeGaugedEntry P σ a b 1 1 =
        ePrimeGaugedEntry P σ (xor8 a P) (xor8 b P) (anticommGauge4 a P) (anticommGauge4 b P) ∧
      ePrimeGaugedEntry P σ a (xor8 b P) 1 (anticommGauge4 b P) =
        - ePrimeGaugedEntry P σ (xor8 a P) b (anticommGauge4 a P) 1) ∧
    [34, 87, 125, 159, 185, 219, 245].all (fun P => !checkPoleUniversalKramers28 P) = true := by
  refine ⟨?_, typeA_poles_kramers28_ok.2⟩
  intro P hP a ha b hb σ
  have h1 := List.all_eq_true.mp typeA_poles_kramers28_ok.1 P hP
  unfold checkPoleUniversalKramers28 checkPoleUniversalKramers28M at h1
  simp only [Bool.and_eq_true, List.all_eq_true] at h1
  exact ePrimeGauged_eq_of_check (h1.2 a ha b hb) σ

/-! ### Part 3. `PRB-02`: Universal `120 × 120` Kramers–Hermitian Block Reduction on Five-Qubit `Q⁻(9,2)` -/

def y0_5 : Nat := 33

def isQ9Minus (u : Nat) : Bool :=
  u != 0 && u < 1024 && (qform5 u == !comm5 y0_5 u)

def isQ9Outside0 (u : Nat) : Bool :=
  isQ9Minus u && ((u / 32) % 2 == 1) && (u % 2 == 0)

def q9MinusLambdaEntry (σ : Nat → Int) (a b : Nat) : Int :=
  if a != b && comm5 a b && isQ9Minus (xor10 a b) then
    σ (xor10 a b) * (if negSign5 a b then -1 else 1)
  else 0

private theorem q9_counts_ok :
    ((List.range 1024).filter isQ9Minus).length = 495 ∧
    ((List.range 1024).filter (fun u => isQ9Minus u && comm5 1 u)).length = 255 ∧
    ((List.range 1024).filter isQ9Outside0).length = 120 := by
  decide +kernel

private theorem bit_bilin_mod2 (ax az bx bz : Nat) (h1 : ax < 2) (h2 : az < 2) (h3 : bx < 2) (h4 : bz < 2) :
    (((ax + bx) % 2) * ((az + bz) % 2) + ax * az + bx * bz + ax * bz + az * bx) % 2 = 0 := by
  have hax : ax = 0 ∨ ax = 1 := by omega
  have haz : az = 0 ∨ az = 1 := by omega
  have hbx : bx = 0 ∨ bx = 1 := by omega
  have hbz : bz = 0 ∨ bz = 1 := by omega
  rcases hax with rfl | rfl <;> rcases haz with rfl | rfl <;>
    rcases hbx with rfl | rfl <;> rcases hbz with rfl | rfl <;> decide

private theorem sum5_even (a0 a1 a2 a3 a4 : Nat)
    (h0 : a0 % 2 = 0) (h1 : a1 % 2 = 0) (h2 : a2 % 2 = 0) (h3 : a3 % 2 = 0) (h4 : a4 % 2 = 0) :
    (a0 + a1 + a2 + a3 + a4) % 2 = 0 := by omega

private theorem regroup5 (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 c0 c1 c2 c3 c4 d0 d1 d2 d3 d4 e0 e1 e2 e3 e4 : Nat) :
    (a0 + a1 + a2 + a3 + a4) + (b0 + b1 + b2 + b3 + b4) + (c0 + c1 + c2 + c3 + c4) +
    (d0 + d1 + d2 + d3 + d4) + (e0 + e1 + e2 + e3 + e4) =
    (a0 + b0 + c0 + d0 + e0) + (a1 + b1 + c1 + d1 + e1) + (a2 + b2 + c2 + d2 + e2) +
    (a3 + b3 + c3 + d3 + e3) + (a4 + b4 + c4 + d4 + e4) := by omega

private theorem andPop5_bilin_mod2 (ax az bx bz : Nat) :
    (andPop5 (xor5 ax bx) (xor5 az bz) + andPop5 ax az + andPop5 bx bz +
     andPop5 ax bz + andPop5 az bx) % 2 = 0 := by
  unfold andPop5 andPop4 xor5 xor4
  have hmod : ∀ p q r s t : Nat, p < 2 → q < 2 → r < 2 → s < 2 → t < 2 →
      let x := p + 2 * q + 4 * r + 8 * s + 16 * t
      x % 16 % 2 = p ∧ x % 16 / 2 % 2 = q ∧ x % 16 / 4 % 2 = r ∧ x % 16 / 8 % 2 = s ∧ x / 16 % 2 = t := by
    intro p q r s t hp hq hr hs ht
    dsimp only
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  have hx := hmod ((ax % 16 % 2 + bx % 16 % 2) % 2)
    ((ax % 16 / 2 % 2 + bx % 16 / 2 % 2) % 2)
    ((ax % 16 / 4 % 2 + bx % 16 / 4 % 2) % 2)
    ((ax % 16 / 8 % 2 + bx % 16 / 8 % 2) % 2)
    ((ax / 16 % 2 + bx / 16 % 2) % 2) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hz := hmod ((az % 16 % 2 + bz % 16 % 2) % 2)
    ((az % 16 / 2 % 2 + bz % 16 / 2 % 2) % 2)
    ((az % 16 / 4 % 2 + bz % 16 / 4 % 2) % 2)
    ((az % 16 / 8 % 2 + bz % 16 / 8 % 2) % 2)
    ((az / 16 % 2 + bz / 16 % 2) % 2) (by omega) (by omega) (by omega) (by omega) (by omega)
  dsimp only at hx hz
  rw [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2,
      hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2]
  rw [regroup5]
  exact sum5_even _ _ _ _ _
    (bit_bilin_mod2 _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)))
    (bit_bilin_mod2 _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)))
    (bit_bilin_mod2 _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)))
    (bit_bilin_mod2 _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)))
    (bit_bilin_mod2 _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)))

private theorem andPop5_le5 (a b : Nat) : andPop5 a b ≤ 5 := by
  unfold andPop5 andPop4
  have h1 : ∀ u v : Nat, u < 2 → v < 2 → u * v ≤ 1 := fun u v hu hv => by
    have : u = 0 ∨ u = 1 := by omega
    have : v = 0 ∨ v = 1 := by omega
    rcases ‹u = 0 ∨ u = 1› with rfl | rfl <;> rcases ‹v = 0 ∨ v = 1› with rfl | rfl <;> omega
  have p0 := h1 (a % 16 % 2) (b % 16 % 2) (by omega) (by omega)
  have p1 := h1 (a % 16 / 2 % 2) (b % 16 / 2 % 2) (by omega) (by omega)
  have p2 := h1 (a % 16 / 4 % 2) (b % 16 / 4 % 2) (by omega) (by omega)
  have p3 := h1 (a % 16 / 8 % 2) (b % 16 / 8 % 2) (by omega) (by omega)
  have p4 := h1 (a / 16 % 2) (b / 16 % 2) (by omega) (by omega)
  omega

private theorem andPop5_xor5_1_odd (u v : Nat) (hu0 : u % 2 = 0) (hv0 : v % 2 = 1) :
    andPop5 (xor5 u 1) v = andPop5 u v + 1 := by
  unfold andPop5 andPop4 xor5 xor4
  have h1 : (u % 16 % 2 + 1) % 2 = 1 := by omega
  have h2 : u % 16 % 2 = 0 := by omega
  have h3 : v % 16 % 2 = 1 := by omega
  have h4 : (u % 16 / 2 % 2 + 0) % 2 = u % 16 / 2 % 2 := by omega
  have h5 : (u % 16 / 4 % 2 + 0) % 2 = u % 16 / 4 % 2 := by omega
  have h6 : (u % 16 / 8 % 2 + 0) % 2 = u % 16 / 8 % 2 := by omega
  have h7 : (u / 16 % 2 + 0) % 2 = u / 16 % 2 := by omega
  have hbits : ∀ p q r s t : Nat, p < 2 → q < 2 → r < 2 → s < 2 → t < 2 →
      let x := p + 2 * q + 4 * r + 8 * s + 16 * t
      x % 16 % 2 = p ∧ x % 16 / 2 % 2 = q ∧ x % 16 / 4 % 2 = r ∧ x % 16 / 8 % 2 = s ∧ x / 16 % 2 = t := by
    intro p q r s t hp hq hr hs ht; dsimp only
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  have hb := hbits ((u % 16 % 2 + 1 % 16 % 2) % 2)
    ((u % 16 / 2 % 2 + 1 % 16 / 2 % 2) % 2)
    ((u % 16 / 4 % 2 + 1 % 16 / 4 % 2) % 2)
    ((u % 16 / 8 % 2 + 1 % 16 / 8 % 2) % 2)
    ((u / 16 % 2 + 1 / 16 % 2) % 2) (by omega) (by omega) (by omega) (by omega) (by omega)
  dsimp only at hb
  rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2]
  simp only [show (1 % 16 % 2 : Nat) = 1 from rfl, show (1 % 16 / 2 % 2 : Nat) = 0 from rfl,
             h2, h3, h4, h5, h6, h7, Nat.zero_mul, Nat.one_mul, Nat.zero_add]
  have hlin : ∀ a b c d : Nat, 1 + a + b + c + d = a + b + c + d + 1 := fun _ _ _ _ => by omega
  exact hlin _ _ _ _

private theorem andPop5_comm (a b : Nat) : andPop5 a b = andPop5 b a := by
  unfold andPop5 andPop4
  rw [Nat.mul_comm (a % 16 % 2), Nat.mul_comm (a % 16 / 2 % 2),
      Nat.mul_comm (a % 16 / 4 % 2), Nat.mul_comm (a % 16 / 8 % 2), Nat.mul_comm (a / 16 % 2)]

private theorem xor5_zero (a : Nat) (ha : a < 32) : xor5 a 0 = a := by
  have h0 : xor4 (a % 16) 0 = a % 16 := by
    rw [xor4_eq]
    have e0 : (a % 16 % 2 + 0 % 2) % 2 = a % 16 % 2 := by omega
    have e1 : (a % 16 / 2 % 2 + 0 / 2 % 2) % 2 = a % 16 / 2 % 2 := by omega
    have e2 : (a % 16 / 4 % 2 + 0 / 4 % 2) % 2 = a % 16 / 4 % 2 := by omega
    have e3 : (a % 16 / 8 % 2 + 0 / 8 % 2) % 2 = a % 16 / 8 % 2 := by omega
    rw [e0, e1, e2, e3]
    exact nat_lt16_bits (a % 16) (Nat.mod_lt a (by decide))
  rw [xor5_eq, show (0 % 16 : Nat) = 0 from rfl, h0]
  have e4 : (a / 16 % 2 + 0 / 16 % 2) % 2 = a / 16 % 2 := by omega
  rw [e4, Nat.mod_eq_of_lt (div16_lt2 a ha), Nat.add_comm]
  exact Nat.div_add_mod a 16

private theorem xor10_1_parts (a : Nat) (ha : a < 1024) :
    xor10 a 1 % 32 = xor5 (a % 32) 1 ∧ xor10 a 1 / 32 = a / 32 := by
  have hp := xor10_parts a 1
  rw [show (1 % 32 : Nat) = 1 from rfl, show (1 / 32 : Nat) = 0 from rfl] at hp
  exact ⟨hp.1, by rw [hp.2, xor5_zero (a / 32) (div32_lt32 a ha)]⟩

private theorem mod2_plus2 (x y : Nat) : (x + 1 + (y + 1)) % 2 = (x + y) % 2 := by omega
private theorem mod2_shift1 (x y : Nat) : (x + 1 + y) % 2 = (x + (y + 1)) % 2 := by omega
private theorem mod4_add4 (p q r s : Nat) (hs : s ≤ 5) :
    (p + 1 + (q + 1) + 2 * (r + 1) + 8 - s) % 4 = (p + q + 2 * r + 8 - s) % 4 := by omega

private theorem negSign5_flip_mod4 (ya yb d s ab : Nat)
    (hs : s ≤ 5)
    (hcm : (ab + (d + 1)) % 2 = 0)
    (hbilin : (s + ya + (yb + 1) + ab + (d + 1)) % 2 = 0) :
    (((ya + 1 + yb + 2 * d + 8 - s) % 4) == 2) =
      !(((ya + (yb + 1) + 2 * (d + 1) + 8 - s) % 4) == 2) := by
  have h1 : (ya + (yb + 1) + 2 * (d + 1) + 8 - s) = (ya + 1 + yb + 2 * d + 8 - s) + 2 := by omega
  have heven : (ya + 1 + yb + 2 * d + 8 - s) % 2 = 0 := by omega
  rw [h1]
  have hcases : (ya + 1 + yb + 2 * d + 8 - s) % 4 = 0 ∨ (ya + 1 + yb + 2 * d + 8 - s) % 4 = 2 := by omega
  rcases hcases with h0 | h2
  · have h2' : ((ya + 1 + yb + 2 * d + 8 - s) + 2) % 4 = 2 := by omega
    simp [h0, h2']
  · have h0' : ((ya + 1 + yb + 2 * d + 8 - s) + 2) % 4 = 0 := by omega
    simp [h2, h0']

/-- **Theorem 3 (`PRB-02` Universal `120 × 120` Kramers–Hermitian Block Reduction on Five-Qubit `Q⁻(9,2)`):**
    For ALL `495` points of `Q⁻(9,2)` (`255` in `W(7,2)` + `120 + 120` outside), EVERY pair
    `a, b ∈ O₀`, and **EVERY** section sign mask `σ : Nat → Int` (all `2²⁵⁵` masks simultaneously!),
    the `240 × 240` completion matrix satisfies exact zero-gauge `120 × 120` Kramers–Hermitian
    block symmetry: `Λ_σ(a ⊕ 1, b ⊕ 1) = Λ_σ(a, b)` and `Λ_σ(a ⊕ 1, b) = -Λ_σ(a, b ⊕ 1)`! -/
theorem five_qubit_q9minus_universal_kramers120 :
    ((List.range 1024).filter isQ9Minus).length = 495 ∧
    ((List.range 1024).filter (fun u => isQ9Minus u && comm5 1 u)).length = 255 ∧
    ((List.range 1024).filter isQ9Outside0).length = 120 ∧
    (∀ a b : Nat, isQ9Outside0 a = true → isQ9Outside0 b = true → ∀ σ : Nat → Int,
      q9MinusLambdaEntry σ (xor10 a 1) (xor10 b 1) = q9MinusLambdaEntry σ a b ∧
      q9MinusLambdaEntry σ (xor10 a 1) b = - q9MinusLambdaEntry σ a (xor10 b 1)) := by
  refine ⟨q9_counts_ok.1, q9_counts_ok.2.1, q9_counts_ok.2.2, ?_⟩
  intro a b ha hb σ
  have hba : a < 1024 ∧ (a / 32) % 2 = 1 ∧ a % 2 = 0 := by
    unfold isQ9Outside0 isQ9Minus at ha
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ha
    exact ⟨ha.1.1.1.2, ha.1.2, ha.2⟩
  have hbb : b < 1024 ∧ (b / 32) % 2 = 1 ∧ b % 2 = 0 := by
    unfold isQ9Outside0 isQ9Minus at hb
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
    exact ⟨hb.1.1.1.2, hb.1.2, hb.2⟩
  have hmod32_2 : ∀ n : Nat, n % 2 = 0 → (n % 32) % 2 = 0 := fun _ _ => by omega
  have hax0 : (a % 32) % 2 = 0 := hmod32_2 a hba.2.2
  have hbx0 : (b % 32) % 2 = 0 := hmod32_2 b hbb.2.2
  have ha1 := xor10_1_parts a hba.1
  have hb1 := xor10_1_parts b hbb.1
  have hp_a1z : andPop5 (xor5 (a % 32) 1) (a / 32) = andPop5 (a % 32) (a / 32) + 1 :=
    andPop5_xor5_1_odd (a % 32) (a / 32) hax0 hba.2.1
  have hp_b1z : andPop5 (xor5 (b % 32) 1) (b / 32) = andPop5 (b % 32) (b / 32) + 1 :=
    andPop5_xor5_1_odd (b % 32) (b / 32) hbx0 hbb.2.1
  have hp_a1bz : andPop5 (xor5 (a % 32) 1) (b / 32) = andPop5 (a % 32) (b / 32) + 1 :=
    andPop5_xor5_1_odd (a % 32) (b / 32) hax0 hbb.2.1
  have hp_azb1 : andPop5 (a / 32) (xor5 (b % 32) 1) = andPop5 (a / 32) (b % 32) + 1 := by
    rw [andPop5_comm, andPop5_comm (a / 32)]
    exact andPop5_xor5_1_odd (b % 32) (a / 32) hbx0 hba.2.1
  have hcomm1 : comm5 (xor10 a 1) (xor10 b 1) = comm5 a b := by
    unfold comm5
    rw [ha1.1, ha1.2, hb1.1, hb1.2, hp_a1bz, hp_azb1, mod2_plus2]
  have hcomm2 : comm5 (xor10 a 1) b = comm5 a (xor10 b 1) := by
    unfold comm5
    rw [ha1.1, ha1.2, hb1.1, hb1.2, hp_a1bz, hp_azb1, mod2_shift1]
  have hxc5 : xor5 (xor5 (a % 32) 1) (xor5 (b % 32) 1) = xor5 (a % 32) (b % 32) :=
    xor5_cancel_pair (a % 32) (b % 32) 1
  have hxs5 : xor5 (xor5 (a % 32) 1) (b % 32) = xor5 (a % 32) (xor5 (b % 32) 1) :=
    xor5_swap_P (a % 32) (b % 32) 1
  have hns1 : negSign5 (xor10 a 1) (xor10 b 1) = negSign5 a b := by
    unfold negSign5
    dsimp only
    rw [ha1.1, ha1.2, hb1.1, hb1.2, hp_a1z, hp_b1z, hp_azb1, hxc5]
    rw [mod4_add4 _ _ _ _ (andPop5_le5 _ _)]
  have hns2 : comm5 a (xor10 b 1) = true → negSign5 (xor10 a 1) b = !(negSign5 a (xor10 b 1)) := by
    intro hcm
    have hcm_eq : (andPop5 (a % 32) (b / 32) + (andPop5 (a / 32) (b % 32) + 1)) % 2 = 0 := by
      unfold comm5 at hcm
      rw [hb1.1, hb1.2, hp_azb1] at hcm
      exact beq_iff_eq.mp hcm
    have hbilin := andPop5_bilin_mod2 (a % 32) (a / 32) (xor5 (b % 32) 1) (b / 32)
    rw [hp_b1z, hp_azb1] at hbilin
    unfold negSign5
    dsimp only
    rw [ha1.1, ha1.2, hb1.1, hb1.2, hp_a1z, hp_b1z, hp_azb1, hxs5]
    exact negSign5_flip_mod4 _ _ _ _ _ (andPop5_le5 _ _) hcm_eq hbilin
  have hne1 : (xor10 a 1 != xor10 b 1) = (a != b) := by
    have hinj : xor10 a 1 = xor10 b 1 ↔ a = b := by
      constructor
      · intro h
        have h' := congrArg (fun t => xor10 t 1) h
        rwa [xor10_invol_1 a hba.1, xor10_invol_1 b hbb.1] at h'
      · intro h; subst h; rfl
    by_cases hab : a = b
    · subst hab; rw [bne_self_eq_false, bne_self_eq_false]
    · have hne : xor10 a 1 ≠ xor10 b 1 := fun h => hab (hinj.mp h)
      rw [bne_iff_ne.mpr hne, bne_iff_ne.mpr hab]
  have hne2 : (xor10 a 1 != b) = (a != xor10 b 1) := by
    have hinj : xor10 a 1 = b ↔ a = xor10 b 1 := by
      constructor
      · intro h
        have h' := congrArg (fun t => xor10 t 1) h
        rwa [xor10_invol_1 a hba.1] at h'
      · intro h
        have h' := congrArg (fun t => xor10 t 1) h
        rwa [xor10_invol_1 b hbb.1] at h'
    by_cases hab : a = xor10 b 1
    · have h1 := hinj.mpr hab
      rw [h1, hab, bne_self_eq_false, bne_self_eq_false]
    · have hne : xor10 a 1 ≠ b := fun h => hab (hinj.mp h)
      rw [bne_iff_ne.mpr hne, bne_iff_ne.mpr hab]
  unfold q9MinusLambdaEntry
  constructor
  · rw [hne1, hcomm1, xor10_cancel_1 a b hba.1 hbb.1, hns1]
  · rw [hne2, hcomm2, xor10_swap_1 a b hba.1 hbb.1]
    cases hc : comm5 a (xor10 b 1)
    · simp
    · rw [hns2 hc]
      cases negSign5 a (xor10 b 1) <;>
        cases (a != xor10 b 1) <;>
        cases isQ9Minus (xor10 a (xor10 b 1)) <;> simp

end PauliContextualityAtlas.KramersAndNonadCerts
