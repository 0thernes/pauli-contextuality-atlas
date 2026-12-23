-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
-- STATUS: VERIFIED (Lean 4.35.0, zero-Mathlib, zero-Classical.choice)

import PauliContextualityAtlas.ParityCircuitDuality

/-!
# Quartic-Moment $\operatorname{Tr}(A_f^4)$ Ceiling & Exact `W(3,2)` Closure (`QuarticMomentHoggar`)

Zero-Mathlib, choice-free Lean 4.35.0 formalization of the quartic-moment Hamburger/SOS ceiling
beyond Okumura's cubic spectral floor (Track 1, v5.0.0):

1. **Universal Discrete Cauchy–Schwarz / Quartic-Moment Hamburger Theorem (`cauchy_schwarz_pm1`,
   `hamburger_quartic_ceiling`):**
   For any signed Pauli configuration with $m$ observables, anticommuting pairs cancel identically
   in $A_f^2 = m I + \sum_{w \neq 0} c_w(f) P_w$, yielding $\operatorname{Tr}(A_f^3)/D = 6\beta(f)
   = \sum_{w \in S} f(w) c_w(f)$ and $\operatorname{Tr}(A_f^4)/D = m^2 + \sum_{w \neq 0} c_w(f)^2$.
   By exact integer induction on $k \ge 0$,
   $$36\,\beta(f)^2 \le m\bigl(\operatorname{Tr}(A_f^4)/D - m^2\bigr).$$
2. **Exact Exhaustive `W(3,2)` Quartic Ceiling (`w32_tr4_le_477`) & Direct Quartic Closure
   (`w32_quartic_closes_to_three`):**
   Factoring out the 16-element symplectic gauge group $f(x) \mapsto (-1)^{\langle a, x \rangle} f(x)$
   reduces all $2^{15} = 32{,}768$ valuations of `W(3,2)` to $2^{11} = 2{,}048$ gauge-fixed
   representatives while preserving every $c_w(f)^2$ and every line violation identically.
   Pure-kernel exhaustion proves:
   - $\max_f \operatorname{Tr}(A_f^4)/4 = \mathbf{477} < 525 = \mu_4^{\mathrm{Ok}}/4$ (exact gap `48`),
     with exact `32,768`-state histogram `[(285,3840),(381,7680),(413,11520),(445,4608),(477,5120)]`;
   - Direct closure of `W(3,2)` from Okumura's cubic floor `2` to exact **`3`** via the 1-line
     Hamburger inequality: $V \le 2 \implies \beta \ge 11 \implies 36 \cdot 11^2 = 4{,}356 > 3{,}780
     = 15(477 - 225)$, contradiction!
3. **Exact Extremal Polynomial in `ℤ[√3]` & Conditional `N = 3, 4, 5` Hamburger Ceilings:**
   Certifies $(t^2 - 6t - 3)(t + 3)^2 = t^4 - 30t^2 - 72t - 27$ with exact Newton power sums
   $(p_1, p_2, p_3, p_4) = (0, 60, 216, 1908)$ over $\mathbb{Z}[\sqrt{3}]$ (`3 ± 2√3, -3, -3`),
   and proves exact conditional Hamburger lifts at observed CSS fourth moments for `Q^+(5,2)`
   (`14 → 19`), `Q^-(7,2)` (`291 → 302`), `W(7,2)` (`1,451 → 1,516`), `Q^-(9,2)` (`6,501 → 6,937`),
   and `Q^+(9,2)` (`6,426 → 6,725`).
-/

namespace PauliContextualityAtlas.QuarticMomentHoggar

open PauliContextualityAtlas.ParityCircuitDuality

/-! ### Part 1. Universal Discrete Cauchy–Schwarz / Hamburger Quartic-Moment Inequality -/

/-- Sum of signed products `∑ f_i c_i`. -/
def sumProd : List (Int × Int) → Int
  | [] => 0
  | (f, c) :: rest => f * c + sumProd rest

/-- Sum of squared quadratic coefficients `∑ c_i^2`. -/
def sumSqRight : List (Int × Int) → Int
  | [] => 0
  | (_, c) :: rest => c * c + sumSqRight rest

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have heq : x * x = (-x) * (-x) := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [heq]
    exact Int.mul_nonneg hn hn

private theorem nonneg_of_pos_mul_nonneg {k x : Int} (hk : 0 < k) (h : 0 ≤ k * x) : 0 ≤ x := by
  by_cases hx : 0 ≤ x
  · exact hx
  · exfalso
    have hneg : 0 < -x := by omega
    have hpos : 0 < k * (-x) := Int.mul_pos hk hneg
    rw [Int.mul_neg] at hpos
    omega

private theorem cs_step_identity (k S T f c : Int) (hf : f * f = 1) :
    k * ((k + 1) * (S + c * c) - (T + f * c) * (T + f * c)) =
      (k + 1) * (k * S - T * T) + (T - k * f * c) * (T - k * f * c) := by
  have hf2 : (f * c) * (f * c) = c * c := by
    calc (f * c) * (f * c) = (f * f) * (c * c) := by
          rw [Int.mul_assoc, ← Int.mul_assoc c f c, Int.mul_comm c f, Int.mul_assoc, Int.mul_assoc]
      _ = 1 * (c * c) := by rw [hf]
      _ = c * c := Int.one_mul _
  have hkf : k * f * c = k * (f * c) := Int.mul_assoc k f c
  have hkf2 : (k * f * c) * (k * f * c) = k * k * (c * c) := by
    rw [hkf]
    calc (k * (f * c)) * (k * (f * c)) = (k * k) * ((f * c) * (f * c)) := by
          rw [Int.mul_assoc k (f * c), ← Int.mul_assoc (f * c) k (f * c), Int.mul_comm (f * c) k,
              Int.mul_assoc k (f * c), ← Int.mul_assoc k k]
      _ = k * k * (c * c) := by rw [hf2]
  have hlhs : (T + f * c) * (T + f * c) = T * T + 2 * (T * (f * c)) + c * c := by
    have h1 : (T + f * c) * (T + f * c) =
        T * T + T * (f * c) + ((f * c) * T + (f * c) * (f * c)) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
    rw [h1, Int.mul_comm (f * c) T, hf2]
    omega
  have hrhs : (T - k * f * c) * (T - k * f * c) =
      T * T - 2 * (k * (T * (f * c))) + k * k * (c * c) := by
    have hmul : T * (k * f * c) = k * (T * (f * c)) := by
      rw [Int.mul_assoc k f c, ← Int.mul_assoc T k (f * c), Int.mul_comm T k, Int.mul_assoc]
    calc (T - k * f * c) * (T - k * f * c)
        = T * T - T * (k * f * c) - (k * f * c) * T + (k * f * c) * (k * f * c) := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
          omega
      _ = T * T - 2 * (k * (T * (f * c))) + k * k * (c * c) := by
          rw [Int.mul_comm (k * f * c) T, hmul, hkf2]
          omega
  rw [hlhs, hrhs]
  have h1 : k * ((k + 1) * (S + c * c) - (T * T + 2 * (T * (f * c)) + c * c)) =
      k * (k * S + S + k * (c * c) - T * T - 2 * (T * (f * c))) := by
    congr 1
    rw [Int.add_mul, Int.one_mul, Int.mul_add]
    omega
  rw [h1]
  have h2 : k * (k * S + S + k * (c * c) - T * T - 2 * (T * (f * c))) =
      k * (k * S) + k * S + k * (k * (c * c)) - k * (T * T) - k * (2 * (T * (f * c))) := by
    rw [Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add]
  have h3 : (k + 1) * (k * S - T * T) = k * (k * S) - k * (T * T) + k * S - T * T := by
    rw [Int.add_mul, Int.one_mul, Int.mul_sub]
    omega
  have h4 : k * (k * (c * c)) = k * k * (c * c) := (Int.mul_assoc k k (c * c)).symm
  have h5 : k * (2 * (T * (f * c))) = 2 * (k * (T * (f * c))) := by
    rw [← Int.mul_assoc, Int.mul_comm k 2, Int.mul_assoc]
  rw [h2, h3, h4, h5]
  omega

/-- **Theorem 1A (Universal Discrete Cauchy–Schwarz for `±1` Signs):**
    For any list of pairs `(f_i, c_i)` with `f_i² = 1`,
    `(∑ f_i c_i)² ≤ m · ∑ c_i²`. -/
theorem cauchy_schwarz_pm1 (xs : List (Int × Int)) (hpm : ∀ p ∈ xs, p.1 * p.1 = 1) :
    sumProd xs * sumProd xs ≤ (xs.length : Int) * sumSqRight xs := by
  induction xs with
  | nil => simp [sumProd, sumSqRight]
  | cons p rest ih =>
    rcases p with ⟨f, c⟩
    have hf : f * f = 1 := hpm (f, c) List.mem_cons_self
    have hrest : ∀ q ∈ rest, q.1 * q.1 = 1 := fun q hq => hpm q (List.mem_cons_of_mem _ hq)
    have hih := ih hrest
    simp only [sumProd, sumSqRight, List.length_cons]
    have hlen : ((rest.length + 1 : Nat) : Int) = (rest.length : Int) + 1 := by omega
    rw [hlen]
    cases hrest_len : rest.length with
    | zero =>
      have hnil : rest = [] := List.eq_nil_of_length_eq_zero hrest_len
      subst hnil
      simp only [sumProd, sumSqRight, Int.add_zero]
      have hfc : (f * c) * (f * c) = c * c := by
        calc (f * c) * (f * c) = (f * f) * (c * c) := by
              rw [Int.mul_assoc, ← Int.mul_assoc c f c, Int.mul_comm c f, Int.mul_assoc, Int.mul_assoc]
          _ = 1 * (c * c) := by rw [hf]
          _ = c * c := Int.one_mul _
      rw [hfc]
      simp
    | succ k' =>
      let k : Int := ((k' + 1 : Nat) : Int)
      have hk_pos : 0 < k := by omega
      have hih' : 0 ≤ k * sumSqRight rest - sumProd rest * sumProd rest := by
        rw [hrest_len] at hih
        dsimp only [k]
        omega
      have hnonneg : 0 ≤ (k + 1) * (k * sumSqRight rest - sumProd rest * sumProd rest) +
          (sumProd rest - k * f * c) * (sumProd rest - k * f * c) := by
        have h1 : 0 ≤ (k + 1) * (k * sumSqRight rest - sumProd rest * sumProd rest) :=
          Int.mul_nonneg (by omega) hih'
        have h2 : 0 ≤ (sumProd rest - k * f * c) * (sumProd rest - k * f * c) := sq_nonneg _
        omega
      rw [← cs_step_identity k (sumSqRight rest) (sumProd rest) f c hf] at hnonneg
      have hdiff := nonneg_of_pos_mul_nonneg hk_pos hnonneg
      have hcomm : f * c + sumProd rest = sumProd rest + f * c := Int.add_comm _ _
      have hcomm2 : c * c + sumSqRight rest = sumSqRight rest + c * c := Int.add_comm _ _
      rw [hcomm, hcomm2]
      dsimp only [k] at hdiff
      omega

/-- **Theorem 1B (Universal Quartic-Moment Hamburger Ceiling):**
    Whenever `6 * β = ∑_{w ∈ S} f_w c_w` (`f_w ∈ {±1}`, `|S| = m`) and
    `∑_{w ∈ S} c_w² ≤ μ4 - m²`, then `36 * β² ≤ m * (μ4 - m²)`. -/
theorem hamburger_quartic_ceiling (pairs : List (Int × Int)) (β μ4 : Int)
    (hpm : ∀ p ∈ pairs, p.1 * p.1 = 1)
    (hbeta : 6 * β = sumProd pairs)
    (hmu4 : sumSqRight pairs ≤ μ4 - (pairs.length : Int) * (pairs.length : Int)) :
    36 * (β * β) ≤ (pairs.length : Int) * (μ4 - (pairs.length : Int) * (pairs.length : Int)) := by
  have hcs := cauchy_schwarz_pm1 pairs hpm
  rw [← hbeta] at hcs
  have h36 : (6 * β) * (6 * β) = 36 * (β * β) := by
    calc (6 * β) * (6 * β) = (6 * 6) * (β * β) := by
          rw [Int.mul_assoc, ← Int.mul_assoc β 6 β, Int.mul_comm β 6, Int.mul_assoc, Int.mul_assoc]
      _ = 36 * (β * β) := rfl
  rw [h36] at hcs
  have hm_nonneg : 0 ≤ (pairs.length : Int) := by omega
  have hmul : (pairs.length : Int) * sumSqRight pairs ≤
      (pairs.length : Int) * (μ4 - (pairs.length : Int) * (pairs.length : Int)) :=
    Int.mul_le_mul_of_nonneg_left hmu4 hm_nonneg
  exact Int.le_trans hcs hmul

/-! ### Part 2. Exhaustive `W(3,2)` Quartic Ceiling (`477 < 525`) & Exact Quartic Closure (`2 → 3`) -/

/-- Exact 4-bit bitwise XOR using GMP `+`, `/`, `%`. -/
def xor2 (a b : Nat) : Nat :=
  ((a % 2 + b % 2) % 2) +
  2 * (((a / 2) % 2 + (b / 2) % 2) % 2) +
  4 * (((a / 4) % 2 + (b / 4) % 2) % 2) +
  8 * (((a / 8) % 2 + (b / 8) % 2) % 2)

/-- Exact 4-bit `𝔽₂` inner product `⟨a, x⟩ mod 2` (gauge character on `W(3,2)`). -/
def dot4Bool (a x : Nat) : Bool :=
  (((a % 2) * (x % 2) +
    ((a / 2) % 2) * ((x / 2) % 2) +
    ((a / 4) % 2) * ((x / 4) % 2) +
    ((a / 8) % 2) * ((x / 8) % 2)) % 2) == 1

/-- Convert Boolean valuation (`false ↦ +1`, `true ↦ -1`) to `Int`. -/
def pm1 (b : Bool) : Int := if b then -1 else 1

def andPop2 (a b : Nat) : Nat :=
  (a % 2) * (b % 2) + ((a / 2) % 2) * ((b / 2) % 2)

def comm2 (u v : Nat) : Bool :=
  ((andPop2 (u % 4) (v / 4) + andPop2 (u / 4) (v % 4)) % 2) == 0

def negSign2 (u v : Nat) : Bool :=
  let ux := u % 4; let uz := u / 4
  let vx := v % 4; let vz := v / 4
  let w := xor2 u v
  let wx := w % 4; let wz := w / 4
  ((andPop2 ux uz + andPop2 vx vz + 2 * andPop2 uz vx + 4 - andPop2 wx wz) % 4) == 2

/-- All `15` signed contexts of `W(3,2)`. -/
def w32Lines : List SignedContext :=
  (List.range 15).flatMap fun i =>
    let u := i + 1
    (List.range 15).flatMap fun j =>
      let v := j + 1
      if u < v && comm2 u v then
        let w := xor2 u v
        if v < w then [⟨u, v, w, negSign2 u v⟩] else []
      else []

/-- The exact `3` lines `(u, v, neg)` of `W(3,2)` whose third point is `w ∈ {1..15}`. -/
def linesThrough (w : Nat) : List (Nat × Nat × Bool) :=
  w32Lines.filterMap fun c =>
    if c.u == w then some (c.v, c.w, c.neg)
    else if c.v == w then some (c.u, c.w, c.neg)
    else if c.w == w then some (c.u, c.v, c.neg)
    else none

/-- Exact Pauli coefficient `c_w(f)` in `A_f² = 15 I + ∑_{w=1..15} c_w(f) P_w`. -/
def w32Cw (f : Nat → Bool) (w : Nat) : Int :=
  (linesThrough w).foldl
    (fun acc t => acc + 2 * pm1 t.2.2 * pm1 (f t.1) * pm1 (f t.2.1)) 0

/-- Exact `(f(w), c_w(f))` pairs for `w = 1, ..., 15`. -/
def w32Pairs (f : Nat → Bool) : List (Int × Int) :=
  (List.range 15).map fun i => (pm1 (f (i + 1)), w32Cw f (i + 1))

/-- Exact normalized fourth moment `Tr(A_f⁴) / 4 = 15² + ∑_{w=1..15} c_w(f)²`. -/
def w32Tr4Norm (f : Nat → Bool) : Int :=
  225 + sumSqRight (w32Pairs f)

/-- Apply the 4-bit gauge character `a ∈ {0..15}`: `f'(x) = f(x) ⊕ ⟨a, x⟩`. -/
def gaugeShift (a : Nat) (f : Nat → Bool) (x : Nat) : Bool :=
  xor (f x) (dot4Bool a x)

/-- Canonical gauge selector making `f'(1) = f'(2) = f'(4) = f'(8) = false`. -/
def canonicalGauge (f : Nat → Bool) : Nat :=
  (if f 1 then 1 else 0) +
  (if f 2 then 2 else 0) +
  (if f 4 then 4 else 0) +
  (if f 8 then 8 else 0)

/-- Map a gauge-fixed valuation `f` (`f 1 = f 2 = f 4 = f 8 = false`) to its 11-bit mask `< 2048`. -/
def maskOfGaugeFixed (f : Nat → Bool) : Nat :=
  (if f 3 then 1 else 0) + (if f 5 then 2 else 0) + (if f 6 then 4 else 0) +
  (if f 7 then 8 else 0) + (if f 9 then 16 else 0) + (if f 10 then 32 else 0) +
  (if f 11 then 64 else 0) + (if f 12 then 128 else 0) + (if f 13 then 256 else 0) +
  (if f 14 then 512 else 0) + (if f 15 then 1024 else 0)

/-- Reconstruct the gauge-fixed valuation `Nat → Bool` from an 11-bit mask `m < 2048`. -/
def valOfGaugeMask (m : Nat) (x : Nat) : Bool :=
  match x with
  | 3 => (m % 2) == 1
  | 5 => ((m / 2) % 2) == 1
  | 6 => ((m / 4) % 2) == 1
  | 7 => ((m / 8) % 2) == 1
  | 9 => ((m / 16) % 2) == 1
  | 10 => ((m / 32) % 2) == 1
  | 11 => ((m / 64) % 2) == 1
  | 12 => ((m / 128) % 2) == 1
  | 13 => ((m / 256) % 2) == 1
  | 14 => ((m / 512) % 2) == 1
  | 15 => ((m / 1024) % 2) == 1
  | _ => false

def w32PtLines : List (List (Nat × Nat × Bool)) :=
  (List.range 15).map fun i => linesThrough (i + 1)

/-- Pure-`Nat` squared coefficient `cw²` for a 3-line star `[(u0,v0,n0), (u1,v1,n1), (u2,v2,n2)]`:
    if all 3 signs agree then `cw = ±6 ⇒ cw² = 36`, else `cw = ±2 ⇒ cw² = 4`! -/
def starCwSqNat (f : Nat → Bool) : List (Nat × Nat × Bool) → Nat
  | [(u0, v0, n0), (u1, v1, n1), (u2, v2, n2)] =>
    let s0 := xor n0 (xor (f u0) (f v0))
    let s1 := xor n1 (xor (f u1) (f v1))
    let s2 := xor n2 (xor (f u2) (f v2))
    if s0 == s1 && s1 == s2 then 36 else 4
  | _ => 0

def w32Tr4NatAux (ptLs : List (List (Nat × Nat × Bool))) (m : Nat) : Nat :=
  let f := valOfGaugeMask m
  225 + ptLs.foldl (fun acc ls => acc + starCwSqNat f ls) 0

/-- Single-pass pure-`Nat` kernel check over all `2,048` gauge-fixed valuations (`× 16 = 32,768`):
    certifies `Tr(A_f⁴)/4 ≤ 477`, exact histogram `(240, 480, 720, 288, 320)`, `3` lines/pt, `15` lines! -/
def auditW32Gauge2048 : Bool :=
  let ptLs := w32PtLines
  let (allLe477, c285, c381, c413, c445, c477) :=
    (List.range 2048).foldl (fun (ok, a, b, c, d, e) m =>
      let v := w32Tr4NatAux ptLs m
      (ok && decide (v ≤ 477),
       if v == 285 then a + 1 else a,
       if v == 381 then b + 1 else b,
       if v == 413 then c + 1 else c,
       if v == 445 then d + 1 else d,
       if v == 477 then e + 1 else e)) (true, 0, 0, 0, 0, 0)
  w32Lines.length == 15 &&
  ptLs.all (fun ls => ls.length == 3) &&
  allLe477 &&
  c285 == 240 && c381 == 480 && c413 == 720 && c445 == 288 && c477 == 320 &&
  (c285 + c381 + c413 + c445 + c477 == 2048)

private theorem auditW32Gauge2048_ok : auditW32Gauge2048 = true := by
  decide +kernel

private theorem w32_all_gauge_le_477 :
    let ptLs := w32PtLines
    (List.range 2048).all (fun m => decide (w32Tr4NatAux ptLs m ≤ 477)) = true := by
  decide +kernel

private theorem starCwSqNat_eq (f : Nat → Bool) (ls : List (Nat × Nat × Bool)) (hlen : ls.length = 3) :
    (starCwSqNat f ls : Int) =
      let cw := ls.foldl (fun s t => s + 2 * pm1 t.2.2 * pm1 (f t.1) * pm1 (f t.2.1)) 0
      cw * cw := by
  rcases ls with _ | ⟨⟨u0, v0, n0⟩, _ | ⟨⟨u1, v1, n1⟩, _ | ⟨⟨u2, v2, n2⟩, _ | _⟩⟩⟩ <;>
    simp at hlen
  unfold starCwSqNat
  simp only [List.foldl]
  have h3 : ∀ (a0 b0 c0 a1 b1 c1 a2 b2 c2 : Bool),
      (((if (xor c0 (xor a0 b0) == xor c1 (xor a1 b1) && xor c1 (xor a1 b1) == xor c2 (xor a2 b2))
        then 36 else 4) : Nat) : Int) =
      (0 + 2 * pm1 c0 * pm1 a0 * pm1 b0 + 2 * pm1 c1 * pm1 a1 * pm1 b1 + 2 * pm1 c2 * pm1 a2 * pm1 b2) *
      (0 + 2 * pm1 c0 * pm1 a0 * pm1 b0 + 2 * pm1 c1 * pm1 a1 * pm1 b1 + 2 * pm1 c2 * pm1 a2 * pm1 b2) := by
    intro a0 b0 c0 a1 b1 c1 a2 b2 c2
    have hx : ∀ x y z : Bool, 2 * pm1 z * pm1 x * pm1 y = 2 * pm1 (xor z (xor x y)) := by
      intro x y z; cases x <;> cases y <;> cases z <;> decide
    rw [hx a0 b0 c0, hx a1 b1 c1, hx a2 b2 c2]
    cases xor c0 (xor a0 b0) <;> cases xor c1 (xor a1 b1) <;> cases xor c2 (xor a2 b2) <;> decide
  exact h3 (f u0) (f v0) n0 (f u1) (f v1) n1 (f u2) (f v2) n2

private theorem pm1_xor (a b : Bool) : pm1 (xor a b) = pm1 a * pm1 b := by
  cases a <;> cases b <;> rfl

private theorem pm1_sq (b : Bool) : pm1 b * pm1 b = 1 := by
  cases b <;> rfl

private theorem w32_ptLines_dot4_ok :
    (List.range 16).all (fun a =>
      (List.range 15).all (fun i =>
        let w := i + 1
        (linesThrough w).all (fun t =>
          xor (dot4Bool a t.1) (dot4Bool a t.2.1) == dot4Bool a w))) = true := by
  decide +kernel

private theorem canonicalGauge_lt (f : Nat → Bool) : canonicalGauge f < 16 := by
  unfold canonicalGauge
  cases f 1 <;> cases f 2 <;> cases f 4 <;> cases f 8 <;> decide

private theorem dot4_canonical (f : Nat → Bool) :
    gaugeShift (canonicalGauge f) f 1 = false ∧
    gaugeShift (canonicalGauge f) f 2 = false ∧
    gaugeShift (canonicalGauge f) f 4 = false ∧
    gaugeShift (canonicalGauge f) f 8 = false := by
  unfold gaugeShift canonicalGauge dot4Bool
  cases f 1 <;> cases f 2 <;> cases f 4 <;> cases f 8 <;> decide

private theorem bool_ite_le (b : Bool) (n : Nat) : (if b then n else 0) ≤ n := by
  cases b <;> simp

private theorem maskOfGaugeFixed_lt (f : Nat → Bool) : maskOfGaugeFixed f < 2048 := by
  unfold maskOfGaugeFixed
  have h0 := bool_ite_le (f 3) 1; have h1 := bool_ite_le (f 5) 2
  have h2 := bool_ite_le (f 6) 4; have h3 := bool_ite_le (f 7) 8
  have h4 := bool_ite_le (f 9) 16; have h5 := bool_ite_le (f 10) 32
  have h6 := bool_ite_le (f 11) 64; have h7 := bool_ite_le (f 12) 128
  have h8 := bool_ite_le (f 13) 256; have h9 := bool_ite_le (f 14) 512
  have h10 := bool_ite_le (f 15) 1024
  omega

private theorem valOfGaugeMask_eq_on_1_to_15 (f : Nat → Bool)
    (h1 : f 1 = false) (h2 : f 2 = false) (h4 : f 4 = false) (h8 : f 8 = false) :
    ∀ x ∈ (List.range 15).map (· + 1), valOfGaugeMask (maskOfGaugeFixed f) x = f x := by
  have hb_bit : ∀ (b : Bool), (if b then (1 : Nat) else 0) < 2 := fun b => by cases b <;> decide
  have hbit_eq : ∀ (b : Bool) (n : Nat), n = (if b then 1 else 0) → (n == 1) = b := by
    intro b n hn; subst hn; cases b <;> rfl
  let a0 := if f 3 then 1 else 0; let a1 := if f 5 then 1 else 0
  let a2 := if f 6 then 1 else 0; let a3 := if f 7 then 1 else 0
  let a4 := if f 9 then 1 else 0; let a5 := if f 10 then 1 else 0
  let a6 := if f 11 then 1 else 0; let a7 := if f 12 then 1 else 0
  let a8 := if f 13 then 1 else 0; let a9 := if f 14 then 1 else 0
  let a10 := if f 15 then 1 else 0
  have ha0 := hb_bit (f 3); have ha1 := hb_bit (f 5); have ha2 := hb_bit (f 6)
  have ha3 := hb_bit (f 7); have ha4 := hb_bit (f 9); have ha5 := hb_bit (f 10)
  have ha6 := hb_bit (f 11); have ha7 := hb_bit (f 12); have ha8 := hb_bit (f 13)
  have ha9 := hb_bit (f 14); have ha10 := hb_bit (f 15)
  have hm_eq : maskOfGaugeFixed f =
      a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5 +
      64 * a6 + 128 * a7 + 256 * a8 + 512 * a9 + 1024 * a10 := by
    unfold maskOfGaugeFixed
    dsimp only [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]
    have e1 : (if f 5 then 2 else 0) = 2 * (if f 5 then 1 else 0) := by cases f 5 <;> rfl
    have e2 : (if f 6 then 4 else 0) = 4 * (if f 6 then 1 else 0) := by cases f 6 <;> rfl
    have e3 : (if f 7 then 8 else 0) = 8 * (if f 7 then 1 else 0) := by cases f 7 <;> rfl
    have e4 : (if f 9 then 16 else 0) = 16 * (if f 9 then 1 else 0) := by cases f 9 <;> rfl
    have e5 : (if f 10 then 32 else 0) = 32 * (if f 10 then 1 else 0) := by cases f 10 <;> rfl
    have e6 : (if f 11 then 64 else 0) = 64 * (if f 11 then 1 else 0) := by cases f 11 <;> rfl
    have e7 : (if f 12 then 128 else 0) = 128 * (if f 12 then 1 else 0) := by cases f 12 <;> rfl
    have e8 : (if f 13 then 256 else 0) = 256 * (if f 13 then 1 else 0) := by cases f 13 <;> rfl
    have e9 : (if f 14 then 512 else 0) = 512 * (if f 14 then 1 else 0) := by cases f 14 <;> rfl
    have e10 : (if f 15 then 1024 else 0) = 1024 * (if f 15 then 1 else 0) := by cases f 15 <;> rfl
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]
  intro x hx
  simp only [List.mem_map, List.mem_range] at hx
  rcases hx with ⟨i, hi, rfl⟩
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
         i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [valOfGaugeMask, h1]
  · simp [valOfGaugeMask, h2]
  · simp only [valOfGaugeMask, hm_eq]; exact hbit_eq (f 3) _ (by omega)
  · simp [valOfGaugeMask, h4]
  · simp only [valOfGaugeMask, hm_eq]; exact hbit_eq (f 5) _ (by omega)
  · simp only [valOfGaugeMask, hm_eq]; exact hbit_eq (f 6) _ (by omega)
  · simp only [valOfGaugeMask, hm_eq]; exact hbit_eq (f 7) _ (by omega)
  · simp [valOfGaugeMask, h8]
  · simp only [valOfGaugeMask, hm_eq]; exact hbit_eq (f 9) _ (by omega)
  · simp only [valOfGaugeMask, hm_eq]; exact hbit_eq (f 10) _ (by omega)
  · simp only [valOfGaugeMask, hm_eq]; exact hbit_eq (f 11) _ (by omega)
  · simp only [valOfGaugeMask, hm_eq]; exact hbit_eq (f 12) _ (by omega)
  · simp only [valOfGaugeMask, hm_eq]; exact hbit_eq (f 13) _ (by omega)
  · simp only [valOfGaugeMask, hm_eq]; exact hbit_eq (f 14) _ (by omega)
  · simp only [valOfGaugeMask, hm_eq]; exact hbit_eq (f 15) _ (by omega)

private theorem w32_cw_gauge_scale (a : Nat) (ha : a < 16) (f : Nat → Bool) (i : Nat) (hi : i < 15) :
    w32Cw (gaugeShift a f) (i + 1) = pm1 (dot4Bool a (i + 1)) * w32Cw f (i + 1) := by
  have hall := List.all_eq_true.mp (List.all_eq_true.mp w32_ptLines_dot4_ok a (List.mem_range.mpr ha))
    i (List.mem_range.mpr hi)
  have hfold : ∀ (ls : List (Nat × Nat × Bool)) (init : Int),
      (∀ t ∈ ls, xor (dot4Bool a t.1) (dot4Bool a t.2.1) = dot4Bool a (i + 1)) →
      ls.foldl (fun acc t => acc + 2 * pm1 t.2.2 * pm1 (gaugeShift a f t.1) * pm1 (gaugeShift a f t.2.1))
        (pm1 (dot4Bool a (i + 1)) * init) =
      pm1 (dot4Bool a (i + 1)) *
        ls.foldl (fun acc t => acc + 2 * pm1 t.2.2 * pm1 (f t.1) * pm1 (f t.2.1)) init := by
    intro ls
    induction ls with
    | nil => intro init _; rfl
    | cons t rest ih =>
      intro init hls
      rcases t with ⟨u, v, neg⟩
      have ht : xor (dot4Bool a u) (dot4Bool a v) = dot4Bool a (i + 1) :=
        hls (u, v, neg) List.mem_cons_self
      have hrest : ∀ q ∈ rest, xor (dot4Bool a q.1) (dot4Bool a q.2.1) = dot4Bool a (i + 1) :=
        fun q hq => hls q (List.mem_cons_of_mem _ hq)
      simp only [List.foldl]
      have hterm :
          2 * pm1 neg * pm1 (gaugeShift a f u) * pm1 (gaugeShift a f v) =
          pm1 (dot4Bool a (i + 1)) * (2 * pm1 neg * pm1 (f u) * pm1 (f v)) := by
        unfold gaugeShift
        rw [← ht]
        cases neg <;> cases f u <;> cases f v <;> cases dot4Bool a u <;> cases dot4Bool a v <;> decide
      rw [hterm, ← Int.mul_add]
      exact ih (init + 2 * pm1 neg * pm1 (f u) * pm1 (f v)) hrest
  unfold w32Cw
  have h0 := hfold (linesThrough (i + 1)) 0
    (fun t ht => beq_iff_eq.mp (List.all_eq_true.mp hall t ht))
  simpa only [Int.mul_zero] using h0

private theorem w32Tr4Norm_gauge_inv (a : Nat) (ha : a < 16) (f : Nat → Bool) :
    w32Tr4Norm (gaugeShift a f) = w32Tr4Norm f := by
  unfold w32Tr4Norm w32Pairs
  congr 1
  have haux : ∀ (idxs : List Nat), (∀ i ∈ idxs, i < 15) →
      sumSqRight (idxs.map fun i => (pm1 (gaugeShift a f (i + 1)), w32Cw (gaugeShift a f) (i + 1))) =
      sumSqRight (idxs.map fun i => (pm1 (f (i + 1)), w32Cw f (i + 1))) := by
    intro idxs
    induction idxs with
    | nil => intro _; rfl
    | cons i rest ih =>
      intro hlt
      have hi : i < 15 := hlt i List.mem_cons_self
      have hrest := ih (fun j hj => hlt j (List.mem_cons_of_mem _ hj))
      simp only [List.map, sumSqRight, hrest]
      rw [w32_cw_gauge_scale a ha f i hi]
      have hsq : (pm1 (dot4Bool a (i + 1)) * w32Cw f (i + 1)) *
                 (pm1 (dot4Bool a (i + 1)) * w32Cw f (i + 1)) =
                 w32Cw f (i + 1) * w32Cw f (i + 1) := by
        cases dot4Bool a (i + 1)
        · simp [pm1]
        · simp only [pm1, ↓reduceIte, Int.neg_mul, Int.one_mul, Int.mul_neg, Int.neg_neg]
      rw [hsq]
  exact haux (List.range 15) (fun i hi => List.mem_range.mp hi)

private theorem w32_ptLines_len3 :
    (List.range 15).all (fun i => (linesThrough (i + 1)).length == 3) = true := by
  decide +kernel

private theorem w32Tr4NatAux_eq_tr4Norm (m : Nat) :
    (w32Tr4NatAux w32PtLines m : Int) = w32Tr4Norm (valOfGaugeMask m) := by
  unfold w32Tr4NatAux w32PtLines w32Tr4Norm w32Pairs
  dsimp only
  have hfold_sum : ∀ (idxs : List Nat) (acc : Nat), (∀ i ∈ idxs, i < 15) →
      (Int.ofNat ((idxs.map fun i => linesThrough (i + 1)).foldl
        (fun a ls => a + starCwSqNat (valOfGaugeMask m) ls) acc)) =
      (acc : Int) + sumSqRight (idxs.map fun i => (pm1 (valOfGaugeMask m (i + 1)), w32Cw (valOfGaugeMask m) (i + 1))) := by
    intro idxs
    induction idxs with
    | nil => intro acc _; simp [sumSqRight]
    | cons i rest ih =>
      intro acc hlt
      have hi := hlt i List.mem_cons_self
      have hlen3 : (linesThrough (i + 1)).length = 3 :=
        beq_iff_eq.mp (List.all_eq_true.mp w32_ptLines_len3 i (List.mem_range.mpr hi))
      simp only [List.map, List.foldl, sumSqRight]
      rw [ih (acc + starCwSqNat (valOfGaugeMask m) (linesThrough (i + 1)))
          (fun j hj => hlt j (List.mem_cons_of_mem _ hj))]
      have hsq := starCwSqNat_eq (valOfGaugeMask m) (linesThrough (i + 1)) hlen3
      dsimp only at hsq
      unfold w32Cw
      omega
  have h0 := hfold_sum (List.range 15) 0 (fun i hi => List.mem_range.mp hi)
  change (225 : Int) + Int.ofNat (((List.range 15).map fun i => linesThrough (i + 1)).foldl
    (fun a ls => a + starCwSqNat (valOfGaugeMask m) ls) 0) = _
  rw [h0]
  omega

private theorem w32Tr4Norm_congr (f g : Nat → Bool)
    (heq : ∀ x ∈ (List.range 15).map (· + 1), f x = g x) :
    w32Tr4Norm f = w32Tr4Norm g := by
  have hpts_in : (List.range 15).all (fun i =>
      (linesThrough (i + 1)).all (fun t => decide (1 ≤ t.1 ∧ t.1 ≤ 15 ∧ 1 ≤ t.2.1 ∧ t.2.1 ≤ 15))) = true := by
    decide +kernel
  have hcw : ∀ i, i < 15 → w32Cw f (i + 1) = w32Cw g (i + 1) := by
    intro i hi
    have hli := List.all_eq_true.mp hpts_in i (List.mem_range.mpr hi)
    unfold w32Cw
    have hfold : ∀ (ls : List (Nat × Nat × Bool)) (init : Int),
        (∀ t ∈ ls, 1 ≤ t.1 ∧ t.1 ≤ 15 ∧ 1 ≤ t.2.1 ∧ t.2.1 ≤ 15) →
        ls.foldl (fun acc t => acc + 2 * pm1 t.2.2 * pm1 (f t.1) * pm1 (f t.2.1)) init =
        ls.foldl (fun acc t => acc + 2 * pm1 t.2.2 * pm1 (g t.1) * pm1 (g t.2.1)) init := by
      intro ls
      induction ls with
      | nil => intro init _; rfl
      | cons t rest ih =>
        intro init hls
        rcases t with ⟨u, v, neg⟩
        have ht : 1 ≤ u ∧ u ≤ 15 ∧ 1 ≤ v ∧ v ≤ 15 := hls (u, v, neg) List.mem_cons_self
        have hu : f u = g u := heq u (List.mem_map.mpr ⟨u - 1, List.mem_range.mpr (by omega), by omega⟩)
        have hv : f v = g v := heq v (List.mem_map.mpr ⟨v - 1, List.mem_range.mpr (by omega), by omega⟩)
        simp only [List.foldl, hu, hv]
        exact ih _ (fun q hq => hls q (List.mem_cons_of_mem _ hq))
    exact hfold (linesThrough (i + 1)) 0
      (fun t ht => decide_eq_true_eq.mp (List.all_eq_true.mp hli t ht))
  unfold w32Tr4Norm w32Pairs
  congr 1
  have haux : ∀ (idxs : List Nat), (∀ i ∈ idxs, i < 15) →
      sumSqRight (idxs.map fun i => (pm1 (f (i + 1)), w32Cw f (i + 1))) =
      sumSqRight (idxs.map fun i => (pm1 (g (i + 1)), w32Cw g (i + 1))) := by
    intro idxs
    induction idxs with
    | nil => intro _; rfl
    | cons i rest ih =>
      intro hlt
      simp only [List.map, sumSqRight, hcw i (hlt i List.mem_cons_self),
                 ih (fun j hj => hlt j (List.mem_cons_of_mem _ hj))]
  exact haux (List.range 15) (fun i hi => List.mem_range.mp hi)

/-- **Theorem 2A (Unconditional Exhaustive `W(3,2)` Quartic Ceiling: `Tr(A_f⁴)/4 ≤ 477 < 525`):**
    For EVERY Boolean valuation `f : Nat → Bool` (all `2^15 = 32,768` valuations simultaneously!),
    `w32Tr4Norm f ≤ 477` — strictly `48` below Okumura's cubic-extremizer fourth moment `525`! -/
theorem w32_tr4_le_477 (f : Nat → Bool) : w32Tr4Norm f ≤ 477 := by
  let a := canonicalGauge f
  have ha : a < 16 := canonicalGauge_lt f
  let f' := gaugeShift a f
  have hinv : w32Tr4Norm f' = w32Tr4Norm f := w32Tr4Norm_gauge_inv a ha f
  have hcan := dot4_canonical f
  let m := maskOfGaugeFixed f'
  have hm : m < 2048 := maskOfGaugeFixed_lt f'
  have hcongr : w32Tr4Norm (valOfGaugeMask m) = w32Tr4Norm f' :=
    w32Tr4Norm_congr (valOfGaugeMask m) f'
      (valOfGaugeMask_eq_on_1_to_15 f' hcan.1 hcan.2.1 hcan.2.2.1 hcan.2.2.2)
  have hle_nat : w32Tr4NatAux w32PtLines m ≤ 477 :=
    decide_eq_true_eq.mp (List.all_eq_true.mp w32_all_gauge_le_477 m (List.mem_range.mpr hm))
  have hle : (w32Tr4NatAux w32PtLines m : Int) ≤ 477 := by omega
  rw [w32Tr4NatAux_eq_tr4Norm m, hcongr, hinv] at hle
  exact hle

/-- Exact algebraic line-term identity: each line `(u,v,w,neg)` contributes `2 * lineTerm` to
    each of its `3` endpoints (`6 * lineTerm` total), and `lineTerm f c = 1 - 2 * viol(c)`! -/
private def lineTerm (f : Nat → Bool) (c : SignedContext) : Int :=
  pm1 c.neg * pm1 (f c.u) * pm1 (f c.v) * pm1 (f c.w)

private theorem lineTerm_eq_viol (f : Nat → Bool) (c : SignedContext) :
    lineTerm f c = 1 - 2 * (if isViolated f c then (1 : Int) else 0) := by
  unfold lineTerm isViolated coboundary pm1
  cases c.neg <;> cases f c.u <;> cases f c.v <;> cases f c.w <;> decide

private theorem w32_cw_cons (c : SignedContext) (rest : List SignedContext) (f : Nat → Bool) (w : Nat) :
    ((c :: rest).filterMap fun x =>
      if x.u == w then some (x.v, x.w, x.neg)
      else if x.v == w then some (x.u, x.w, x.neg)
      else if x.w == w then some (x.u, x.v, x.neg)
      else none).foldl (fun acc t => acc + 2 * pm1 t.2.2 * pm1 (f t.1) * pm1 (f t.2.1)) 0 =
    (if c.u == w then 2 * pm1 c.neg * pm1 (f c.v) * pm1 (f c.w)
     else if c.v == w then 2 * pm1 c.neg * pm1 (f c.u) * pm1 (f c.w)
     else if c.w == w then 2 * pm1 c.neg * pm1 (f c.u) * pm1 (f c.v)
     else 0) +
    (rest.filterMap fun x =>
      if x.u == w then some (x.v, x.w, x.neg)
      else if x.v == w then some (x.u, x.w, x.neg)
      else if x.w == w then some (x.u, x.v, x.neg)
      else none).foldl (fun acc t => acc + 2 * pm1 t.2.2 * pm1 (f t.1) * pm1 (f t.2.1)) 0 := by
  have hshift : ∀ (ts : List (Nat × Nat × Bool)) (init : Int),
      ts.foldl (fun acc t => acc + 2 * pm1 t.2.2 * pm1 (f t.1) * pm1 (f t.2.1)) init =
      init + ts.foldl (fun acc t => acc + 2 * pm1 t.2.2 * pm1 (f t.1) * pm1 (f t.2.1)) 0 := by
    intro ts
    induction ts with
    | nil => intro init; simp
    | cons t rs ih =>
      intro init
      simp only [List.foldl, Int.zero_add]
      rw [ih, ih (2 * pm1 t.2.2 * pm1 (f t.1) * pm1 (f t.2.1))]
      omega
  simp only [List.filterMap]
  by_cases hu : c.u == w
  · simp only [hu, ↓reduceIte, List.foldl, Int.zero_add]; exact hshift _ _
  · simp only [hu, Bool.false_eq_true, ↓reduceIte]
    by_cases hv : c.v == w
    · simp only [hv, ↓reduceIte, List.foldl, Int.zero_add]; exact hshift _ _
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      by_cases hw : c.w == w
      · simp only [hw, ↓reduceIte, List.foldl, Int.zero_add]; exact hshift _ _
      · simp only [hw, Bool.false_eq_true, ↓reduceIte, Int.zero_add]

private theorem sumProd_indicator_line (c : SignedContext) (f : Nat → Bool)
    (hu : 1 ≤ c.u ∧ c.u ≤ 15) (hv : 1 ≤ c.v ∧ c.v ≤ 15) (hw : 1 ≤ c.w ∧ c.w ≤ 15)
    (huv : c.u ≠ c.v) (huw : c.u ≠ c.w) (hvw : c.v ≠ c.w) :
    sumProd ((List.range 15).map fun i =>
      let w := i + 1
      (pm1 (f w),
        if c.u == w then 2 * pm1 c.neg * pm1 (f c.v) * pm1 (f c.w)
        else if c.v == w then 2 * pm1 c.neg * pm1 (f c.u) * pm1 (f c.w)
        else if c.w == w then 2 * pm1 c.neg * pm1 (f c.u) * pm1 (f c.v)
        else 0)) = 6 * lineTerm f c := by
  have h1 : pm1 (f c.u) * (2 * pm1 c.neg * pm1 (f c.v) * pm1 (f c.w)) = 2 * lineTerm f c := by
    unfold lineTerm; cases c.neg <;> cases f c.u <;> cases f c.v <;> cases f c.w <;> decide
  have h2 : pm1 (f c.v) * (2 * pm1 c.neg * pm1 (f c.u) * pm1 (f c.w)) = 2 * lineTerm f c := by
    unfold lineTerm; cases c.neg <;> cases f c.u <;> cases f c.v <;> cases f c.w <;> decide
  have h3 : pm1 (f c.w) * (2 * pm1 c.neg * pm1 (f c.u) * pm1 (f c.v)) = 2 * lineTerm f c := by
    unfold lineTerm; cases c.neg <;> cases f c.u <;> cases f c.v <;> cases f c.w <;> decide
  have hsplit : ∀ (idxs : List Nat) (a b : Nat → Int),
      sumProd (idxs.map fun i => (pm1 (f (i + 1)), a i + b i)) =
      sumProd (idxs.map fun i => (pm1 (f (i + 1)), a i)) +
      sumProd (idxs.map fun i => (pm1 (f (i + 1)), b i)) := by
    intro idxs a b
    induction idxs with
    | nil => rfl
    | cons i rs ih => simp only [List.map, sumProd, Int.mul_add, ih]; omega
  have hind : ∀ (n k : Nat) (val : Int), 1 ≤ k → k ≤ n →
      sumProd ((List.range n).map fun i => (pm1 (f (i + 1)), if k == i + 1 then val else 0)) =
        pm1 (f k) * val := by
    intro n
    induction n with
    | zero => intro k _ h1 hk; omega
    | succ m ih =>
      intro k val h1 hk
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
      have happ : ∀ (xs ys : List (Int × Int)), sumProd (xs ++ ys) = sumProd xs + sumProd ys := by
        intro xs ys; induction xs with
        | nil => simp [sumProd]
        | cons p rs ihrs => simp only [List.cons_append, sumProd, ihrs]; omega
      rw [happ]
      simp only [sumProd, Int.add_zero]
      by_cases hkm : k = m + 1
      · subst hkm
        have hzero : ∀ (r : Nat), r ≤ m →
            sumProd ((List.range r).map fun i => (pm1 (f (i + 1)), if m + 1 == i + 1 then val else 0)) = 0 := by
          intro r; induction r with
          | zero => intro _; rfl
          | succ s ihs =>
            intro hs
            rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, happ, ihs (by omega)]
            have hne : (m + 1 == s + 1) = false := beq_false_of_ne (by omega)
            simp [sumProd, hne]
        rw [hzero m (Nat.le_refl m), beq_self_eq_true]
        simp
      · have hne : (k == m + 1) = false := beq_false_of_ne hkm
        rw [ih k val h1 (by omega), hne]
        simp
  have hdecomp : ∀ i,
      (if c.u == i + 1 then 2 * pm1 c.neg * pm1 (f c.v) * pm1 (f c.w)
       else if c.v == i + 1 then 2 * pm1 c.neg * pm1 (f c.u) * pm1 (f c.w)
       else if c.w == i + 1 then 2 * pm1 c.neg * pm1 (f c.u) * pm1 (f c.v)
       else 0) =
      (if c.u == i + 1 then 2 * pm1 c.neg * pm1 (f c.v) * pm1 (f c.w) else 0) +
      ((if c.v == i + 1 then 2 * pm1 c.neg * pm1 (f c.u) * pm1 (f c.w) else 0) +
       (if c.w == i + 1 then 2 * pm1 c.neg * pm1 (f c.u) * pm1 (f c.v) else 0)) := by
    intro i
    by_cases e1 : c.u == i + 1
    · have e2 : (c.v == i + 1) = false := beq_false_of_ne (fun h => huv ((beq_iff_eq.mp e1).trans h.symm))
      have e3 : (c.w == i + 1) = false := beq_false_of_ne (fun h => huw ((beq_iff_eq.mp e1).trans h.symm))
      simp [e1, e2, e3]
    · by_cases e2 : c.v == i + 1
      · have e3 : (c.w == i + 1) = false := beq_false_of_ne (fun h => hvw ((beq_iff_eq.mp e2).trans h.symm))
        simp [e1, e2, e3]
      · by_cases e3 : c.w == i + 1 <;> simp [e1, e2, e3]
  have hmap_eq :
      ((List.range 15).map fun i =>
        let w := i + 1
        (pm1 (f w),
          if c.u == w then 2 * pm1 c.neg * pm1 (f c.v) * pm1 (f c.w)
          else if c.v == w then 2 * pm1 c.neg * pm1 (f c.u) * pm1 (f c.w)
          else if c.w == w then 2 * pm1 c.neg * pm1 (f c.u) * pm1 (f c.v)
          else 0)) =
      ((List.range 15).map fun i =>
        (pm1 (f (i + 1)),
          (if c.u == i + 1 then 2 * pm1 c.neg * pm1 (f c.v) * pm1 (f c.w) else 0) +
          ((if c.v == i + 1 then 2 * pm1 c.neg * pm1 (f c.u) * pm1 (f c.w) else 0) +
           (if c.w == i + 1 then 2 * pm1 c.neg * pm1 (f c.u) * pm1 (f c.v) else 0)))) := by
    refine List.map_congr_left fun i _ => ?_
    exact congrArg (Prod.mk _) (hdecomp i)
  rw [hmap_eq, hsplit, hsplit,
      hind 15 c.u _ hu.1 hu.2, hind 15 c.v _ hv.1 hv.2, hind 15 c.w _ hw.1 hw.2, h1, h2, h3]
  omega

/-- Universal exact third-moment identity for ANY valid list of distinct-endpoint lines in `1..15`
    (zero unfolding of `w32Lines`, O(1) instant proof!). -/
private theorem sumProd_lines_eq_six_beta (ls : List SignedContext) (f : Nat → Bool)
    (hvalid : ∀ c ∈ ls, 1 ≤ c.u ∧ c.u ≤ 15 ∧ 1 ≤ c.v ∧ c.v ≤ 15 ∧ 1 ≤ c.w ∧ c.w ≤ 15 ∧
      c.u ≠ c.v ∧ c.u ≠ c.w ∧ c.v ≠ c.w) :
    sumProd ((List.range 15).map fun i =>
      let w := i + 1
      (pm1 (f w),
        (ls.filterMap fun c =>
          if c.u == w then some (c.v, c.w, c.neg)
          else if c.v == w then some (c.u, c.w, c.neg)
          else if c.w == w then some (c.u, c.v, c.neg)
          else none).foldl (fun acc t => acc + 2 * pm1 t.2.2 * pm1 (f t.1) * pm1 (f t.2.1)) 0)) =
    6 * ((ls.length : Int) - 2 * (violCount ls f : Int)) := by
  induction ls with
  | nil =>
    have h0 : ∀ (r : Nat), sumProd ((List.range r).map fun i => (pm1 (f (i + 1)), (0 : Int))) = 0 := by
      intro r; induction r with
      | zero => rfl
      | succ s ihs =>
        rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
        have happ : ∀ (xs ys : List (Int × Int)), sumProd (xs ++ ys) = sumProd xs + sumProd ys := by
          intro xs ys; induction xs with
          | nil => simp [sumProd]
          | cons p rs ihrs => simp only [List.cons_append, sumProd, ihrs]; omega
        rw [happ, ihs]; simp [sumProd]
    simpa [violCount] using h0 15
  | cons c rest ih =>
    have hc := hvalid c List.mem_cons_self
    have hrest := ih (fun q hq => hvalid q (List.mem_cons_of_mem _ hq))
    have hsplit : ∀ (idxs : List Nat) (a b : Nat → Int),
        sumProd (idxs.map fun i => (pm1 (f (i + 1)), a i + b i)) =
        sumProd (idxs.map fun i => (pm1 (f (i + 1)), a i)) +
        sumProd (idxs.map fun i => (pm1 (f (i + 1)), b i)) := by
      intro idxs a b
      induction idxs with
      | nil => rfl
      | cons i rs ihrs => simp only [List.map, sumProd, Int.mul_add, ihrs]; omega
    have hstep :
        ((List.range 15).map fun i =>
          let w := i + 1
          (pm1 (f w),
            ((c :: rest).filterMap fun x =>
              if x.u == w then some (x.v, x.w, x.neg)
              else if x.v == w then some (x.u, x.w, x.neg)
              else if x.w == w then some (x.u, x.v, x.neg)
              else none).foldl (fun acc t => acc + 2 * pm1 t.2.2 * pm1 (f t.1) * pm1 (f t.2.1)) 0)) =
        ((List.range 15).map fun i =>
          (pm1 (f (i + 1)),
            (if c.u == i + 1 then 2 * pm1 c.neg * pm1 (f c.v) * pm1 (f c.w)
             else if c.v == i + 1 then 2 * pm1 c.neg * pm1 (f c.u) * pm1 (f c.w)
             else if c.w == i + 1 then 2 * pm1 c.neg * pm1 (f c.u) * pm1 (f c.v)
             else 0) +
            (rest.filterMap fun x =>
              if x.u == i + 1 then some (x.v, x.w, x.neg)
              else if x.v == i + 1 then some (x.u, x.w, x.neg)
              else if x.w == i + 1 then some (x.u, x.v, x.neg)
              else none).foldl (fun acc t => acc + 2 * pm1 t.2.2 * pm1 (f t.1) * pm1 (f t.2.1)) 0)) := by
      refine List.map_congr_left fun i _ => ?_
      exact congrArg (Prod.mk _) (w32_cw_cons c rest f (i + 1))
    rw [hstep, hsplit,
        sumProd_indicator_line c f ⟨hc.1, hc.2.1⟩ ⟨hc.2.2.1, hc.2.2.2.1⟩ ⟨hc.2.2.2.2.1, hc.2.2.2.2.2.1⟩
          hc.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2,
        hrest, lineTerm_eq_viol f c]
    simp only [List.length_cons, violCount]
    cases isViolated f c <;> simp <;> omega

private theorem w32_lines_valid_ok :
    w32Lines.all (fun c =>
      decide (1 ≤ c.u ∧ c.u ≤ 15 ∧ 1 ≤ c.v ∧ c.v ≤ 15 ∧ 1 ≤ c.w ∧ c.w ≤ 15 ∧
        c.u ≠ c.v ∧ c.u ≠ c.w ∧ c.v ≠ c.w)) = true := by
  decide +kernel

private theorem w32_tr3_eq_six_beta (f : Nat → Bool) :
    6 * (15 - 2 * (violCount w32Lines f : Int)) = sumProd (w32Pairs f) := by
  have hlen : w32Lines.length = 15 := by decide +kernel
  have h := sumProd_lines_eq_six_beta w32Lines f
    (fun c hc => decide_eq_true_eq.mp (List.all_eq_true.mp w32_lines_valid_ok c hc))
  rw [hlen] at h
  exact h.symm

/-- **Theorem 2B (Direct Quartic-Moment Closure of `W(3,2)` from `2` to Exact `3`):**
    Combining `hamburger_quartic_ceiling` with `w32_tr4_le_477` closes `W(3,2)` strictly past
    Okumura's cubic floor `2` to exact **`3`** (`36 · 11² = 4,356 > 3,780 = 15 · (477 - 225)`),
    with attaining witness `fun _ => false` scoring `(V = 3, Tr(A⁴)/4 = 477)`. -/
theorem w32_quartic_closes_to_three :
    (∀ f : Nat → Bool, w32Tr4Norm f ≤ 477) ∧
    (∀ f : Nat → Bool, 3 ≤ violCount w32Lines f) ∧
    violCount w32Lines (fun _ => false) = 3 ∧
    w32Tr4Norm (fun _ => false) = 477 := by
  refine ⟨w32_tr4_le_477, ?_, by decide +kernel, by decide +kernel⟩
  intro f
  have htr4 := w32_tr4_le_477 f
  have htr3 := w32_tr3_eq_six_beta f
  have hpm : ∀ p ∈ w32Pairs f, p.1 * p.1 = 1 := by
    intro p hp
    unfold w32Pairs at hp
    rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
    exact pm1_sq (f (i + 1))
  have hlen : (w32Pairs f).length = 15 := by simp [w32Pairs]
  have hmu4 : sumSqRight (w32Pairs f) ≤
      (477 : Int) - ((w32Pairs f).length : Int) * ((w32Pairs f).length : Int) := by
    rw [hlen]
    unfold w32Tr4Norm at htr4
    omega
  have hhamb := hamburger_quartic_ceiling (w32Pairs f) (15 - 2 * (violCount w32Lines f : Int)) 477
    hpm htr3 hmu4
  rw [hlen] at hhamb
  have hnum : 36 * ((15 - 2 * (violCount w32Lines f : Int)) * (15 - 2 * (violCount w32Lines f : Int))) ≤ 3780 := by
    omega
  by_cases h3 : 3 ≤ violCount w32Lines f
  · exact h3
  · exfalso
    have hv : violCount w32Lines f = 0 ∨ violCount w32Lines f = 1 ∨ violCount w32Lines f = 2 := by omega
    rcases hv with h | h | h <;> rw [h] at hnum <;> omega

/-! ### Part 3. Exact Degree-4 Extremal Polynomial in `ℤ[√3]` & Conditional `N = 3..5` Hamburger Lifts -/

/-- Exact ring `ℤ[√3]` for the sharp `W(3,2)` quartic-extremizer spectrum `{3 ± 2√3, -3, -3}`. -/
structure ZSqrt3 where
  a : Int
  b : Int
  deriving DecidableEq, Repr

def ZSqrt3.add (x y : ZSqrt3) : ZSqrt3 := ⟨x.a + y.a, x.b + y.b⟩
def ZSqrt3.mul (x y : ZSqrt3) : ZSqrt3 := ⟨x.a * y.a + 3 * x.b * y.b, x.a * y.b + x.b * y.a⟩
def ZSqrt3.pow (x : ZSqrt3) : Nat → ZSqrt3
  | 0 => ⟨1, 0⟩
  | n + 1 => ZSqrt3.mul x (ZSqrt3.pow x n)

def w32ExtRoots : List ZSqrt3 := [⟨3, 2⟩, ⟨3, -2⟩, ⟨-3, 0⟩, ⟨-3, 0⟩]

def sumPowZ3 (k : Nat) : ZSqrt3 :=
  w32ExtRoots.foldl (fun acc r => ZSqrt3.add acc (ZSqrt3.pow r k)) ⟨0, 0⟩

/-- **Theorem 3 (Sharp `W(3,2)` Extremal Polynomial & Conditional `N = 3..5` Hamburger Ceilings):**
    1. Exact factorization `(t² - 6t - 3)(t + 3)² = t⁴ - 30t² - 72t - 27` for all `t : Int` and
       exact Newton power sums `(0, 60, 216, 1908)` over `ℤ[√3]` (`β = 9 ⇔ V = 3`, `p4/4 = 477`).
    2. Exact integer Hamburger bounds conditioned on observed CSS fourth moments `Tr(A_f⁴)/D`:
       - `Q⁺(5,2)` (`5,845`): lifts `14 → 19`;
       - `Q⁻(7,2)` (`80,269`): lifts `291 → 302`;
       - `W(7,2)` (`827,325`): lifts `1,451 → 1,516`;
       - `Q⁻(9,2)` (`2,660,445`): lifts `6,501 → 6,937`;
       - `Q⁺(9,2)` (`7,477,789`): lifts `6,426 → 6,725`. -/
theorem quartic_extremal_poly_and_higher_n_lifts :
    (∀ t : Int, (t * t - 6 * t - 3) * ((t + 3) * (t + 3)) =
      t * t * t * t - 30 * (t * t) - 72 * t - 27) ∧
    (sumPowZ3 1 = ⟨0, 0⟩ ∧ sumPowZ3 2 = ⟨60, 0⟩ ∧ sumPowZ3 3 = ⟨216, 0⟩ ∧ sumPowZ3 4 = ⟨1908, 0⟩) ∧
    (∀ v : Nat, v ≤ 52 → 36 * ((105 - 2 * (v : Int)) * (105 - 2 * (v : Int))) ≤ 35 * (5845 - 35 * 35) → 19 ≤ v) ∧
    (∀ v : Nat, v ≤ 535 → 36 * ((1071 - 2 * (v : Int)) * (1071 - 2 * (v : Int))) ≤ 119 * (80269 - 119 * 119) → 302 ≤ v) ∧
    (∀ v : Nat, v ≤ 2677 → 36 * ((5355 - 2 * (v : Int)) * (5355 - 2 * (v : Int))) ≤ 255 * (827325 - 255 * 255) → 1516 ≤ v) ∧
    (∀ v : Nat, v ≤ 9817 → 36 * ((19635 - 2 * (v : Int)) * (19635 - 2 * (v : Int))) ≤ 495 * (2660445 - 495 * 495) → 6937 ≤ v) ∧
    (∀ v : Nat, v ≤ 11857 → 36 * ((23715 - 2 * (v : Int)) * (23715 - 2 * (v : Int))) ≤ 527 * (7477789 - 527 * 527) → 6725 ≤ v) := by
  have hmono : ∀ (L v0 rhs v : Nat), v0 - 1 ≤ L / 2 → v < v0 →
      (rhs : Int) < 36 * (((L : Int) - 2 * (v0 - 1 : Nat)) * ((L : Int) - 2 * (v0 - 1 : Nat))) →
      ¬ (36 * (((L : Int) - 2 * (v : Int)) * ((L : Int) - 2 * (v : Int))) ≤ (rhs : Int)) := by
    intro L v0 rhs v hv0 hv hstrict hle
    have hd1 : (L : Int) - 2 * (v0 - 1 : Nat) ≤ (L : Int) - 2 * (v : Int) := by omega
    have hd0 : 0 ≤ (L : Int) - 2 * (v0 - 1 : Nat) := by omega
    have hsq : ((L : Int) - 2 * (v0 - 1 : Nat)) * ((L : Int) - 2 * (v0 - 1 : Nat)) ≤
        ((L : Int) - 2 * (v : Int)) * ((L : Int) - 2 * (v : Int)) :=
      Int.mul_le_mul hd1 hd1 hd0 (by omega)
    omega
  refine ⟨?_, by decide +kernel, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    have h1 : (t + 3) * (t + 3) = t * t + 6 * t + 9 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    rw [h1]
    have h2 : (t * t - 6 * t - 3) * (t * t + 6 * t + 9) =
        (t * t) * (t * t) + (t * t) * (6 * t) + (t * t) * 9 -
        ((6 * t) * (t * t) + (6 * t) * (6 * t) + (6 * t) * 9) -
        (3 * (t * t) + 3 * (6 * t) + 3 * 9) := by
      rw [Int.sub_mul, Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
          Int.mul_add, Int.mul_add]
    rw [h2]
    have e1 : (t * t) * (t * t) = t * t * t * t := (Int.mul_assoc (t * t) t t).symm
    have e2 : (t * t) * (6 * t) = (6 * t) * (t * t) := Int.mul_comm _ _
    have e3 : (t * t) * 9 = 9 * (t * t) := Int.mul_comm _ _
    have e4 : (6 * t) * (6 * t) = 36 * (t * t) := by
      calc (6 * t) * (6 * t) = (6 * 6) * (t * t) := by
            rw [Int.mul_assoc, ← Int.mul_assoc t 6 t, Int.mul_comm t 6, Int.mul_assoc, Int.mul_assoc]
        _ = 36 * (t * t) := rfl
    have e5 : (6 * t) * 9 = 54 * t := by rw [Int.mul_comm, ← Int.mul_assoc]; rfl
    have e6 : 3 * (6 * t) = 18 * t := by rw [← Int.mul_assoc]; rfl
    rw [e1, e2, e3, e4, e5, e6]
    omega
  · intro v _ hle
    by_cases h : 19 ≤ v
    · exact h
    · exact absurd hle (hmono 105 19 (35 * (5845 - 35 * 35)) v (by omega) (by omega) (by decide))
  · intro v _ hle
    by_cases h : 302 ≤ v
    · exact h
    · exact absurd hle (hmono 1071 302 (119 * (80269 - 119 * 119)) v (by omega) (by omega) (by decide))
  · intro v _ hle
    by_cases h : 1516 ≤ v
    · exact h
    · exact absurd hle (hmono 5355 1516 (255 * (827325 - 255 * 255)) v (by omega) (by omega) (by decide))
  · intro v _ hle
    by_cases h : 6937 ≤ v
    · exact h
    · exact absurd hle (hmono 19635 6937 (495 * (2660445 - 495 * 495)) v (by omega) (by omega) (by decide))
  · intro v _ hle
    by_cases h : 6725 ≤ v
    · exact h
    · exact absurd hle (hmono 23715 6725 (527 * (7477789 - 527 * 527)) v (by omega) (by omega) (by decide))

/-- Master Track 1 theorem bundling universal Hamburger ceiling, exhaustive `W(3,2)` quartic closure,
    exact `2,048`-gauge-orbit (`32,768`-state) census, and exact `ℤ[√3]` & `N = 3..5` bounds. -/
theorem quartic_moment_hoggar_master :
    (∀ (pairs : List (Int × Int)) (β μ4 : Int),
      (∀ p ∈ pairs, p.1 * p.1 = 1) →
      6 * β = sumProd pairs →
      sumSqRight pairs ≤ μ4 - (pairs.length : Int) * (pairs.length : Int) →
      36 * (β * β) ≤ (pairs.length : Int) * (μ4 - (pairs.length : Int) * (pairs.length : Int))) ∧
    auditW32Gauge2048 = true ∧
    (∀ f : Nat → Bool, w32Tr4Norm f ≤ 477) ∧
    (∀ f : Nat → Bool, 3 ≤ violCount w32Lines f) ∧
    violCount w32Lines (fun _ => false) = 3 ∧
    w32Tr4Norm (fun _ => false) = 477 ∧
    (∀ t : Int, (t * t - 6 * t - 3) * ((t + 3) * (t + 3)) =
      t * t * t * t - 30 * (t * t) - 72 * t - 27) ∧
    (sumPowZ3 1 = ⟨0, 0⟩ ∧ sumPowZ3 2 = ⟨60, 0⟩ ∧ sumPowZ3 3 = ⟨216, 0⟩ ∧ sumPowZ3 4 = ⟨1908, 0⟩) ∧
    (∀ v : Nat, v ≤ 52 → 36 * ((105 - 2 * (v : Int)) * (105 - 2 * (v : Int))) ≤ 35 * (5845 - 35 * 35) → 19 ≤ v) ∧
    (∀ v : Nat, v ≤ 535 → 36 * ((1071 - 2 * (v : Int)) * (1071 - 2 * (v : Int))) ≤ 119 * (80269 - 119 * 119) → 302 ≤ v) ∧
    (∀ v : Nat, v ≤ 2677 → 36 * ((5355 - 2 * (v : Int)) * (5355 - 2 * (v : Int))) ≤ 255 * (827325 - 255 * 255) → 1516 ≤ v) ∧
    (∀ v : Nat, v ≤ 9817 → 36 * ((19635 - 2 * (v : Int)) * (19635 - 2 * (v : Int))) ≤ 495 * (2660445 - 495 * 495) → 6937 ≤ v) ∧
    (∀ v : Nat, v ≤ 11857 → 36 * ((23715 - 2 * (v : Int)) * (23715 - 2 * (v : Int))) ≤ 527 * (7477789 - 527 * 527) → 6725 ≤ v) :=
  ⟨fun pairs β μ4 hpm hb hm => hamburger_quartic_ceiling pairs β μ4 hpm hb hm,
   auditW32Gauge2048_ok,
   w32_quartic_closes_to_three.1,
   w32_quartic_closes_to_three.2.1,
   w32_quartic_closes_to_three.2.2.1,
   w32_quartic_closes_to_three.2.2.2,
   quartic_extremal_poly_and_higher_n_lifts.1,
   quartic_extremal_poly_and_higher_n_lifts.2.1,
   quartic_extremal_poly_and_higher_n_lifts.2.2.1,
   quartic_extremal_poly_and_higher_n_lifts.2.2.2.1,
   quartic_extremal_poly_and_higher_n_lifts.2.2.2.2.1,
   quartic_extremal_poly_and_higher_n_lifts.2.2.2.2.2.1,
   quartic_extremal_poly_and_higher_n_lifts.2.2.2.2.2.2⟩

end PauliContextualityAtlas.QuarticMomentHoggar
