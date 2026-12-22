-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
-- STATUS: VERIFIED (Lean 4.35.0, zero-Mathlib, leanchecker PASS)

/-!
# General Hypergram Cohomology & `GF(2)` Negative-Parity-Circuit Duality (`ParityCircuitDuality`)

Zero-Mathlib Lean 4.35.0 formalization of **Bridge 1 (`BRG-01`)**,
closing **Gaps `GAP-04` and `GAP-05`** across arbitrary finite signed 3-uniform hypergraphs
(covering all multi-qubit Pauli configurations and Muller–Giorgetti hypergrams, `arXiv:2410.14463`,
as well as Abramsky–Raussendorf `H¹(-, Z₂)` coboundary classes):

1. **Coboundary-Class Invariance (`coboundary_shift_violCount`, `coboundary_degree_transfer`):**
   Twisting the context sign vector `s` by any vertex coboundary `δ⁰(g)` preserves the entire
   violation spectrum via the bijection `f ↦ f ⊕ g`. Thus contextuality degree `d(G)` is an
   exact invariant of the `GF(2)` cohomology class `[s] ∈ H¹(G, Z₂)`.
2. **Universal Negative-Parity-Circuit Soundness (`negative_parity_circuit_violCount_pos`):**
   For ANY list of signed triples `C` in which every vertex appears an even number of times and
   the product of intrinsic context signs is negative (`signParity C = true`), EVERY `±1`
   valuation `f : Nat → Bool` violates at least one context of `C` (`violCount C f ≥ 1`).
3. **Fractional Weighted Parity-Circuit Packing Duality (`weighted_circuit_packing_bound`):**
   Given ANY configuration `G`, ANY capacity `D > 0`, and ANY weighted collection `pack` of
   negative parity circuits indexed into `G` whose weighted coverage of each context `i` is at
   most `D`, EVERY valuation `f : Nat → Bool` satisfies
   `sumWeights pack ≤ D * violCount G f`.
   In particular, `D * k < sumWeights pack + D → k ≤ violCount G f`.
-/

namespace PauliContextualityAtlas.ParityCircuitDuality

/-- A signed 3-observable context `(u, v, w, neg)` where `neg = true` denotes product sign `-1`. -/
structure SignedContext where
  u : Nat
  v : Nat
  w : Nat
  neg : Bool
  deriving DecidableEq, Repr

/-- Vertex coboundary `δ⁰(f)(u, v, w) = f(u) ⊕ f(v) ⊕ f(w)`. -/
def coboundary (f : Nat → Bool) (c : SignedContext) : Bool :=
  xor (xor (f c.u) (f c.v)) (f c.w)

/-- Whether valuation `f : Nat → Bool` (`true = -1`, `false = +1`) violates signed context `c`. -/
def isViolated (f : Nat → Bool) (c : SignedContext) : Bool :=
  xor (coboundary f c) c.neg

/-- Exact count of violated contexts in `G` under valuation `f`. -/
def violCount (G : List SignedContext) (f : Nat → Bool) : Nat :=
  match G with
  | [] => 0
  | c :: rest => (if isViolated f c then 1 else 0) + violCount rest f

/-- Twist the sign of every context in `G` by coboundary `δ⁰(g)`. -/
def twistByCoboundary (g : Nat → Bool) (G : List SignedContext) : List SignedContext :=
  G.map fun c => { c with neg := xor c.neg (coboundary g c) }

/-- Pointwise XOR of two Boolean valuations. -/
def xorVal (f g : Nat → Bool) (x : Nat) : Bool :=
  xor (f x) (g x)

/-! ### Part 1. Core Boolean Algebra & `H¹` Coboundary-Class Invariance -/

private theorem xor_four_swap (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem xor_cancel_right (a b c : Bool) :
    xor (xor a b) (xor c b) = xor a c := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem xor_assoc3 (a b c : Bool) :
    xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem xor_comm2 (a b : Bool) :
    xor a b = xor b a := by
  cases a <;> cases b <;> rfl

private theorem xor_self2 (a : Bool) :
    xor a a = false := by
  cases a <;> rfl

private theorem xor_false_left2 (a : Bool) :
    xor false a = a := by
  cases a <;> rfl

private theorem xor_false_right2 (a : Bool) :
    xor a false = a := by
  cases a <;> rfl

theorem coboundary_xor (f g : Nat → Bool) (c : SignedContext) :
    coboundary (xorVal f g) c = xor (coboundary f c) (coboundary g c) := by
  unfold coboundary xorVal
  rw [xor_four_swap (f c.u) (g c.u) (f c.v) (g c.v)]
  exact xor_four_swap (xor (f c.u) (f c.v)) (xor (g c.u) (g c.v)) (f c.w) (g c.w)

theorem isViolated_twist (f g : Nat → Bool) (c : SignedContext) :
    isViolated (xorVal f g) { c with neg := xor c.neg (coboundary g c) } = isViolated f c := by
  unfold isViolated
  have hcb : coboundary (xorVal f g) { c with neg := xor c.neg (coboundary g c) } =
      xor (coboundary f c) (coboundary g c) := coboundary_xor f g c
  rw [hcb]
  exact xor_cancel_right (coboundary f c) (coboundary g c) c.neg

/-- **Theorem 1A (Cohomology-Class Violation Invariance):**
    Twisting a hypergraph's signs by `δ⁰(g)` preserves violation count under `f ↦ f ⊕ g`. -/
theorem coboundary_shift_violCount (G : List SignedContext) (f g : Nat → Bool) :
    violCount (twistByCoboundary g G) (xorVal f g) = violCount G f := by
  induction G with
  | nil => rfl
  | cons c rest ih =>
    unfold twistByCoboundary at ih ⊢
    simp only [List.map, violCount]
    rw [isViolated_twist f g c, ih]

theorem xorVal_self_cancel (f g : Nat → Bool) :
    xorVal (xorVal f g) g = f := by
  funext x
  unfold xorVal
  cases f x <;> cases g x <;> rfl

/-- **Theorem 1B (Cohomology-Class Lower-Bound Transfer):**
    Any universal lower bound `k ≤ violCount G f` transfers identically across `[s] ∈ H¹`. -/
theorem coboundary_degree_transfer (G : List SignedContext) (g : Nat → Bool) (k : Nat)
    (h : ∀ f, k ≤ violCount G f) :
    ∀ f, k ≤ violCount (twistByCoboundary g G) f := by
  intro f
  have hshift := coboundary_shift_violCount G (xorVal f g) g
  rw [xorVal_self_cancel f g] at hshift
  rw [hshift]
  exact h (xorVal f g)

/-! ### Part 2. Universal `GF(2)` Negative-Parity-Circuit Soundness -/

/-- Fold XOR over a list of Booleans. -/
def foldXor : List Bool → Bool
  | [] => false
  | b :: rest => xor b (foldXor rest)

/-- Flattened vertex-occurrence list `[u₁, v₁, w₁, u₂, v₂, w₂, ...]` of a circuit `C`. -/
def flatVertices : List SignedContext → List Nat
  | [] => []
  | c :: rest => c.u :: c.v :: c.w :: flatVertices rest

/-- Product sign parity of a circuit `C` (`true` iff odd number of negative contexts). -/
def signParity : List SignedContext → Bool
  | [] => false
  | c :: rest => xor c.neg (signParity rest)

/-- Number of occurrences of vertex `x` in a vertex list `ps`. -/
def countNat (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: rest => (if y == x then 1 else 0) + countNat x rest

/-- Predicate: `C` is a valid negative `GF(2)` parity circuit (even vertex degrees, odd negative signs). -/
def IsNegativeParityCircuit (C : List SignedContext) : Prop :=
  (∀ x : Nat, countNat x (flatVertices C) % 2 = 0) ∧ signParity C = true

private theorem foldXor_append (xs ys : List Bool) :
    foldXor (xs ++ ys) = xor (foldXor xs) (foldXor ys) := by
  induction xs with
  | nil => simp [foldXor]
  | cons b rest ih =>
    simp only [List.cons_append, foldXor, ih]
    exact (xor_assoc3 b (foldXor rest) (foldXor ys)).symm

private theorem countNat_append (x : Nat) (xs ys : List Nat) :
    countNat x (xs ++ ys) = countNat x xs + countNat x ys := by
  induction xs with
  | nil => simp [countNat]
  | cons y rest ih =>
    simp only [List.cons_append, countNat, ih]
    omega

private theorem countNat_pos_split (x : Nat) (xs : List Nat) (h : 0 < countNat x xs) :
    ∃ l₁ l₂ : List Nat, xs = l₁ ++ x :: l₂ := by
  induction xs with
  | nil =>
    simp [countNat] at h
  | cons y rest ih =>
    by_cases hy : y = x
    · subst hy
      exact ⟨[], rest, rfl⟩
    · have hbeq : (y == x) = false := beq_false_of_ne hy
      simp only [countNat, hbeq, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h
      rcases ih h with ⟨l₁, l₂, hrest⟩
      exact ⟨y :: l₁, l₂, by simp [hrest]⟩

private theorem foldXor_even_aux :
    ∀ n : Nat, ∀ ps : List Nat, ps.length ≤ n →
      (∀ x : Nat, countNat x ps % 2 = 0) →
      ∀ f : Nat → Bool, foldXor (ps.map f) = false := by
  intro n
  induction n with
  | zero =>
    intro ps hlen _ _
    cases ps with
    | nil => rfl
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro ps hlen heven f
    cases ps with
    | nil => rfl
    | cons a rest =>
      have ha_even : countNat a (a :: rest) % 2 = 0 := heven a
      have ha_beq : (a == a) = true := beq_self_eq_true a
      simp only [countNat, ha_beq, ↓reduceIte] at ha_even
      have ha_pos : 0 < countNat a rest := by omega
      rcases countNat_pos_split a rest ha_pos with ⟨l₁, l₂, hsplit⟩
      have hlen_sub : (l₁ ++ l₂).length ≤ n := by
        have h1 : (a :: rest).length = l₁.length + l₂.length + 2 := by
          simp [hsplit, List.length_append]
          omega
        simp only [List.length_append]
        omega
      have heven_sub : ∀ x : Nat, countNat x (l₁ ++ l₂) % 2 = 0 := by
        intro x
        have hx := heven x
        rw [hsplit] at hx
        simp only [countNat, countNat_append] at hx ⊢
        by_cases hax : a = x
        · subst hax
          simp only [beq_self_eq_true, ↓reduceIte] at hx
          omega
        · have hf : (a == x) = false := beq_false_of_ne hax
          simp only [hf, Bool.false_eq_true, ↓reduceIte] at hx
          omega
      have hsub := ih (l₁ ++ l₂) hlen_sub heven_sub f
      rw [hsplit]
      simp only [List.map_cons, List.map_append, foldXor, foldXor_append]
      rw [← xor_assoc3 (f a) (foldXor (l₁.map f)) (xor (f a) (foldXor (l₂.map f)))]
      rw [xor_comm2 (f a) (foldXor (l₁.map f))]
      rw [xor_assoc3 (foldXor (l₁.map f)) (f a) (xor (f a) (foldXor (l₂.map f)))]
      rw [← xor_assoc3 (f a) (f a) (foldXor (l₂.map f))]
      rw [xor_self2 (f a), xor_false_left2]
      rw [← foldXor_append (l₁.map f) (l₂.map f), ← List.map_append]
      exact hsub

theorem foldXor_even_vertices (ps : List Nat) (heven : ∀ x, countNat x ps % 2 = 0) (f : Nat → Bool) :
    foldXor (ps.map f) = false :=
  foldXor_even_aux ps.length ps (Nat.le_refl _) heven f

theorem foldXor_violated_eq (C : List SignedContext) (f : Nat → Bool) :
    foldXor (C.map (isViolated f)) = xor (foldXor ((flatVertices C).map f)) (signParity C) := by
  induction C with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.map, flatVertices, signParity, foldXor, ih]
    unfold isViolated coboundary
    rw [xor_four_swap (xor (xor (f c.u) (f c.v)) (f c.w)) c.neg
        (foldXor ((flatVertices rest).map f)) (signParity rest)]
    congr 1
    rw [xor_assoc3 (f c.u) (f c.v) (f c.w)]
    rw [xor_assoc3 (f c.u) (xor (f c.v) (f c.w)) (foldXor ((flatVertices rest).map f))]
    rw [xor_assoc3 (f c.v) (f c.w) (foldXor ((flatVertices rest).map f))]

private theorem violCount_pos_of_foldXor_true (C : List SignedContext) (f : Nat → Bool)
    (h : foldXor (C.map (isViolated f)) = true) :
    1 ≤ violCount C f := by
  induction C with
  | nil => simp [foldXor] at h
  | cons c rest ih =>
    simp only [List.map, foldXor] at h
    simp only [violCount]
    cases hv : isViolated f c
    · rw [hv, xor_false_left2] at h
      have hrest := ih h
      omega
    · simp only [↓reduceIte]
      omega

/-- **Theorem 2 (Universal Negative-Parity-Circuit Soundness):**
    Every `±1` valuation violates at least one context of any negative `GF(2)` parity circuit. -/
theorem negative_parity_circuit_violCount_pos (C : List SignedContext)
    (hC : IsNegativeParityCircuit C) (f : Nat → Bool) :
    1 ≤ violCount C f := by
  apply violCount_pos_of_foldXor_true C f
  rw [foldXor_violated_eq C f, foldXor_even_vertices (flatVertices C) hC.1 f, hC.2]
  rfl

/-! ### Part 3. Fractional Weighted Parity-Circuit Packing Duality -/

/-- Default fallback context for total indexing. -/
def defaultCtx : SignedContext := ⟨0, 0, 0, false⟩

/-- A weighted circuit specified by weight `w` and list of context indices into `G`. -/
structure WeightedCircuit where
  weight : Nat
  indices : List Nat
  deriving DecidableEq, Repr

/-- Total weight of a circuit packing. -/
def sumWeights : List WeightedCircuit → Nat
  | [] => 0
  | wc :: rest => wc.weight + sumWeights rest

/-- Weighted number of times context index `i` appears across a circuit packing. -/
def weightedCoverage (pack : List WeightedCircuit) (i : Nat) : Nat :=
  match pack with
  | [] => 0
  | wc :: rest => wc.weight * countNat i wc.indices + weightedCoverage rest i

/-- Sum of `g i` for `i = 0, ..., n - 1`. -/
def sumRange (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange g n + g n

private theorem sumRange_add (g h : Nat → Nat) (n : Nat) :
    sumRange (fun i => g i + h i) n = sumRange g n + sumRange h n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange, ih]
    omega

private theorem sumRange_mul_left (w : Nat) (g : Nat → Nat) (n : Nat) :
    sumRange (fun i => w * g i) n = w * sumRange g n := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange, ih, Nat.mul_add]

private theorem sumRange_mono (g h : Nat → Nat) (n : Nat) (hle : ∀ i, i < n → g i ≤ h i) :
    sumRange g n ≤ sumRange h n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [sumRange]
    have h1 := ih (fun i hi => hle i (Nat.lt_succ_of_lt hi))
    have h2 := hle n (Nat.lt_succ_self n)
    omega

private theorem sumRange_indicator (n k : Nat) (v : Nat) (hk : k < n) :
    sumRange (fun i => if k == i then v else 0) n = v := by
  induction n with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    simp only [sumRange]
    by_cases hkn : k = n
    · subst hkn
      have hzero : sumRange (fun i => if k == i then v else 0) k = 0 := by
        have hle : sumRange (fun i => if k == i then v else 0) k ≤ sumRange (fun _ => 0) k := by
          apply sumRange_mono
          intro i hi
          have hne : k ≠ i := Nat.ne_of_gt hi
          simp [beq_false_of_ne hne]
        have h0 : ∀ m, sumRange (fun _ => 0) m = 0 := by
          intro m; induction m with
          | zero => rfl
          | succ m ihm => simp [sumRange, ihm]
        rw [h0] at hle
        exact Nat.eq_zero_of_le_zero hle
      rw [hzero, beq_self_eq_true]
      simp
    · have hklt : k < n := by omega
      have hne : (k == n) = false := beq_false_of_ne hkn
      rw [ih hklt, hne]
      simp

private theorem violCount_indices_eq_sumRange (G : List SignedContext) (idxs : List Nat) (f : Nat → Bool)
    (hbound : ∀ k, k ∈ idxs → k < G.length) :
    violCount (idxs.map (fun k => G.getD k defaultCtx)) f =
      sumRange (fun i => if isViolated f (G.getD i defaultCtx) then countNat i idxs else 0) G.length := by
  induction idxs with
  | nil =>
    have h0 : ∀ m, sumRange (fun _ => 0) m = 0 := by
      intro m; induction m with
      | zero => rfl
      | succ m ihm => simp [sumRange, ihm]
    simp only [List.map, violCount, countNat, ite_self]
    exact (h0 G.length).symm
  | cons k rest ih =>
    have hk : k < G.length := hbound k (List.mem_cons_self)
    have hrest : ∀ j, j ∈ rest → j < G.length := fun j hj => hbound j (List.mem_cons_of_mem k hj)
    simp only [List.map, violCount, ih hrest]
    have hstep : (fun i => if isViolated f (G.getD i defaultCtx) then countNat i (k :: rest) else 0) =
        (fun i => (if k == i then (if isViolated f (G.getD k defaultCtx) then 1 else 0) else 0) +
                  (if isViolated f (G.getD i defaultCtx) then countNat i rest else 0)) := by
      funext i
      simp only [countNat]
      by_cases hki : k = i
      · subst hki
        simp only [beq_self_eq_true, ↓reduceIte]
        cases isViolated f (G.getD k defaultCtx) <;> simp
      · have hf : (k == i) = false := beq_false_of_ne hki
        simp only [hf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    rw [hstep, sumRange_add, sumRange_indicator G.length k _ hk]

private theorem violCount_eq_sumRange (G : List SignedContext) (f : Nat → Bool) :
    violCount G f = sumRange (fun i => if isViolated f (G.getD i defaultCtx) then 1 else 0) G.length := by
  induction G with
  | nil => rfl
  | cons c rest ih =>
    have hcons : ∀ m (g : Nat → Nat), sumRange g (m + 1) = g 0 + sumRange (fun i => g (i + 1)) m := by
      intro m g
      induction m with
      | zero => simp [sumRange]
      | succ m ihm =>
        change sumRange g (m + 1) + g (m + 1) = g 0 + (sumRange (fun i => g (i + 1)) m + g (m + 1))
        rw [ihm]
        omega
    simp only [violCount, List.length_cons]
    rw [hcons rest.length (fun i => if isViolated f ((c :: rest).getD i defaultCtx) then 1 else 0)]
    have h0 : (c :: rest).getD 0 defaultCtx = c := rfl
    have hs : ∀ i, (c :: rest).getD (i + 1) defaultCtx = rest.getD i defaultCtx := fun _ => rfl
    simp only [h0, hs, ih]

private theorem pack_weighted_viol_sum (G : List SignedContext) (pack : List WeightedCircuit) (f : Nat → Bool)
    (hvalid : ∀ wc, wc ∈ pack →
      IsNegativeParityCircuit (wc.indices.map (fun k => G.getD k defaultCtx)) ∧
      (∀ k, k ∈ wc.indices → k < G.length)) :
    sumWeights pack ≤
      sumRange (fun i => if isViolated f (G.getD i defaultCtx) then weightedCoverage pack i else 0) G.length := by
  induction pack with
  | nil =>
    simp [sumWeights]
  | cons wc rest ih =>
    have hwc := hvalid wc List.mem_cons_self
    have hrest : ∀ wc', wc' ∈ rest →
        IsNegativeParityCircuit (wc'.indices.map (fun k => G.getD k defaultCtx)) ∧
        (∀ k, k ∈ wc'.indices → k < G.length) :=
      fun wc' hmem => hvalid wc' (List.mem_cons_of_mem wc hmem)
    have hpos : 1 ≤ violCount (wc.indices.map (fun k => G.getD k defaultCtx)) f :=
      negative_parity_circuit_violCount_pos _ hwc.1 f
    have hw_le : wc.weight ≤ wc.weight * violCount (wc.indices.map (fun k => G.getD k defaultCtx)) f := by
      have := Nat.mul_le_mul_left wc.weight hpos
      simpa using this
    rw [violCount_indices_eq_sumRange G wc.indices f hwc.2] at hw_le
    rw [← sumRange_mul_left] at hw_le
    have hih := ih hrest
    have hcomb : (fun i => if isViolated f (G.getD i defaultCtx) then weightedCoverage (wc :: rest) i else 0) =
        (fun i => wc.weight * (if isViolated f (G.getD i defaultCtx) then countNat i wc.indices else 0) +
                  (if isViolated f (G.getD i defaultCtx) then weightedCoverage rest i else 0)) := by
      funext i
      simp only [weightedCoverage]
      cases isViolated f (G.getD i defaultCtx) <;> simp
    rw [hcomb, sumRange_add]
    simp only [sumWeights]
    omega

/-- **Theorem 3 (Universal Fractional Weighted Negative-Parity-Circuit Packing Duality):**
    For ANY signed 3-uniform hypergraph `G`, ANY capacity `D`, and ANY valid weighted packing
    `pack` of negative parity circuits covering each context of `G` with weight at most `D`,
    every valuation `f : Nat → Bool` satisfies `sumWeights pack ≤ D * violCount G f`. -/
theorem weighted_circuit_packing_bound (G : List SignedContext) (pack : List WeightedCircuit)
    (D : Nat) (f : Nat → Bool)
    (hvalid : ∀ wc, wc ∈ pack →
      IsNegativeParityCircuit (wc.indices.map (fun k => G.getD k defaultCtx)) ∧
      (∀ k, k ∈ wc.indices → k < G.length))
    (hcap : ∀ i, i < G.length → weightedCoverage pack i ≤ D) :
    sumWeights pack ≤ D * violCount G f := by
  have h1 := pack_weighted_viol_sum G pack f hvalid
  have h2 : sumRange (fun i => if isViolated f (G.getD i defaultCtx) then weightedCoverage pack i else 0) G.length ≤
      sumRange (fun i => D * (if isViolated f (G.getD i defaultCtx) then 1 else 0)) G.length := by
    apply sumRange_mono
    intro i hi
    cases isViolated f (G.getD i defaultCtx)
    · simp
    · simpa using hcap i hi
  rw [sumRange_mul_left, ← violCount_eq_sumRange G f] at h2
  exact Nat.le_trans h1 h2

/-- Integer ceiling corollary: if `D * (k - 1) < sumWeights pack` (written without subtraction as
    `D * k < sumWeights pack + D`) with `D > 0`, then `k ≤ violCount G f`. -/
theorem weighted_circuit_packing_ceil (G : List SignedContext) (pack : List WeightedCircuit)
    (D k : Nat) (_hD : 0 < D) (hstrict : D * k < sumWeights pack + D)
    (hvalid : ∀ wc, wc ∈ pack →
      IsNegativeParityCircuit (wc.indices.map (fun k => G.getD k defaultCtx)) ∧
      (∀ k, k ∈ wc.indices → k < G.length))
    (hcap : ∀ i, i < G.length → weightedCoverage pack i ≤ D) :
    ∀ f : Nat → Bool, k ≤ violCount G f := by
  intro f
  have hle := weighted_circuit_packing_bound G pack D f hvalid hcap
  by_cases h : k ≤ violCount G f
  · exact h
  · have hle1 : violCount G f + 1 ≤ k := by omega
    have hmul : D * (violCount G f + 1) ≤ D * k := Nat.mul_le_mul_left D hle1
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega

end PauliContextualityAtlas.ParityCircuitDuality
