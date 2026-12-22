-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

import PauliContextualityAtlas.ParityCircuitDuality
import PauliContextualityAtlas.NonadComplementBound
import PauliContextualityAtlas.KramersAndNonadCerts
import PauliContextualityAtlas.SpreadSplitsTriality

/-!
# Isolated Challenge Specification (`Challenge.lean`)

Exports all nine machine-checked theorem specifications for `PauliContextualityAtlas`
spanning Bridges `BRG-01`, `BRG-02`, `BRG-03`, and `BRG-04` and resolving `GAP-02`, `GAP-04`,
`GAP-05`, `PRB-01` (reduction & 1-bit `IIIY` witness), `PRB-02` (universal Kramers-120),
and `PRB-03` (complete `960 + 960` spread `2 + 2` split taxonomy & `D₄`-triality preservation).
-/

namespace PauliContextualityAtlas.Challenge

open PauliContextualityAtlas.ParityCircuitDuality
open PauliContextualityAtlas.NonadComplementBound
open PauliContextualityAtlas.KramersAndNonadCerts
open PauliContextualityAtlas.SpreadSplitsTriality

/-- Challenge 1 (`BRG-01` / `GAP-04` / `GAP-05`): Cohomology-class degree invariance. -/
def Challenge_CoboundaryDegreeTransfer : Prop :=
  ∀ (G : List SignedContext) (g : Nat → Bool) (k : Nat),
    (∀ f, k ≤ violCount G f) → ∀ f, k ≤ violCount (twistByCoboundary g G) f

/-- Challenge 2 (`BRG-01`): Universal negative-parity-circuit soundness. -/
def Challenge_NegativeParityCircuitSound : Prop :=
  ∀ (C : List SignedContext), IsNegativeParityCircuit C → ∀ f, 1 ≤ violCount C f

/-- Challenge 3 (`BRG-01`): Fractional weighted negative-parity-circuit packing duality. -/
def Challenge_WeightedPackingDuality : Prop :=
  ∀ (G : List SignedContext) (pack : List WeightedCircuit) (D : Nat) (f : Nat → Bool),
    (∀ wc, wc ∈ pack →
      IsNegativeParityCircuit (wc.indices.map (fun k => G.getD k defaultCtx)) ∧
      (∀ k, k ∈ wc.indices → k < G.length)) →
    (∀ i, i < G.length → weightedCoverage pack i ≤ D) →
    sumWeights pack ≤ D * violCount G f

/-- Challenge 4 (`BRG-03` / `BLD-06` / `PRB-01`): Nonad `U`-flip conservation law. -/
def Challenge_NonadFlipUSumLaw : Prop :=
  ∀ (isU : Nat → Bool) (L12 L30 : List SignedContext),
    (∀ c, c ∈ L12 → hasOddU isU c = false) →
    (∀ c, c ∈ L30 → hasOddU isU c = true) →
    ∀ f, violCount (L12 ++ L30) f + violCount (L12 ++ L30) (flipU isU f) =
      2 * violCount L12 f + L30.length

/-- Challenge 5 (`BRG-03` / `BLD-06` / `PRB-01`): Exact `D(45)`-variable elimination lower bound & attainment. -/
def Challenge_ExactDElimination : Prop :=
  ∀ (stars : List (Nat × List SignedContext)) (L30 : List SignedContext),
    (∀ ps, ps ∈ stars → StarAt ps.1 ps.2) →
    (stars.map Prod.fst).Nodup →
    (∀ ps, ps ∈ stars → ∀ c, c ∈ ps.2 → ∀ ps', ps' ∈ stars → c.v ≠ ps'.1 ∧ c.w ≠ ps'.1) →
    (∀ c, c ∈ L30 → ∀ ps, ps ∈ stars → c.u ≠ ps.1 ∧ c.v ≠ ps.1 ∧ c.w ≠ ps.1) →
    (∀ f, sumStarOpt stars f + violCount L30 f ≤ violCount (concatStars stars ++ L30) f) ∧
    (∀ fU, violCount (concatStars stars ++ L30) (optDVal stars fU) = sumStarOpt stars fU + violCount L30 fU)

/-- Challenge 6 (`PRB-01` / `BLD-06`): One-Bit `IIIY` (`code 17`) flip on `cssSign4` achieves exact `1,358`. -/
def Challenge_OneBitIIIYFlip1358 : Prop :=
  decadPair 0 1 = 17 ∧
  s10ViolTriple cssSign4 = (210, 483, 882) ∧
  (cssStarCount 7, cssStarCount 9, cssStarCount 13, cssStarCount 21) = (9, 14, 21, 1) ∧
  starViolCount cssSign4 0 1 = 21 ∧
  s10ViolTriple cssSign4Flip17 = (238, 476, 882)

/-- Challenge 7 (`GAP-02` / `BRG-02`): Exact `3` Type-A vs `7` Type-B universal Kramers-28 dichotomy on `E'_{0,1,2}`. -/
def Challenge_EPrimeTypeAKramers28 : Prop :=
  (∀ P ∈ [17, 35, 50], ∀ a ∈ halfOutside P, ∀ b ∈ halfOutside P, ∀ σ : Nat → Int,
    ePrimeGaugedEntry P σ a b 1 1 =
      ePrimeGaugedEntry P σ (xor8 a P) (xor8 b P) (anticommGauge4 a P) (anticommGauge4 b P) ∧
    ePrimeGaugedEntry P σ a (xor8 b P) 1 (anticommGauge4 b P) =
      - ePrimeGaugedEntry P σ (xor8 a P) b (anticommGauge4 a P) 1) ∧
  [34, 87, 125, 159, 185, 219, 245].all (fun P => !checkPoleUniversalKramers28 P) = true

/-- Challenge 8 (`PRB-02` / `BRG-02`): Universal `120 × 120` Kramers–Hermitian block reduction on 5Q `Q⁻(9,2)`. -/
def Challenge_FiveQubitKramers120 : Prop :=
  ((List.range 1024).filter isQ9Minus).length = 495 ∧
  ((List.range 1024).filter (fun u => isQ9Minus u && comm5 1 u)).length = 255 ∧
  ((List.range 1024).filter isQ9Outside0).length = 120 ∧
  (∀ a b : Nat, isQ9Outside0 a = true → isQ9Outside0 b = true → ∀ σ : Nat → Int,
    q9MinusLambdaEntry σ (xor10 a 1) (xor10 b 1) = q9MinusLambdaEntry σ a b ∧
    q9MinusLambdaEntry σ (xor10 a 1) b = - q9MinusLambdaEntry σ a (xor10 b 1))

/-- Challenge 9 (`PRB-03` / `BLD-07` / `BRG-04`): Complete `960 + 960` spread `2 + 2` split taxonomy,
    exact affine law `(2p, 9 - 3p, p)` (`1:3:9:27`), and `D₄`-triality Zero-Two Gap `[760, 192, 0, 8]`. -/
def Challenge_Spreads960TrialityTaxonomy : Prop :=
  q7Pts.length = 135 ∧
  all270Solids.length = 270 ∧
  latinSolids.length = 135 ∧
  greekSolids.length = 135 ∧
  summarizeFamily latinSolids = expectedTrialityTaxonomy ∧
  summarizeFamily greekSolids = expectedTrialityTaxonomy

end PauliContextualityAtlas.Challenge
