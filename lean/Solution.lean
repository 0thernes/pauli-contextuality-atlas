-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

import Challenge

/-!
# Constructive Solutions (`Solution.lean`)

Discharges all nine `Challenge.lean` theorems strictly within Lean's standard axioms
`[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `native_decide`, zero custom axioms;
`solve_coboundary_degree_transfer` uses `[Quot.sound]`, `solve_nonad_flipU_sum_law` uses
`[propext, Quot.sound]`, and `solve_one_bit_iiiy_flip_1358` & `solve_spreads_960_triality_taxonomy`
depend strictly on `[propext]` only).
-/

namespace PauliContextualityAtlas.Solution

open PauliContextualityAtlas.ParityCircuitDuality
open PauliContextualityAtlas.NonadComplementBound
open PauliContextualityAtlas.KramersAndNonadCerts
open PauliContextualityAtlas.SpreadSplitsTriality
open PauliContextualityAtlas.Challenge

theorem solve_coboundary_degree_transfer : Challenge_CoboundaryDegreeTransfer :=
  fun G g k h => coboundary_degree_transfer G g k h

theorem solve_negative_parity_circuit_sound : Challenge_NegativeParityCircuitSound :=
  fun C hC f => negative_parity_circuit_violCount_pos C hC f

theorem solve_weighted_packing_duality : Challenge_WeightedPackingDuality :=
  fun G pack D f hvalid hcap => weighted_circuit_packing_bound G pack D f hvalid hcap

theorem solve_nonad_flipU_sum_law : Challenge_NonadFlipUSumLaw :=
  fun isU L12 L30 h12 h30 f => nonad_flipU_sum_law isU L12 L30 h12 h30 f

theorem solve_exact_d_elimination : Challenge_ExactDElimination :=
  fun stars L30 hstars hnodup hU hL30 =>
    ⟨fun f => d_elimination_lower_bound stars L30 hstars f,
     fun fU => d_elimination_exact_attainment stars L30 hstars hnodup hU hL30 fU⟩

theorem solve_one_bit_iiiy_flip_1358 : Challenge_OneBitIIIYFlip1358 :=
  one_bit_iiiy_flip_achieves_1358

theorem solve_ePrime_typeA_kramers28 : Challenge_EPrimeTypeAKramers28 :=
  ePrime_typeA_universal_kramers28

theorem solve_five_qubit_kramers120 : Challenge_FiveQubitKramers120 :=
  five_qubit_q9minus_universal_kramers120

theorem solve_spreads_960_triality_taxonomy : Challenge_Spreads960TrialityTaxonomy :=
  ⟨solids_270_split_census.1,
   solids_270_split_census.2.1,
   solids_270_split_census.2.2.1,
   solids_270_split_census.2.2.2.1,
   spreads_960_plus_960_triality_taxonomy.1,
   spreads_960_plus_960_triality_taxonomy.2⟩

end PauliContextualityAtlas.Solution
