-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

import Challenge

/-!
# Constructive Solutions (`Solution.lean`, v3.0.0 — 24 Machine-Checked Theorems)

Discharges all twenty-four `Challenge.lean` theorems strictly within Lean's standard axioms
`[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `admit`, zero `native_decide`,
zero custom axioms; `solve_regular_gf1024_spread_theorem` depends on ZERO axioms `∅`, while
`solve_one_bit_iiiy_flip_1358` & `solve_spreads_960_triality_taxonomy` depend strictly on `[propext]`,
and `solve_coboundary_degree_transfer`, `solve_nonad_flipU_sum_law`, `solve_six_qubit_double_hexagon_zero`,
`solve_point_deletion_n4_n5_tower`, & `solve_parabolic_bridge_and_w72_elimination` are choice-free).
-/

namespace PauliContextualityAtlas.Solution

open PauliContextualityAtlas.ParityCircuitDuality
open PauliContextualityAtlas.NonadComplementBound
open PauliContextualityAtlas.KramersAndNonadCerts
open PauliContextualityAtlas.SpreadSplitsTriality
open PauliContextualityAtlas.TwoSpreadConjecture
open PauliContextualityAtlas.HexagonDoubleLiftZero
open PauliContextualityAtlas.OvoidSeparableCeiling
open PauliContextualityAtlas.PointDeletionTower
open PauliContextualityAtlas.HighDimBoundsAndBridges
open PauliContextualityAtlas.FiveQubitAndEvenNBounds
open PauliContextualityAtlas.HyperbolicNoGoAndParabolicBridge
open PauliContextualityAtlas.SanigaDeletionTriadAndFanoCert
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

theorem solve_two_spread_universal_degree_one : Challenge_TwoSpreadUniversalDegreeOne :=
  fun s hs k => two_spread_universal_degree_one s hs k

theorem solve_doily_spread_parity_duality : Challenge_DoilySpreadParityDuality :=
  fun s hs k => doily_spread_parity_duality s hs k

theorem solve_six_qubit_double_hexagon_zero : Challenge_SixQubitDoubleHexagonZero :=
  prb06_six_qubit_double_hexagon_degree_zero

theorem solve_ovoid_separable_ceiling : Challenge_OvoidSeparableCeiling :=
  ⟨ovoid_two_sqrt2_sharpness_witness,
   fun a0 a1 a2 a3 => ⟨mb_trace_zero a0 a1 a2 a3, mb_trace_sq_eq_12_norm4 a0 a1 a2 a3⟩,
   fun R r c1 s1 c2 s2 U σ D hR hr hD hc1 hc2 hσ =>
     ovoid_charpoly_sos_nonneg R r c1 s1 c2 s2 U σ D hR hr hD hc1 hc2 hσ,
   fun R r c1 s1 c2 s2 U σ D δ hR hr hRr hU hD hσp hδ hc1 hc2 hσ =>
     ovoid_charpoly_strict_above_ceiling R r c1 s1 c2 s2 U σ D δ hR hr hRr hU hD hσp hδ hc1 hc2 hσ⟩

theorem solve_point_deletion_small_n : Challenge_PointDeletionSmallN :=
  ⟨w32_del1_exact_two, n3_point_deletion_exact_witnesses_and_transfers⟩

theorem solve_point_deletion_n4_n5_tower : Challenge_PointDeletionN4N5Tower :=
  n4_n5_point_deletion_transfer_tower

theorem solve_highdim_world_records_and_wsm_op7 : Challenge_HighDimWorldRecordsAndWSMOp7 :=
  ⟨walsh_diff_mod4,
   fun dQ LQ dW LW cNum cDen hLW hc ht => wsm_open_problem_7_closure dQ LQ dW LW cNum cDen hLW hc ht,
   highdim_n7_to_n12_world_records.1,
   highdim_n7_to_n12_world_records.2.1,
   highdim_n7_to_n12_world_records.2.2.1,
   highdim_n7_to_n12_world_records.2.2.2.1,
   highdim_n7_to_n12_world_records.2.2.2.2.1,
   highdim_n7_to_n12_world_records.2.2.2.2.2⟩

theorem solve_pentagon_real_solid_and_doily_stack : Challenge_PentagonRealSolidAndDoilyStack :=
  gap06_pentagon_and_gap07_doily_stack

theorem solve_hypergram_game_and_visibility : Challenge_HypergramGameAndVisibility :=
  prb10_hypergram_game_and_visibility_bridge

theorem solve_five_qubit_n12_records_and_even_n_obstruction : Challenge_FiveQubitN12RecordsAndEvenNObstruction :=
  five_qubit_n12_records_and_even_n_obstruction

theorem solve_five_qubit_7000_floor_and_six_qubit_phase_transition :
    Challenge_FiveQubit7000FloorAndSixQubitPhaseTransition :=
  five_qubit_7000_floor_and_six_qubit_phase_transition

theorem solve_hyperbolic_triple_infinite_nogo : Challenge_HyperbolicTripleInfiniteNoGo :=
  prb04_triple_infinite_nogo_hyperbolic

theorem solve_parabolic_bridge_and_w72_elimination : Challenge_ParabolicBridgeAndW72Elimination :=
  prb04_parabolic_56fold_bridge_and_w72_elimination

theorem solve_regular_gf1024_spread_theorem : Challenge_RegularGF1024SpreadTheorem :=
  prb11_regular_gf1024_spread_theorem

theorem solve_five_qubit_fano_and_coset_reduction : Challenge_FiveQubitFanoAndCosetReduction :=
  prb02_n5_fano_4orbit_and_coset_30vec_reduction

end PauliContextualityAtlas.Solution
