-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

import Challenge

/-!
# Constructive Solutions (`Solution.lean`, v5.0.0 — 38 Machine-Checked Theorems)

Discharges all thirty-eight `Challenge.lean` theorems strictly within Lean's standard axioms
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
open PauliContextualityAtlas.InfiniteEvenNKramersSeparation
open PauliContextualityAtlas.DoilyCompleteSpectrumAllN
open PauliContextualityAtlas.SkewHexagonDichotomyAnd6Q
open PauliContextualityAtlas.CubicKramersComplementAndSteane
open PauliContextualityAtlas.QuarticVarianceAndSectionSquare
open PauliContextualityAtlas.HoggarPauliFlatAndGLWitness
open PauliContextualityAtlas.QuantumCatalyticSpaceBridge
open PauliContextualityAtlas.KochenSpecker3DMinimality
open PauliContextualityAtlas.FrembsNonCohomologicalAndVisibility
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

theorem solve_infinite_even_n_kramers_separation : Challenge_InfiniteEvenNKramersSeparation :=
  ⟨even_n_mod8_mode_gap,
   discrete_markov_good_modes,
   infinite_even_n_exponential_kramers_separation,
   highdim_n14_to_n20_records_and_n14_bracket.1,
   highdim_n14_to_n20_records_and_n14_bracket.2.1,
   highdim_n14_to_n20_records_and_n14_bracket.2.2.1,
   highdim_n14_to_n20_records_and_n14_bracket.2.2.2.1,
   highdim_n14_to_n20_records_and_n14_bracket.2.2.2.2⟩

theorem solve_doily_cohomology_and_linear_odd_parity_all_N :
    Challenge_DoilyCohomologyAndLinearOddParityAllN :=
  ⟨doily_cohomology_spectrum_exact,
   doily_universal_neg_bounds,
   linear_doily_odd_parity_all_N⟩

theorem solve_doily_full_spectrum_realization : Challenge_DoilyFullSpectrumRealization :=
  doily_full_spectrum_realization_n4_linear_n5_quadratic

theorem solve_skew_hexagon_dichotomy_and_6q_collapse :
    Challenge_SkewHexagonDichotomyAnd6QCollapse :=
  skew_vs_classical_hexagon_complete_dichotomy

theorem solve_cubic_kramers_quadric_complement_bounds :
    Challenge_CubicKramersQuadricComplementBounds :=
  cubic_kramers_quadric_complement_bounds

theorem solve_steane_713_real_solid_3plus4_bridge :
    Challenge_Steane713RealSolid3Plus4Bridge :=
  steane_713_real_solid_3plus4_bridge

theorem solve_quartic_variance_and_section_square :
    Challenge_QuarticVarianceAndSectionSquare :=
  ⟨quartic_variance_identity_exact,
   section_square_quartic_master_cancellation,
   finite_D_quartic_two_level_maximizer,
   post_hoggar_quartic_variance_lifts_and_magic17_spectra.2.2.1,
   post_hoggar_quartic_variance_lifts_and_magic17_spectra.2.2.2.1,
   ⟨post_hoggar_quartic_variance_lifts_and_magic17_spectra.2.2.2.2.1.1,
    post_hoggar_quartic_variance_lifts_and_magic17_spectra.2.2.2.2.1.2.2.1,
    post_hoggar_quartic_variance_lifts_and_magic17_spectra.2.2.2.2.2.1.2.2.1,
    post_hoggar_quartic_variance_lifts_and_magic17_spectra.2.2.2.2.2.2.2.2.1⟩⟩

theorem solve_hoggar_pauli_flat_and_gl_witness :
    Challenge_HoggarPauliFlatAndGLWitness :=
  ⟨hoggar_two_pow_plus_one_square_iff,
   hyperbolic_pauli_flat_unique_n4,
   domino_transfer_q7m_w7_q9p,
   hoggar_pauli_flat_and_gl_witness_master⟩

theorem solve_quantum_catalytic_space_bridge :
    Challenge_QuantumCatalyticSpaceBridge :=
  ⟨clifford_1plus1_cnot_subadditivity,
   t_gate_sqrt2_amplification_bound,
   catalytic_t_count_and_width_lower_bound,
   fun h => (dqc1_collapse_eq_3_and_dqck_clean_qubits h).1,
   quantum_catalytic_bridge_finite_audit⟩

theorem solve_kochen_specker_3d_minimality :
    Challenge_KochenSpecker3DMinimality :=
  ⟨conway_kochen_31_uncolorable,
   rank_d_psd_dimension_witness_contradiction,
   hoffman_singleton_sos_algebraic_identity,
   ks_3d_minimality_master_audit⟩

theorem solve_frembs_noncohomological_and_visibility :
    Challenge_FrembsNonCohomologicalAndVisibility :=
  ⟨frembs_cameron_liebler_and_n3_obstructions,
   ⟨sic_visibility_wall_shattering.1.1,
    sic_visibility_wall_shattering.1.2.2.1,
    sic_visibility_wall_shattering.1.2.2.2.2.1,
    sic_visibility_wall_shattering.2.1.1,
    sic_visibility_wall_shattering.2.1.2.1,
    sic_visibility_wall_shattering.2.1.2.2.1,
    sic_visibility_wall_shattering.2.1.2.2.2,
    sic_visibility_wall_shattering.2.2.1,
    sic_visibility_wall_shattering.2.2.2⟩⟩

theorem solve_quartic_moment_hoggar : Challenge_QuarticMomentHoggar :=
  PauliContextualityAtlas.QuarticMomentHoggar.quartic_moment_hoggar_master

theorem solve_frembs_frame_functions : Challenge_FrembsFrameFunctions :=
  PauliContextualityAtlas.FrembsFrameFunctions.frembs_frame_functions_master

theorem solve_ePrime_252_met_sdp : Challenge_NonadEPrime252MetSdp :=
  PauliContextualityAtlas.NonadEPrimeCerts.ePrime_252_met_sdp_master

end PauliContextualityAtlas.Solution
