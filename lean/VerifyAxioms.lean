-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

import Solution

/-!
# Axiom Audit (`VerifyAxioms.lean`, v3.0.0 — 24 Machine-Checked Theorems)

Prints exact kernel axioms for all twenty-four exported theorems in `Solution.lean`.
Expected output: strictly within Lean's standard axioms `[propext, Classical.choice, Quot.sound]`
(ZERO `sorryAx`, ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`).
-/

#print axioms PauliContextualityAtlas.Solution.solve_coboundary_degree_transfer
#print axioms PauliContextualityAtlas.Solution.solve_negative_parity_circuit_sound
#print axioms PauliContextualityAtlas.Solution.solve_weighted_packing_duality
#print axioms PauliContextualityAtlas.Solution.solve_nonad_flipU_sum_law
#print axioms PauliContextualityAtlas.Solution.solve_exact_d_elimination
#print axioms PauliContextualityAtlas.Solution.solve_one_bit_iiiy_flip_1358
#print axioms PauliContextualityAtlas.Solution.solve_ePrime_typeA_kramers28
#print axioms PauliContextualityAtlas.Solution.solve_five_qubit_kramers120
#print axioms PauliContextualityAtlas.Solution.solve_spreads_960_triality_taxonomy
#print axioms PauliContextualityAtlas.Solution.solve_two_spread_universal_degree_one
#print axioms PauliContextualityAtlas.Solution.solve_doily_spread_parity_duality
#print axioms PauliContextualityAtlas.Solution.solve_six_qubit_double_hexagon_zero
#print axioms PauliContextualityAtlas.Solution.solve_ovoid_separable_ceiling
#print axioms PauliContextualityAtlas.Solution.solve_point_deletion_small_n
#print axioms PauliContextualityAtlas.Solution.solve_point_deletion_n4_n5_tower
#print axioms PauliContextualityAtlas.Solution.solve_highdim_world_records_and_wsm_op7
#print axioms PauliContextualityAtlas.Solution.solve_pentagon_real_solid_and_doily_stack
#print axioms PauliContextualityAtlas.Solution.solve_hypergram_game_and_visibility
#print axioms PauliContextualityAtlas.Solution.solve_five_qubit_n12_records_and_even_n_obstruction
#print axioms PauliContextualityAtlas.Solution.solve_five_qubit_7000_floor_and_six_qubit_phase_transition
#print axioms PauliContextualityAtlas.Solution.solve_hyperbolic_triple_infinite_nogo
#print axioms PauliContextualityAtlas.Solution.solve_parabolic_bridge_and_w72_elimination
#print axioms PauliContextualityAtlas.Solution.solve_regular_gf1024_spread_theorem
#print axioms PauliContextualityAtlas.Solution.solve_five_qubit_fano_and_coset_reduction
