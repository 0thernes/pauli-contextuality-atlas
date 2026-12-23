-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

import Solution

/-!
# Axiom Audit (`VerifyAxioms.lean`, v2.0.0 — 18 Machine-Checked Theorems)

Prints exact kernel axioms for all eighteen exported theorems in `Solution.lean`.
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
