-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

import Solution

/-!
# Axiom Audit (`VerifyAxioms.lean`)

Prints exact kernel axioms for all nine exported theorems in `Solution.lean`.
Expected output: strictly within Lean's standard axioms `[propext, Classical.choice, Quot.sound]`
(`solve_one_bit_iiiy_flip_1358` & `solve_spreads_960_triality_taxonomy` strictly `[propext]`;
ZERO `sorryAx`, ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`).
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
