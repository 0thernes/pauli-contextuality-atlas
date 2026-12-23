# Honest Limitations & Open Boundaries (`LIMITATIONS.md`)

**Author:** Alexander Stephen Donahue (`ORCID: 0009-0006-8168-9648`)  
**Version:** `2.0.0`

1. **Resolved vs. Remaining External Boundaries:**
   - **Resolved in `v2.0.0` (`ISS-01`, `MAIL-10`, `BUG-01..03`, `BUG-11`):** Full dual-account Gmail correspondence (`MAIL-01..12` through December 22, 2026) has been audited cleanly (zero private email contents or third-party PDFs are committed into this public repository); all four `v1.0.0` arithmetic typos (`BUG-11`) were corrected; and companion-repository documentation bugs `BUG-01..03` were patched and pushed directly to `main` (`80fbdd8` on `pauli-contextuality-lab`, `6aeae4d` on `pauli-doily-bridge`).
   - **Remaining Open Frontier Brackets (HONESTLY OPEN):**
     - `PRB-01`: Exact nonad complement interval `d(L_9Q(O)) in [1,260, 1,358]` remains **OPEN** (a single-elliptic-quadric LP exhibits an exact tight face `6m - A = 1,323` between Type-A `(252, 189)` and Type-B `(270, 297)` extrema, showing that lifting `1,323` requires either multi-quadric coupling or raising the `1,575` `D-U-U` failure floor `v_1` above `315`).
     - `PRB-02`: Exact five-qubit polar-space brackets `Q^-(9,2) in [6,510, 7,087]`, `W(9,2) in [28,830, 31,479]`, and `Q^+(11,2) in [121,086, 132,391]` remain **OPEN**.
     - `PRB-11`: Metod Saniga's Dec 2026 five-qubit $Q^-(9,2)$ deletion triad (`19,634 / 19,630 / 19,470` lines after deleting 1 point, 1 line, or 1 generator) remains **OPEN** for exact degrees.
     - `PRB-06`: While `HexagonDoubleLiftZero.lean` proves exact degree `0` for ALL `23,814` solid-dot-dot lines (`27,909` extended lines) of the 6Q polar-disjoint double-hexagon construction, adding non-hexagon / dot-dot-dot ambient lines of $W(11,2)$ remains **OPEN**.
     - `Q^+(9,2)\{p}`: `PointDeletionTower.lean` narrows the five-qubit hyperbolic single-point deletion to `[6,930, 6,932]` (exact gap of `2` remains **OPEN**, mirroring the 4Q Octad gap pattern).
2. **Exact Separation of Lean 4 Kernel Proofs vs. Exact Rational / Orbit Certificates:**
   - **Inside Lean 4.35.0 Kernel (`18` theorems, `leanchecker Solution` PASS):** Zero Mathlib imports, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, zero `set_option maxRecDepth`.
     - Strictly `[propext]`: `solve_one_bit_iiiy_flip_1358`, `solve_spreads_960_triality_taxonomy`.
     - Strictly `[Quot.sound]` / `[propext, Quot.sound]`: `solve_coboundary_degree_transfer`, `solve_nonad_flipU_sum_law`, `solve_six_qubit_double_hexagon_zero`, `solve_point_deletion_n4_n5_tower`.
     - Standard Lean `[propext, Classical.choice, Quot.sound]`: remaining `12` exported theorems (`solve_negative_parity_circuit_sound`, `solve_weighted_packing_duality`, `solve_exact_d_elimination`, `solve_ePrime_typeA_kramers28`, `solve_five_qubit_kramers120`, `solve_two_spread_universal_degree_one`, `solve_doily_spread_parity_duality`, `solve_ovoid_separable_ceiling`, `solve_point_deletion_small_n`, `solve_highdim_world_records_and_wsm_op7`, `solve_pentagon_real_solid_and_doily_stack`, `solve_hypergram_game_and_visibility`).
   - **External Zero-Float Exact Rational LP (`solvers/prove_highdim_mod32_lp_bounds.py`):** All 12 world-record lower bounds ($N=7\text{--}10$) are certified in 100% exact `fractions.Fraction` and `math.isqrt` arithmetic (with analytical convex tail over ALL $j \ge 0$), while the `Q^- → W → Q^+` double-counting transfers and `N=10..12` upper-bound trace products are verified inside Lean 4 Theorem 16.
   - **External 61-Orbit Ellipsoid Check (`solvers/prove_point_deletion_tower.py`):** The 61-orbit $W(5,2)$ assignment census ($n \le 93$, `3,416` outer-point ellipsoid refutations) closing $d(Q^-(7,2)\setminus\{p\}) = 306$ is verified in exact Python (`numba`/integer arithmetic), while all double-counting transfers (`2, 18, 60, 1,554, 6,930`) and the explicit `1,554` witness (`cssSign4` on `5,292` lines) are verified inside Lean 4 Theorems 14–15.
   - **External `B_4^+`-Orbit Census (`PRB-03`):** The `13` $B_4^+$-orbit sizes `[192, 192, 96, 96, 96, 64, 64, 48, 48, 24, 24, 8, 8]` are verified in exact Python (`solvers/attack_q7plus_960_spreads_splits.py`), while all `960 + 960` spreads, affine `(2p, 9-3p, p)` counts, and Zero-Two Gap `[760, 192, 0, 8]` are verified inside Lean 4 Theorem 9 (`[propext]` only).
3. **Multi-Kernel Verification Scope:**
   - All 18 theorems are independently checked by both `lake build` and `lake env leanchecker --fresh Solution` locally and in GitHub Actions CI. Full 6-kernel Palomar Comparator replay (`lean4lean`, `nanoda`, `con-leche`, `con-ron`) is not yet wired into this repository's CI workflow.
4. **Peer Review & Unreviewed Preprints (`ISS-06`, `ISS-07`):**
   - This manuscript and formalization have **not undergone external journal peer review**. Cited 2025–2026 preprints are explicitly flagged `peer_reviewed: false` in `data/literature_and_repo_corpus.json`.
