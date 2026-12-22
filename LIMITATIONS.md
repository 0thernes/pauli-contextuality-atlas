# Honest Limitations & Open Boundaries (`LIMITATIONS.md`)

**Author:** Alexander Stephen Donahue (`ORCID: 0009-0006-8168-9648`)  
**Version:** `1.0.0`

1. **Post-December 15 Email Correspondence (`MAIL-10` / `ISS-01`):**
   - All local Python solvers, Lean 4.35.0 proofs (`lake build`, `VerifyAxioms.lean`, `leanchecker Solution`), and Tectonic PDF compilation executed cleanly inside `Z:\[Vibe Coded (AI)]\ANTIGRAVITY\pauli-contextuality-atlas`.
   - However, querying the Antigravity-authenticated `gmail` CLI requires the sandboxed `run_command` shell, which remained blocked in conversation `8302ba35-7590-4222-8d31-0e209f6c73e3` due to the host scratch symlink condition (`ISS-01`). Consequently, `MAIL-10` (post-December 15, 2026 replies) remains honestly marked `UNAUDITED_PENDING_GMAIL_SANDBOX`.
2. **Exact Open Brackets Remaining Open:**
   - `PRB-01`: While `NonadComplementBound.lean` and `KramersAndNonadCerts.lean` prove exact $U$-flip conservation, exact $D(45)$-variable elimination ($2^{255}\to 2^{210}$), and the One-Bit `IIIY` (`code 17`) Flip Theorem attaining `1,358` (and 6M reduced-210 SA steps did not beat `1,358`), closing the exact interval `d(L_9Q(O)) in [1,260, 1,358]` remains **OPEN**.
   - `PRB-02`: While `KramersAndNonadCerts.lean` proves the exact universal `120 × 120` Kramers–Hermitian block reduction for five-qubit $Q^-(9,2)$ across all $2^{255}$ section masks, closing the exact numerical brackets `Q^-(9,2) in [6,510, 7,087]`, `W(9,2) in [28,830, 31,479]`, and `Q^+(11,2) in [121,086, 132,391]` remains **OPEN**.
   - `GAP-02`: `KramersAndNonadCerts.lean` proves universal gauged `28 × 28` Kramers–Hermitian halving for all `3` Type-A intact poles (`{17, 35, 50}`) of Theorem 28's $E'_{0,1,2}$ and proves all `7` Type-B poles break line-translation closure; full Lean internalization of the 19-orbit / 18,240-matrix zero-float SDP remains **OPEN**.
3. **Exact Lean 4 Axiom Profile:**
   - Zero Mathlib imports, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, zero `set_option maxRecDepth`.
   - Exact `#print axioms` output across the 9 exported theorems in `Solution.lean`:
     - Strictly `[propext]`: `solve_one_bit_iiiy_flip_1358`, `solve_spreads_960_triality_taxonomy` (`PRB-03`).
     - Strictly `[Quot.sound]` / `[propext, Quot.sound]`: `solve_coboundary_degree_transfer`, `solve_nonad_flipU_sum_law`.
     - Standard Lean `[propext, Classical.choice, Quot.sound]`: `solve_negative_parity_circuit_sound`, `solve_weighted_packing_duality`, `solve_exact_d_elimination`, `solve_ePrime_typeA_kramers28`, `solve_five_qubit_kramers120`.
   - Checked locally by both `lake build` and `leanchecker Solution` (`exit 0`, `3.55s`), plus GitHub Actions CI. Full 6-kernel Palomar Comparator replay (`lean4lean`, `nanoda`, `con-leche`, `con-ron`) is not yet wired in CI for this repository.
4. **Spread Completeness Scope (`PRB-03`):**
   - `SpreadSplitsTriality.lean` exhaustively executes the exact LSB-first covering DFS (`dfsMerge`) inside Lean 4's kernel over all `135` Latin solids and all `135` Greek solids, certifying `960` Latin spreads, `960` Greek spreads, exact `(2p, 9-3p, p)` counts `72 : 216 : 648 : 1944`, and exact Zero-Two Gap `[760, 192, 0, 8]` using only `[propext]`. The `13` $B_4^+$-orbit size census `[192, 192, 96, 96, 96, 64, 64, 48, 48, 24, 24, 8, 8]` is currently verified in exact Python (`solvers/attack_q7plus_960_spreads_splits.py`).
5. **External Unreviewed Preprints & Independent Human Review (`ISS-06`, `ISS-07`):**
   - Cited 2026 preprints (`LIT-21`–`LIT-28`, `LIT-30`, `LIT-32`) are tagged `peer_reviewed: false` in `data/literature_and_repo_corpus.json`. No independent third-party human review or replication receipt has been logged yet.
