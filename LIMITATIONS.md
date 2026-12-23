# Honest Limitations & Open Boundaries (`LIMITATIONS.md`)

**Author:** Alexander Stephen Donahue (`ORCID: 0009-0006-8168-9648`)  
**Version:** `3.0.0`

1. **Resolved vs. Remaining Open Frontier Brackets (HONESTLY OPEN):**
   - **Grand Mega-Atlas Scope:** `0 / 2,000` grand unsolved Mega-Atlas conjectures are retired by this release; all advances target specific Pauli contextuality polar-space subproblems and bounds explicitly audited in `CLAIMS.md`.
   - **Remaining Open Brackets (`v3.0.0`):**
     - `PRB-01`: Exact nonad complement interval `d(L_9Q(O)) in [1,260, 1,358]` remains **OPEN** (gap `98`).
     - `PRB-02`: Although `v3.0.0` shatters all three 5Q/6Q lower bounds (`Q^-(9,2) in [6,512, 7,087]`, `W(9,2) in [28,839, 31,479]`, `Q^+(11,2) in [121,124, 132,391]`), establishes the exact conditional `7,000` floor on `1,575`-optimal `W(7,2)` sections, and proves the `N = 6` spectral non-heredity phase transition (`133,668 > 131,700` & `562,431 > 553,140`), the exact degrees of `Q^-(9,2)`, `W(9,2)`, `Q^+(11,2)`, `Q^-(11,2)`, and `W(11,2)` remain **OPEN**.
     - `PRB-04`: While the Triple Infinite No-Go Theorem on `Q^+(2N-1,2)` (no ovoids `N >= 5`, no line-spreads odd `N`, no generator-spreads odd `N >= 3`) and the exact `56`-fold parabolic deletion bridge `Q^+(9,2)\Q(8,2) <-> 240 x W(7,2)\Q^-(7,2)` are closed in Lean 4, exact degrees for `Q^+(9,2)\Q(8,2) in [3,673, 5,400]`, `W(7,2)\Q^-(7,2) in [857, 1,260]`, and `W(7,2)\Q^+(7,2) in [1,050, 1,100]` remain **OPEN**.
     - `PRB-11`: Although `v3.0.0` reconstructs Metod Saniga's exact `7,087` whiteboard partition, decodes `*a-g-a`, exhibits an all-violated 5-line quadratic doily spread (`7,082`), proves `528/528` uniform `(45+120)` Kramers-breaking on the regular `GF(2^{10})` spread `S_{165}`, and lifts all three lower bounds to `[6,511, 7,086]`, `[6,507, 7,082]`, and `[6,347, 6,922]` (`[6,347, 7,004]` regular), exact degrees for the deletion triad remain **OPEN**.
     - `PRB-12`: The 2-context gap on `Q^+(9,2)\{p} in [6,930, 6,932]` remains **OPEN**.
     - `PRB-06`: Adding non-hexagon / dot-dot-dot ambient lines of `W(11,2)` beyond the `27,909` zero-degree lines remains **OPEN**.
2. **Exact Separation of Lean 4 Kernel Proofs vs. Exact Rational / Matrix Certificates:**
   - **Inside Lean 4.35.0 Kernel (`24` theorems, `leanchecker --fresh Solution` PASS):** Zero Mathlib imports, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, zero `set_option maxRecDepth`.
   - **External Zero-Float Exact Rational & Exhaustive Finite-Spectrum Proofs (`solvers/prove_highdim_mod32_lp_bounds.py`, `solvers/prove_n5_exact_finite_and_spectral_obstructions.py`):** All 18 world-record lower bounds (`N = 5, 7, 8, 9, 10, 12`) are certified in 100% exact `fractions.Fraction` + `math.isqrt` arithmetic (and `N = 5` is independently proved over all `4 × 135,623` reachable `k`-vectors), while the integer transfers, All-Even-`N` Mod-8 Obstruction, Mod-32 congruence, and `4`-orbit Fano / `30`-coset reductions are kernel-verified in Lean 4 Theorems 16, 19, 24.
   - **External Exact Integer Matrix & Cholesky Spectral Certificates (`solvers/prove_n5_exact_finite_and_spectral_obstructions.py`):** The `240 × 240` degree-4 minimal polynomial `(M+3)(M-21)(M^2-18M-303)=0` is verified in exact Python arbitrary-precision integers (`dtype=object`, zero matrix), while the `N = 6` spectral bounds `lam_max(M_992) < 82.9511` and `lam_max(M_2016) < 169.7474` are certified via global Cholesky factorization `μ I - M = L L^T` with Frobenius backward error `‖(μ I - M) - L L^T‖_F < 10^{-11}`, and the resulting `ℤ[√6]` `7,000` ceiling and `N = 6` cross-multiplied inequalities are verified in Lean 4 Theorem 20.
   - **External 61-Orbit Ellipsoid Check (`solvers/prove_point_deletion_tower.py`) & `B_4^+`-Orbit Census (`solvers/attack_q7plus_960_spreads_splits.py`):** Retained cleanly as in `v2.0.0`.
3. **Multi-Kernel Verification Scope:**
   - All 24 theorems are independently checked by both `lake build` and `lake env leanchecker --fresh Solution` locally and in GitHub Actions CI. Full 6-kernel Palomar Comparator replay (`lean4lean`, `nanoda`, `con-leche`, `con-ron`) is not yet wired into this repository's CI workflow.
4. **Peer Review & Unreviewed Preprints (`ISS-06`, `ISS-07`):**
   - This manuscript and formalization have **not undergone external journal peer review**. Cited 2025–2026 preprints are explicitly flagged `peer_reviewed: false` in `data/literature_and_repo_corpus.json`.
