# Honest Limitations & Open Boundaries (`LIMITATIONS.md`)

**Author:** Alexander Stephen Donahue (`ORCID: 0009-0006-8168-9648`)  
**Version:** `4.0.0`

1. **Resolved vs. Remaining Open Frontier Brackets (HONESTLY OPEN):**
   - **Grand Mega-Atlas Scope:** `0 / 2,000` grand unsolved Mega-Atlas conjectures are retired by this release; all advances target specific Pauli contextuality polar-space subproblems and bounds explicitly audited in `CLAIMS.md`.
   - **Newly Closed in `v4.0.0`:**
     - `PRB-06` (Classical & Skew Split Cayley Hexagon Dichotomy + 6Q Triple-Pairing Collapse): **CLOSED** in Lean 4 (Thms. 12, 28) across both 3Q embeddings (`d(H_class) = d(H_skew) = 0`), both 3Q complements (`d(W(5,2)\H_class) = 0` vs exact `d(W(5,2)\H_skew) = 24` via `24` disjoint Mermin grids), and all `35,847` commuting lines of all three 6Q pairings (`class×class`, `class×skew`, `skew×skew`). Only anticommuting-pair ambient 6Q dot-dot-dot lines carry contextuality.
     - `PRB-08` (All-$N$ Doily Negative-Line Spectrum): **CLOSED FOR ALL $N \ge 2$** in Lean 4 (Thms. 26–27): forbidden `{0,1,2,13,14,15}` universally, strictly odd `{3,5,7,9,11}` for ALL linear doilies in ALL $N \ge 2$ (realized from $N = 4$), and full `{3..12}` for quadratic doilies from $N = 5$. (The exact $N = 4$ quadratic exclusion of `{10, 12}` observed in `250,000` random trials is noted empirically and not claimed as a theorem.)
     - `GAP-06` / `BRG-07` (`(3,5)` + `(4,7)` QSS Real-Solid Hierarchy): **CLOSED** in Lean 4 (Thms. 17, 30).
     - `GAP-12` (All-Even-$N$ Kramers Non-Tightness): **CLOSED UNIVERSALLY FOR ALL EVEN $N \ge 6$ TO INFINITY** in Lean 4 (Thm. 25: `d(Q^-(4m-1,2)) ≥ v_K(2m) + 2^{3m-11}` for all $m \ge 4$, plus $N = 6$ `+24`).
   - **Remaining Open Brackets (`v4.0.0`):**
     - `PRB-01`: Exact nonad complement interval `d(L_9Q(O)) in [1,260, 1,358]` remains **OPEN** (gap `98`, confirmed resistant under `210`-variable C parallel tempering).
     - `PRB-02`: Exact degrees of `Q^-(9,2) in [6,512, 7,087]`, `W(9,2) in [28,839, 31,479]`, `Q^+(11,2) in [121,124, 132,391]`, `Q^-(11,2)`, `W(11,2)`, and higher $N$, as well as an analytic infinite-family separation theorem for **odd** $N \ge 11$, remain **OPEN**.
     - `PRB-04` & `PRB-12`: Although `v4.0.0` lifts `W(7,2)\Q^-(7,2)` from `857` to `[1,184, 1,260]` (`+327`), lifts `Q^+(9,2)\Q(8,2)` from `3,673` to `[5,075, 5,400]` (`+1,402`), and closes exact `d(Q^+(7,2)\Q(6,2)) = 252` and `d(W(5,2)\Q^+(5,2)) = 42`, exact degrees for `W(7,2)\Q^-(7,2) in [1,184, 1,260]`, `W(7,2)\Q^+(7,2) in [1,050, 1,100]`, `Q^+(9,2)\Q(8,2) in [5,075, 5,400]`, and the gap-2 bracket `Q^+(9,2)\{p} in [6,930, 6,932]` remain **OPEN**.
     - `PRB-11`: Exact degrees for Metod Saniga's Dec 18–20 deletion triad `[6,511, 7,086]`, `[6,507, 7,082]`, and `[6,347, 6,922]` (`[6,347, 7,004]` regular `S_{165}`) remain **OPEN**.
2. **Exact Separation of Lean 4 Kernel Proofs vs. Exact Rational / Matrix Certificates:**
   - **Inside Lean 4.35.0 Kernel (`30` theorems across `19` modules, `leanchecker --fresh Solution` PASS):** Zero Mathlib imports, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, zero `set_option maxRecDepth`.
   - **Infinite All-Even-$N$ & Tangent-Cubic Bridges (Thms. 25 & 29):** All discrete Mod-8 mode-separation inequalities (`∀ m ≥ 1`), discrete Markov mode counts (`∀ m ≥ 2`), universal `97,409 > 86,016` exponential separation inequalities (`∀ m ≥ 4`), universal tangent-cubic polynomial identities, and exact integer/rational `N = 4, 5, 14..20` transfers are proved inside Lean 4's kernel; the standard Hermitian spectral-trace identities (`Tr(A B^2)`, `Tr(A^3)`, Kramers pairing of $Q^-(2N-1,2)$ operators, and rank-2 Walsh compression $E_S \le K_{\mathrm{comp}} \Delta$) are proved analytically in the monograph and cross-checked in exact arithmetic in Python.
   - **External Zero-Float Exact Rational, Exhaustive Finite-Spectrum, Matrix & Cholesky Certificates (`solvers/`):** Retained and extended cleanly (`12` exact Python scripts, `11` JSON reports); exact exhaustive `d(W(5,2)\Q^+(5,2)) = 42` was verified over all `2^28` states by a bit-sliced C program (`gcc -O3`).
3. **Multi-Kernel Verification Scope:**
   - All 30 theorems are independently checked by both `lake build` and `lake env leanchecker --fresh Solution` locally and in GitHub Actions CI. Full 6-kernel Palomar Comparator replay (`lean4lean`, `nanoda`, `con-leche`, `con-ron`) is not yet wired into this repository's CI workflow.
4. **Peer Review & Unreviewed Preprints (`ISS-06`, `ISS-07`):**
   - This manuscript and formalization have **not undergone external journal peer review**. Cited 2025–2026 preprints are explicitly flagged `peer_reviewed: false` in `data/literature_and_repo_corpus.json`.
