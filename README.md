# Pauli Contextuality Atlas (`pauli-contextuality-atlas`)

**Author:** Alexander Stephen Donahue (`Alexander S. Donahue`), Independent Researcher, Spokane, WA, USA  
**ORCID:** [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648) · **Contact:** `0_0@0thernes.art` · **Portfolio:** [`github.com/0thernes`](https://github.com/0thernes)  
**Version:** `6.0.0` · **Lean 4.35.0 (`zero-Mathlib`, `38` Theorems, `leanchecker` PASS)** · **Tectonic AMS-LaTeX PDF (`0` warnings)**

---

## Flagship Machine-Checked Breakthroughs (`v6.0.0` — 38 Exported Lean 4 Theorems)

All **38 exported theorems** in [`lean/Solution.lean`](lean/Solution.lean) compile cleanly with **zero Mathlib**, **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, **zero custom axioms**, and pass both **`VerifyAxioms.lean`** (strictly within `[propext, Classical.choice, Quot.sound]`, with Theorem 23 depending on **zero axioms `∅`**, Theorems 6, 9, 27, 30 strictly on **`[propext]`**, and 10 theorems completely free of `Classical.choice`) and independent **`leanchecker --fresh Solution`** (exit `0`).

### New Exhaustive Closures & `GAP-02` Certification in `v6.0.0` (Theorems 36–38)

1. **Theorem 36 — Unconditional Exhaustive `W(3,2)` Quartic Moment Closure (`max Tr(A_f⁴)/4 = 477 < 525`) & Discrete Hamburger Ceiling** ([`QuarticMomentHoggar.lean`](lean/PauliContextualityAtlas/QuarticMomentHoggar.lean); [`test_quartic_moment_hoggar.py`](solvers/test_quartic_moment_hoggar.py))
   - Proves the universal discrete Cauchy–Schwarz / Hamburger ceiling $36\beta^2 \le m(\mu_4 - m^2)$ directly in Lean 4.
   - Exhaustively audits ALL $2^{15} = 32{,}768$ Boolean valuations (`2,048` gauge-fixed orbits) of $W(3,2)$ inside Lean's kernel, proving **$\max_f \mathrm{Tr}(A_f^4)/4 = 477 < 525$** and closing **$d(W(3,2)) = 3$ directly from Okumura's cubic floor `2`** via $4{,}356 > 3{,}780$, alongside the exact $\mathbb{Z}[\sqrt{3}]$ degree-4 extremal polynomial $(t^2 - 6t - 3)(t + 3)^2$ and conditional $N = 3..5$ CSS quartic lifts (`19, 302, 1,516, 6,937, 6,725`).

2. **Theorem 37 — Frembs (`arXiv:2608.11993`) Exhaustive `2⁶⁰` Unit-Propagation DFS Necessity & Unconditional All-$n \ge 3$ Constancy** ([`FrembsFrameFunctions.lean`](lean/PauliContextualityAtlas/FrembsFrameFunctions.lean); [`verify_frembs_frame_functions.py`](solvers/verify_frembs_frame_functions.py))
   - Closes BOTH remaining holes from Theorem 35: proves soundness of a 6-sharded unit-propagation DFS over **ALL $2^{60}$ arbitrary Boolean functions on $\mathrm{Stab}_2$** (`60` states, `105` bases), establishing exact cardinality `w = 1: 0`, `w = 2: EXACT 192` (`6` ovoids × `32` signs with `(5, 20, 5)` pair-sum signature), `w = 3: 0`.
   - Proves **unconditional $n = 3$ constancy** (`w ∈ {0, 8}` — eliminating ALL `w = 4` supports, canonical or non-canonical!) via an elementary 2-case refutation (`9 > 7` pairwise-anticommuting bound + `315 > 135` Fano packing) and **all-$n \ge 3$ global constancy** on connected 8D stabilizer eigenspace covers.

3. **Theorem 38 — `GAP-02` CLOSED: Pure-Kernel `E'_{0,1,2}` (`d = 252`) Kronecker-Cholesky Soundness & `10/10` MET-SDP Certificates + `18,240/18,240` Exact Verifier** ([`NonadEPrimeCerts.lean`](lean/PauliContextualityAtlas/NonadEPrimeCerts.lean); [`NonadEPrimeCertsData.lean`](lean/PauliContextualityAtlas/NonadEPrimeCertsData.lean); [`verify_eprime_18240_exact.py`](solvers/verify_eprime_18240_exact.py))
   - Proves universal exact-integer `56 × 56` Gershgorin–Cholesky + frustrated-triangle soundness (`ePrime_met_sdp_sound`) and zero-carry Kronecker base-$2^{45}$ dot-product equivalence (`kronecker_dot_eq_56`).
   - Independently verifies inside Lean 4's kernel **ALL `10 / 10` hard MET-SDP certificates** (`cert0..cert9`, covering all `968` non-degree-shift masks: `288` Type-A orb 41 + `672` Type-B orb 41 + `8` Type-A orb 24 at `SCALE = 256`), paired with a standalone zero-float exact-integer verifier certifying **all `18,240 / 18,240` matrices** (`10` MET-SDP + `17,272` degree-shift) across all `19` $W(5,2)$ orbits ($n \le 89$).

### Five-Front Breakthroughs in `v5.0.0` (Theorems 31–35)

1. **Front 1 — Post-Hoggar Quartic-Variance Identity, Universal Section-Square Master Cancellation, & Magic-Ratio-17 `-3` Family** ([`QuarticVarianceAndSectionSquare.lean`](lean/PauliContextualityAtlas/QuarticVarianceAndSectionSquare.lean), Theorem 31; [`prove_v5_five_front_breakthroughs.py`](solvers/prove_v5_five_front_breakthroughs.py))
   - **Exact Commuting-Sum Quartic-Variance Identity (`∀ N`, all 3 polar spaces $W, Q^+, Q^-$):** Proves in cleared-denominator integer arithmetic that $m_4(A_f) = m^2 + \frac{36(L_S-2v)^2}{m} + 16\sum_w (v_w - \bar v)^2$.
   - **Universal All-$N$ Section-Square–Quartic Master Cancellation:** Unifies Brent Jonah's Section-Square Law with $\mathrm{Tr}(A_f^4)$ identically (`diff = 0`): $\sum_{p \in W(2N-1,2)} B_p^2 = (2^{2N-4}-1)B_{\mathrm{tot}}^2 + 2^{2N-6}(\mathrm{Tr}(A_f^4)/2^N - m^2)$.
   - **Finite-$D$ Quartic Maximizer & Integer Variance Lifts (zero LP, zero floats):** Proves $k = 1$ uniquely maximizes $(D-k)^3 + k^3$, and lifts BOTH **`W(7,2)` (`1,451 → 1,452`, residue `18`)** and **`W(9,2)` (`28,786 → 28,787`, residue `426`)** strictly past Okumura's cubic floor purely from integer variance.
   - **Magic-Ratio-17 Universal `-3` Eigenvalue Family:** Exact minimal polynomials & cubic/quartic traces on $Q^-(7,2)$ (`(x+3)(x^2-18x-287)`, $m_4=80{,}269$), $W(7,2)$ (`(x+3)(x^2-42x-1095)`, $m_4=827{,}325$), and $Q^+(9,2)$ (`(x+3)(x^2-90x-4247)`, $m_4=7{,}477{,}789$).

2. **Front 3 — All-$N$ Catalan/Mihăilescu Hoggar (`N=3`) & Real Pauli-Flat (`N=4`) Uniqueness + GL($N$,2) Hyperbolic Witness Tower** ([`HoggarPauliFlatAndGLWitness.lean`](lean/PauliContextualityAtlas/HoggarPauliFlatAndGLWitness.lean), Theorem 32)
   - **Elementary All-$N$ Uniqueness:** Proves $2^N + 1 = k^2 \iff N = 3 \wedge k = 3$ ($\forall N \ge 1$) and $2^{N-1} + 1 = k^2 \iff N = 4 \wedge k = 3$ ($\forall N \ge 2$), proving that the $d=8$ Hoggar fiducial ($W/Q^-$) and $d=16$ real Pauli-flat state $\psi_{16}$ ($Q^+$) are the **UNIQUE** integer-eigenvalue Okumura Pauli-flat extremizers across ALL qubit dimensions!
   - **Kernel-Verified Witnesses & Closed-Form GL($N$,2) Tower:** Kernel-verifies Hoggar $h = (-1+2i,1^7) \in \mathbb{Z}[i]^8$ (`63/63` flat `±1/3`, `63/315` viols), $\psi_{16} = (-3,1^{15}) \in \mathbb{Z}^{16}$ (`135/135` flat `±1/3` on $Q^+(7,2)$, `0` on `120` skew Paulis, `315/1,575` viols), the exact 119-bit $Q^-(7,2)$ witness hitting `315/1,071`, closed-form GL($N$,2) formula $V(N)$ (`21, 315, 6975, 138663, 2488311, 42197655`), and the `315 → 1,575 → 6,975` domino chain.

3. **Front 2 — Quantum Catalytic Space (`BQCL ⊆ DQC1`) ↔ Pauli Contextuality Bridge** ([`QuantumCatalyticSpaceBridge.lean`](lean/PauliContextualityAtlas/QuantumCatalyticSpaceBridge.lean), Theorem 33)
   - Connects Buhrman et al. (`arXiv:2506.16324`), Kim (`arXiv:2506.15147`), Son et al. (*PRL* 136, 050202), and Agarwala–Alekseev–Vinciguerra (ITCS 2026) directly to Pauli contextuality.
   - **Exact `1+1` vs. `1+2` Catalytic Dichotomy:** Exhaustively audits all `720` $\mathrm{Sp}(4,2)$ elements (`72` product/swap + `648` CNOT-type = `10` unordered splits) and proves strict `1+1` correlated catalytic Clifford monotonicity, contrasted with an exact Gaussian-integer `1+2` subadditivity break witness (`H_in = 112/15 < 113/15 = H_out`, `+1/15`).
   - **Uncorrelated Catalytic $T$-Count / $T$-Depth & $\mathsf{DQC1} = 3$ Collapse:** Proves single-$T$ $\sqrt{2}$ amplification, catalytic $T$-count lower bounds `t ≥ 3` (Hoggar) and `t ≥ 4` ($\psi_{16}$), width bound $d_T(k_S + k_C) \ge t$, exact $\mathsf{DQC1} = 3$ collapse across all $N$, and full clean-qubit saturation ($k = 3$ Hoggar, $k = 4$ $Q^+(7,2)$).

4. **Front 4 — 3D Kochen–Specker Minimality Wall & Certified Integer Rank-3 PSD / Lovász-$\vartheta$ SOS Oracle** ([`KochenSpecker3DMinimality.lean`](lean/PauliContextualityAtlas/KochenSpecker3DMinimality.lean), Theorem 34)
   - **Cabello 2025 (*PRL* 135, 190203 / `arXiv:2508.07335`) in Exact $\mathbb{Z}[\omega]^3$:** Kernel-verifies all `33` vectors, `78` edges, `14` bases, AND discovers/proves its **`13`-basis load-bearing Yu–Oh core** (the axis basis `(0,1,2)` is redundant as a sum-to-1 constraint, while all `13` non-axis bases are strictly critical via `13` explicit kernel-verified bitmask witnesses!).
   - **Conway–Kochen `31` ($\mathbb{Z}^3$) & Peres `33` ($\mathbb{Z}[\sqrt{2}]^3$):** Proves `checkKSTree_sound` and certifies Conway–Kochen `31` uncolorability (`71` edges, `17` bases, `14`-node refutation tree) inside Lean's kernel, alongside Peres `33` (`72` edges, `16` bases; `16`-node refutation verified in Python).
   - **Certified Integer Rank-3 PSD / Lovász-$\vartheta$ SOS Proof on Hoffman–Singleton:** Proves `rank_d_psd_dimension_witness_contradiction`, kernel-verifies girth-5 $C_4$-free & $K_4$-free `srg(50,7,0,1)` (`A^2 + A - 6I = J`), proves algebraically `(5A + 15I - J)^2 = 25(15I + 5A - J) ⪰ 0`, and `3 · 750 = 2,250 < 2,500 = 50^2` ⇒ ZERO $\mathbb{C}^3$ orthogonal representations ($\vartheta(\overline{\mathrm{HS}}) = 10/3 > 3$).

5. **Front 5 — Frembs (`arXiv:2608.11993`) Complete `192`-Ovoid Cameron–Liebler Classification, `N=3` Collapse, & SI-C Visibility Wall Shattering** ([`FrembsNonCohomologicalAndVisibility.lean`](lean/PauliContextualityAtlas/FrembsNonCohomologicalAndVisibility.lean), Theorem 35)
   - **Complete $N=2$ Classification:** Kernel-verifies ALL `6` ovoids × `32` sign vectors = **`192` non-trivial Cameron–Liebler Boolean frame functions** $X_{O,\varepsilon} = \frac{1}{2}(I + \sum_{u \in O} \varepsilon_u P_u)$ (`w = 2/4` on all `60` 2-qubit stabilizer states, consistent across all `30` rank-2 eigenspaces, golden-ratio spectrum $X^2 - X - I = 0$).
   - **$N=3$ Non-Cohomological Collapse:** Kernel-audits all `256` 3-var Boolean Walsh multisets (`w=1,2,3` killed by $W(5,2), Q^-(5,2)$ degrees & Ovoid No-Go) plus exact **`7`-plane and `6`-plane GF(2) affine-plane parity certificates** killing both canonical `w=4` supports $W(5,2) \setminus p^\perp$ and $W(5,2) \setminus Q^-(5,2)$.
   - **SI-C Noise Visibility Wall Shattering (`arXiv:2610.26465`):** Exact cleared-denominator proof separating the `1/5` plateau ($\nu_{\mathrm{ctx}} = 3/5 = 0.6000$) from the `5/17` breakthrough on $Q^-(7,2), W(7,2), Q^+(9,2)$ ($\nu_{\mathrm{ctx}} = 7/17 \approx 0.4118$, exact drop `16/85`), $Q^-(9,2)$ ($\le 6{,}611/19{,}635 \approx 0.3367$), and $Q^+(41,2)$ ($< 1/500$).

### Retained `v1.0.0`–`v4.0.0` Flagship Theorems (Theorems 1–30)

- **Theorems 25–30 (`v4.0.0`):** Infinite All-Even-$N$ Exponential Kramers Separation Theorem ($\forall m \ge 4$, $d(Q^-(4m-1,2)) \ge v_K(2m) + 2^{3m-11}$, 30 world records $N=5..21$, first 14Q bracket); `PRB-08` complete All-$N$ doily cohomology palindrome & universal linear odd-parity; `PRB-06` Coolsaet skew hexagon `0` vs `24` dichotomy & 6Q `35,847`-line collapse; universal $\mathrm{Tr}(A B^2)$ tangent-cubic complements (`1,184 / 5,075 / 22,298 / 252 / 42`); and Steane `[[7,1,3]]` $(4,7)$ real-solid `35/35` bridge (`[propext]` only).
- **Theorems 19–24 (`v3.0.0`):** Dual-proved `N = 5` & `N = 12` world records, `Q^-(9,2)` `7,000` conditional floor & `N = 6` non-heredity spectral phase transition, `PRB-04` Triple Infinite $Q^+(2N-1,2)$ No-Go, `56`-fold parabolic bridge, `PRB-11` regular `GF(2^{10})` `165`-spread (`∅` axioms!), and `4`-orbit Fano / `30`-coset reduction.
- **Theorems 1–18 (`v1.0.0`–`v2.0.0`):** Saniga Two-Spread Conjecture (`d=1` all $N \ge 2$); `PRB-06` 6Q double-hexagon; `GAP-08` `2√2` SOS ceiling; Point-Deletion Tower (`2, 8, 18, 60, 306, 1,554, [6,930, 6,932]`); `N = 7..10` world records & WSM OP7; `PRB-03` $D_4$-triality `960 + 960` spread taxonomy (`[propext]`); `PRB-01` `D(45)` elimination & one-bit `IIIY` flip (`1,358`, `[propext]`); `GAP-02` Kramers-28 & `PRB-02` Kramers-120; `BRG-01` $H^1$ invariance & parity-circuit duality.

---

## Complete Atlas & Dossier Architecture (`v6.0.0`)

- **120-Item, 10-Class Diagnostic Dossier:** [`data/atlas_10_class_findings.json`](data/atlas_10_class_findings.json) · [`docs/ATLAS_10_CLASS_DOSSIER.md`](docs/ATLAS_10_CLASS_DOSSIER.md) (`10×12` classes, `204` domain incidences, `77` multi-domain items, `55` primary refs, `12` audited email threads, `9` verified `0thernes` repos)
- **8 Escalation Towers, 25 Bridges & `82`-Row `N=2..21` Ladder:** [`data/towers_and_bridges.json`](data/towers_and_bridges.json) · [`docs/TOWERS_PATHWAYS_BRIDGES.md`](docs/TOWERS_PATHWAYS_BRIDGES.md)
- **Interconnected Knowledge Graph (`110` Nodes, `159` Edges):** [`data/knowledge_graph.json`](data/knowledge_graph.json) · [`graphs/atlas_knowledge_graph.dot`](graphs/atlas_knowledge_graph.dot) · [`graphs/atlas_knowledge_graph.graphml`](graphs/atlas_knowledge_graph.graphml)
- **Interactive Zero-CDN WCAG 2.2 AA Observatory:** [`site/index.html`](site/index.html)
- **Verified Exact Python Solvers (`17` scripts) & JSON Receipts (`15` reports + `eprime_252_certs.json`):** [`solvers/`](solvers/) · [`results/`](results/)
- **Compiled AMS-LaTeX Monograph & Frozen Release Artifacts:** [`paper/main.tex`](paper/main.tex) · [`paper/main.pdf`](paper/main.pdf) · [`dist/Donahue_2026_pauli_contextuality_atlas.pdf`](dist/Donahue_2026_pauli_contextuality_atlas.pdf) · [`dist/arxiv_submission.tar.gz`](dist/arxiv_submission.tar.gz)
- **Honest Claims & Limitations:** [`CLAIMS.md`](CLAIMS.md) · [`LIMITATIONS.md`](LIMITATIONS.md) · [`CHECKSUMS.sha256`](CHECKSUMS.sha256)

## Quick Reproducibility

```bash
python3 solvers/verify_atlas_integrity.py
python3 solvers/attack_q7plus_960_spreads_splits.py
python3 solvers/attack_nonad_19orbit_kramers28.py
python3 solvers/attack_5q_ladder_and_hypergrams.py
python3 solvers/prove_twospread_and_6q_hexagons.py
python3 solvers/prove_highdim_mod32_lp_bounds.py
python3 solvers/prove_n5_exact_finite_and_spectral_obstructions.py
python3 solvers/prove_prb11_triad_and_prb04_bridges.py
python3 solvers/prove_v4_infinite_doily_skew_cubic_steane.py
python3 solvers/prove_v5_five_front_breakthroughs.py
python3 solvers/test_quartic_moment_hoggar.py
python3 solvers/verify_frembs_frame_functions.py
python3 solvers/verify_eprime_18240_exact.py
python3 solvers/prove_point_deletion_tower.py
python3 solvers/audit_wordson_savith_mahibha.py

cd lean
lake build
lake env lean VerifyAxioms.lean
lake env leanchecker --fresh Solution
```

## License

Code, Lean 4 formalizations, JSON registries, and web observatory: **Apache-2.0** ([`LICENSE`](LICENSE)).  
Monograph and documentation prose: **CC-BY-4.0** ([`LICENSE-DOCS`](LICENSE-DOCS)).
