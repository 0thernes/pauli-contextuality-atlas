# Pauli Contextuality Atlas (`pauli-contextuality-atlas`)

**Author:** Alexander Stephen Donahue (`Alexander S. Donahue`), Independent Researcher, Spokane, WA, USA  
**ORCID:** [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648) · **Contact:** `0_0@0thernes.art` · **Portfolio:** [`github.com/0thernes`](https://github.com/0thernes)  
**Version:** `4.0.0` · **Lean 4.35.0 (`zero-Mathlib`, `30` Theorems, `leanchecker` PASS)** · **Tectonic AMS-LaTeX PDF (`0` warnings)**

---

## Flagship Machine-Checked Breakthroughs (`v4.0.0` — 30 Exported Lean 4 Theorems)

All **30 exported theorems** in [`lean/Solution.lean`](lean/Solution.lean) compile cleanly with **zero Mathlib**, **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, **zero custom axioms**, and pass both **`VerifyAxioms.lean`** (strictly within `[propext, Classical.choice, Quot.sound]`, with Theorem 23 depending on **zero axioms `∅`**, Theorems 6, 9, 27, 30 strictly on **`[propext]`**, and 10 theorems completely free of `Classical.choice`!) and independent **`leanchecker --fresh Solution`** (exit `0`).

### New Breakthroughs in `v4.0.0` (Theorems 25–30)

1. **Infinite All-Even-$N$ Exponential Kramers Separation Theorem (`∀ m ≥ 4`, $N = 2m \ge 8 \to \infty$) & 30 World-Record Lower Bounds (`N = 5..21`)** ([`InfiniteEvenNKramersSeparation.lean`](lean/PauliContextualityAtlas/InfiniteEvenNKramersSeparation.lean), Theorem 25; [`prove_v4_infinite_doily_skew_cubic_steane.py`](solvers/prove_v4_infinite_doily_skew_cubic_steane.py))
   - **Proved UNIVERSALLY FOR EVERY EVEN $N = 2m \ge 8$ TO INFINITY (zero LP, zero floats, zero case splitting!):**
     - Mod-8 mode separation on odd $|a| < 2^m$ proves $2^{2m+4}(\sqrt{2^{2m}+1} + a - \sqrt{4j})^2 > 1$ for every $m \ge 1, j \ge 0$;
     - Discrete Markov guarantees $\ge 3 \cdot 2^{2m-4}$ good modes, yielding the **dimension-independent universal constant $E_S \ge \frac{3}{256}$**;
     - Combining with $K_{\mathrm{comp}} < \frac{21 q}{4 P_N}$ ($80 < 81$) and the exact Kramers cubic defect identity yields via **$97{,}409 > 86{,}016$**:
       $$\mathbf{d\bigl(Q^-(4m-1, 2)\bigr) \ge v_{\mathrm{Kramers}}(2m) + 2^{3m - 11}} \qquad \forall m \ge 4!!$$
     - Combined with $N = 6$ (`+24`), the Kramers spectral lower bound is **STRICTLY NON-TIGHT FOR EVERY SINGLE EVEN $N \ge 6$ TO INFINITY**, with exponential separation $\Omega(2^{3N/2})$ on $Q^-(2N-1,2)$, $\Omega(4 \cdot 2^{3N/2})$ on $W(2N-1,2)$, and $\Omega(16 \cdot 2^{3N/2})$ on $Q^+(2N+1,2)$!
   - **12 New Concrete World-Record Lower Bounds at `N = 14, 16, 18, 20` (30 Total World Records `N = 5..21`) + First Two-Sided 14-Qubit Bracket:**
     - `N = 14`: $Q^-(27,2) \ge 738{,}737{,}573{,}798{,}353$ (`+1,173`), **$W(27,2) \in [2{,}955{,}491{,}494{,}881{,}177,\; 2{,}964{,}401{,}629{,}465{,}856]$** (`+4,693` LB + $\tau_7^2$ UB!), $Q^+(29,2) \ge 11{,}823{,}048{,}444{,}972{,}718$ (`+18,774`);
     - `N = 16`: $Q^-(31,2) \ge 190{,}643{,}690{,}853{,}865{,}933$ (`+9,387`), $W(31,2) \ge 762{,}609{,}673{,}448{,}581{,}086$ (`+37,550`), $Q^+(33,2) \ge 3{,}050{,}508{,}514{,}925{,}961{,}227$ (`+150,203`);
     - `N = 18`: up to $Q^+(37,2) \ge 783{,}991{,}126{,}709{,}439{,}474{,}419$ (`+1,201,571`);
     - `N = 20`: up to $Q^+(41,2) \ge 201{,}094{,}394{,}292{,}209{,}208{,}001{,}050$ (`+9,612,522`).
2. **`PRB-08` COMPLETELY CLOSED FOR ALL $N \ge 2$ — Universal Doily Cohomology Palindrome & Linear Odd-Parity Theorem** ([`DoilyCompleteSpectrumAllN.lean`](lean/PauliContextualityAtlas/DoilyCompleteSpectrumAllN.lean), Theorems 26–27)
   - **Universal Cohomology Palindrome (`∀ N ≥ 2`, linear & quadratic):** Exact weight enumerator over all $2^{10} = 1{,}024$ valid `IsDoilySign` vectors: `[(3,20),(4,60),(5,72),(6,120),(7,240),(8,240),(9,120),(10,72),(11,60),(12,20)]` $\implies$ **$n^- \in \{0, 1, 2, 13, 14, 15\}$ are impossible for EVERY $N$-qubit doily!**
   - **Universal All-$N$ Linear Doily Odd-Parity Theorem (`∀ N ≥ 2` to infinity!):** Kernel-proves across ALL `256` single-qubit linear projections $\pi : \mathbb{F}_2^4 \to \mathbb{F}_2^2$ the exact identity $\Phi(\pi) \equiv 2(\Omega(\pi)_2 \oplus \Omega(\pi)_4) \pmod 4$, proving by induction on arbitrary qubit count $N$ that **EVERY linear doily in EVERY $N \ge 2$ has STRICTLY ODD $n^- \in \{3, 5, 7, 9, 11\}$**!
   - **Complete Realization Closure (`[propext]` only, Theorem 27):** Explicit kernel-verified Pauli doilies realizing ALL `5` linear odd values `{3, 5, 7, 9, 11}` at $N = 4$ (hence all $N \ge 4$) and ALL `10` quadratic values `{3, 4, 5, 6, 7, 8, 9, 10, 11, 12}` at $N = 5$ (hence all $N \ge 5$)!
3. **`PRB-06` COMPLETELY CLOSED — Classical vs. Skew Split Cayley Hexagon Dichotomy (`0` vs `24`) & 6Q `35,847`-Line Triple-Pairing Collapse** ([`SkewHexagonDichotomyAnd6Q.lean`](lean/PauliContextualityAtlas/SkewHexagonDichotomyAnd6Q.lean), Theorem 28)
   - Kernel-verifies Coolsaet's exact skew hexagon $H_{\mathrm{skew}}(2) \subset W(5,2)$ (`63` lines, `15` planar + `48` non-planar, `20` neg) and proves **$d(H_{\mathrm{skew}}(2)) = 0$** (`0x9147c8965d283bc6`).
   - Proves the sharp $W(5,2)$ complement dichotomy: **$d(W(5,2) \setminus H_{\mathrm{class}}(2)) = 0$** (`252` lines, witness `0x8002040e10325400` violates `63/63` lines of $H_{\mathrm{class}}(2)$) vs. **EXACT $d(W(5,2) \setminus H_{\mathrm{skew}}(2)) = 24$** (certified by **`24` pairwise line-disjoint Mermin grids** + witness `0x240c000a440050c8`!).
   - Proves ALL THREE 6-qubit $W(11,2)$ pairings (`classical × classical`, `classical × skew`, `skew × skew`) achieve **EXACT degree `0`** across ALL **`35,847` commuting lines** (`126` hex + `3,969` connecting + `23,814` SDD + `7,938` commuting $H_L \times H_R$ DDD)!
4. **`PRB-12` & `PRB-04` Massive Lifts — Universal $\mathrm{Tr}(A B^2)$ Kramers & Tangent-Cubic Complement Theorem** ([`CubicKramersComplementAndSteane.lean`](lean/PauliContextualityAtlas/CubicKramersComplementAndSteane.lean), Theorem 29)
   - Proves the universal tangent-cubic algebraic identity $(y - r)^2 (y + (k - 1)r) \ge 0$ (`k = 7 ⇒ 210 r³`, `k = 15 ⇒ 2,730 r³`) and pure-Kramers $\mathrm{Tr}(A B^2)$ lower bounds on $W(2N-1,2) \setminus Q^-(2N-1,2)$ for $N = 3..9$ (`54 .. 1,962,019,855`).
   - Exact rational tangent-cubic certificates lift **$d(W(7,2) \setminus Q^-(7,2))$ from `857` to $\ge 1{,}184$ (`+327`, closing `[1,184, 1,260]`!)**, **$d(Q^+(9,2) \setminus Q(8,2))$ from `3,673` to $\ge 5{,}075$ (`+1,402` via 56-fold bridge, closing `[5,075, 5,400]`!)**, and **$d(W(9,2) \setminus Q^-(9,2)) \ge 22{,}298$**, alongside exact **$d(Q^+(7,2) \setminus Q(6,2)) = 252$** and **$d(W(5,2) \setminus Q^+(5,2)) = 42$**.
5. **`BRG-07` & `GAP-06` COMPLETELY CLOSED — Lévay–Saniga `(4,7)` Heptagon `[[7,1,3]]` Steane Real-Solid `3+4` Bridge (`[propext]` only)** ([`CubicKramersComplementAndSteane.lean`](lean/PauliContextualityAtlas/CubicKramersComplementAndSteane.lean), Theorem 30)
   - Kernel-verifies all `63` nontrivial Steane stabilizer points in $W(13,2)$, all `651` commuting lines, exact `d = 0` via the closed-form stabilizer valuation $f(x, z) = \lfloor\mathrm{popc}(x \wedge z)/2\rfloor \bmod 2$, and ALL `35/35` `(3+4)` bipartitions ($q_L = q_R$ identically, splitting into `28` non-Fano bijections onto $W(5,2)$ + `7` Fano collapses onto $W(3,2)$).

### Retained `v1.0.0`–`v3.0.0` Flagship Theorems (Theorems 1–24)

- **Theorems 19–24 (`v3.0.0`):** Dual-proved `N = 5` (`6,512 / 28,839 / 121,124`) & `N = 12` (`2.838T / 11.362T / 45.464T`) world records, `Q^-(9,2)` degree-4 minimal polynomial (`7,000` conditional floor) & `N = 6` non-heredity spectral phase transition (`133,668 > 131,700` & `562,431 > 553,140`), `PRB-04` Triple Infinite $Q^+(2N-1,2)$ No-Go Theorem, `56`-fold parabolic bridge & bipartite $W(7,2) \setminus Q^\pm$ elimination, `PRB-11` regular `GF(2^{10})` `165`-spread `528/528` Kramers-breaking (`∅` axioms!), and `4`-orbit Fano / `30`-coset finite-spectrum reduction.
- **Theorems 10–18 (`v2.0.0`):** Metod Saniga's Two-Spread Conjecture (`d = 1` for ALL `N ≥ 2` linear & quadratic doilies) & Doily–Spread Parity Duality; `PRB-06` 6Q double-hexagon `d = 0`; `GAP-08` analytical 3-term SOS `2√2` separable ceiling; Point-Deletion Tower (`2, 8, 18, 60, 306, 1,554, [6,930, 6,932]`); `N = 7..10` world-record lower bounds & `W(19,2) ≤ 43,457,010,784` (`-311.5M` vs WSM); WSM Open Problem 7, `GAP-06`, `GAP-07`, and `PRB-10`.
- **Theorems 1–9 (`v1.0.0`):** `PRB-03` $D_4$-triality `960 + 960` spread taxonomy (`[propext]` only); `PRB-01` `D(45)`-variable elimination & one-bit `IIIY` flip (`1,365 → 1,358`, `[propext]` only); `GAP-02` Kramers-28 dichotomy & `PRB-02` universal 5Q Kramers-120 halving; `BRG-01` hypergram $H^1$ invariance & fractional parity-circuit packing duality.

---

## Complete Atlas & Dossier Architecture (`v4.0.0`)

- **120-Item, 10-Class Diagnostic Dossier:** [`data/atlas_10_class_findings.json`](data/atlas_10_class_findings.json) · [`docs/ATLAS_10_CLASS_DOSSIER.md`](docs/ATLAS_10_CLASS_DOSSIER.md) (`10×12` classes, `204` domain incidences, `77` multi-domain items, `50` primary refs, `12` audited email threads, `9` verified `0thernes` repos)
- **8 Escalation Towers, 17 Bridges & `82`-Row `N=2..21` Ladder:** [`data/towers_and_bridges.json`](data/towers_and_bridges.json) · [`docs/TOWERS_PATHWAYS_BRIDGES.md`](docs/TOWERS_PATHWAYS_BRIDGES.md)
- **Interconnected Knowledge Graph (`92` Nodes, `122` Edges):** [`data/knowledge_graph.json`](data/knowledge_graph.json) · [`graphs/atlas_knowledge_graph.dot`](graphs/atlas_knowledge_graph.dot) · [`graphs/atlas_knowledge_graph.graphml`](graphs/atlas_knowledge_graph.graphml)
- **Interactive Zero-CDN WCAG 2.2 AA Observatory:** [`site/index.html`](site/index.html)
- **Verified Exact Python Solvers (`12` scripts) & JSON Receipts (`11` reports):** [`solvers/`](solvers/) · [`results/`](results/)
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
