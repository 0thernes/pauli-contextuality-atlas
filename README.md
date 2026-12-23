# Pauli Contextuality Atlas (`pauli-contextuality-atlas`)

**Author:** Alexander Stephen Donahue (`Alexander S. Donahue`), Independent Researcher, Spokane, WA, USA  
**ORCID:** [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648) · **Contact:** `0_0@0thernes.art` · **Portfolio:** [`github.com/0thernes`](https://github.com/0thernes)  
**Version:** `3.0.0` · **Lean 4.35.0 (`zero-Mathlib`, `24` Theorems, `leanchecker` PASS)** · **Tectonic AMS-LaTeX PDF (`0` warnings)**

---

## Flagship Machine-Checked Breakthroughs (`v3.0.0` — 24 Exported Lean 4 Theorems)

All **24 exported theorems** in [`lean/Solution.lean`](lean/Solution.lean) compile cleanly with **zero Mathlib**, **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, **zero custom axioms**, and pass both **`VerifyAxioms.lean`** (strictly within `[propext, Classical.choice, Quot.sound]`, with Theorem 23 depending on **zero axioms `∅`** and 8 theorems completely free of `Classical.choice`!) and independent **`leanchecker --fresh Solution`** (exit `0`).

### New Breakthroughs in `v3.0.0` (Theorems 19–24)

1. **`PRB-02` Shattered at `N = 5` & `N = 12` — 18 All-Time World-Record Lower Bounds + All-Even-$N$ Mod-8 Obstruction** ([`FiveQubitAndEvenNBounds.lean`](lean/PauliContextualityAtlas/FiveQubitAndEvenNBounds.lean), Theorem 19; [`SanigaDeletionTriadAndFanoCert.lean`](lean/PauliContextualityAtlas/SanigaDeletionTriadAndFanoCert.lean), Theorem 24; [`prove_highdim_mod32_lp_bounds.py`](solvers/prove_highdim_mod32_lp_bounds.py) & [`prove_n5_exact_finite_and_spectral_obstructions.py`](solvers/prove_n5_exact_finite_and_spectral_obstructions.py))
   - **ALL THREE five/six-qubit world-record lower bounds broken by TWO independent zero-float proofs** (Mod-32 + mod-4 shared-slope LP AND exhaustive finite-spectrum enumeration over ALL `128 × 256^5 = 1.4 × 10^{14}` valuations via `4` Fano orbits × `30` XOR-invariant coset vectors → `135,623` unique `k`-vectors, Theorem 24):
     - **$d(Q^-(9,2)) \ge 6{,}512$** (`+2` over prior `6,510`, `+11` over Kramers `6,501`)
     - **$d(W(9,2)) \ge 28{,}839$** (`+9` over prior `28,830`, `+48` over Kramers `28,791`)
     - **$d(Q^+(11,2)) \ge 121{,}124$** (`+38` over prior `121,086`, `+201` over Kramers `120,923`)
   - **Three massive `N = 12` world-record lower bounds** (creating the first two-sided 12-qubit bracket on $W(23,2)$):
     - **$d(Q^-(23,2)) \ge 2{,}838{,}356{,}828{,}440$** (`+4,559` over Kramers)
     - **$d(W(23,2)) \in [11{,}361{,}750{,}940{,}823,\; 11{,}466{,}450{,}204{,}256]$** (`+18,249` over Kramers)
     - **$d(Q^+(25,2)) \ge 45{,}463{,}655{,}083{,}675$** (`+73,023` over Kramers)
   - **All-Even-$N$ Mod-8 Obstruction & Mod-32 Zero-Shift Walsh Congruence:** Proved in Lean 4 that for EVERY even $N = 2m \ge 6$, odd $a$, and $4 \mid k$, $(2^m + a)^2 \equiv 1 \pmod 8 \implies |(2^m + a)^2 - k| \ge 1$ (and $\ge 3$ when $k \equiv 4 \pmod 8$), explaining the exponential `~8×` gain growth (`+24 → +93 → +638 → +4,559`) and contrasting with odd $N = 11$.
2. **Exact `Q^-(9,2)` Degree-4 Minimal Polynomial (`7,000` Floor) & Six-Qubit Non-Heredity Spectral Phase Transition** ([`FiveQubitAndEvenNBounds.lean`](lean/PauliContextualityAtlas/FiveQubitAndEvenNBounds.lean), Theorem 20; [`prove_n5_exact_finite_and_spectral_obstructions.py`](solvers/prove_n5_exact_finite_and_spectral_obstructions.py))
   - **Universal Cubic Trace Law:** For EVERY valuation $\sigma$ of any $Q(8,2) \cong W(7,2)$ section of $Q^-(9,2)$, $\mathrm{Tr}(M_\sigma^2) = 28{,}560$ and $\mathrm{Tr}(M_\sigma^3) = 288\,(5{,}355 - 2\,n_{\mathrm{sec}}(\sigma))$.
   - **Exact Integer Degree-4 Minimal Polynomial:** On a `1,575`-optimal section, $(M_\sigma + 3I)(M_\sigma - 21I)(M_\sigma^2 - 18 M_\sigma - 303 I) = 0$ identically, with exact spectrum $\{(9 - 8\sqrt{6})^{28}, (-3)^{182}, 21^2, (9 + 8\sqrt{6})^{28}\}$, forcing **$V(Q^-(9,2)) \ge \lceil 8{,}175 - 480\sqrt{6}\rceil = 7{,}000$**!
   - **Six-Qubit Non-Heredity Phase Transition (`N = 6`):** Rigorous Cholesky-certified Frobenius bounds prove that fixing $Q(10,2)$ at `31,479` forces **$V(Q^-(11,2)) \ge 133{,}668 > 131{,}700$** (`f_3 \times f_3`), and fixing $Q^+(11,2)$ at `132,391` forces **$V(W(11,2)) \ge 562{,}431 > 553{,}140$** (`f_3 \times f_3`)!
3. **`PRB-04` Triple Infinite No-Go Theorem on $Q^+(2N-1,2)$ (All $N$)** ([`HyperbolicNoGoAndParabolicBridge.lean`](lean/PauliContextualityAtlas/HyperbolicNoGoAndParabolicBridge.lean), Theorem 21)
   - Pure zero-Mathlib Lean 4 proofs of all three infinite obstructions: (A) **NO ovoids for ALL $N \ge 5$** via elementary $\mathbb{F}_2$-linear independence of pairwise anticommuting lists ($|S| \le 2N + 1 < 2^{N-1} + 1$); (B) **NO line-spreads for ALL odd $N$** ($|Q^+(4k+1,2)| \equiv 2 \pmod 3$); (C) **NO generator-spreads for ALL odd $N \ge 3$** (opposite-family bound $\le 2 < 2^{2k} + 1$).
4. **Exact `56`-Fold Parabolic Deletion Bridge & Bipartite $W(7,2) \setminus Q^\pm$ Elimination (`PRB-04` / `PRB-12`)** ([`HyperbolicNoGoAndParabolicBridge.lean`](lean/PauliContextualityAtlas/HyperbolicNoGoAndParabolicBridge.lean), Theorem 22; [`prove_prb11_triad_and_prb04_bridges.py`](solvers/prove_prb11_triad_and_prb04_bridges.py))
   - Kernel-verified on all `5,355` lines of $W(7,2)$: $W(7,2) \setminus Q^-(7,2)$ (`4,284 = 119 × 36` lines) and $W(7,2) \setminus Q^+(7,2)$ (`3,780 = 135 × 28` lines) are 100% `(1 inside, 2 outside)`-type, giving closed-form variable elimination and exact cover bounds `[857, 1,260]` and `[1,050, 1,100]`.
   - $Q^+(9,2) \setminus Q(8,2)$ (`18,360` lines) is uniformly `56`-covered by `240` copies of $W(7,2) \setminus Q^-(7,2)$ (`240 · 1,260 / 56 = 5,400` exact!), plus complete structural anatomy of the `Q^+(9,2) \ {p}` `6,932` witness (`256 × 1,575`, `128 × 1,554`, `112 × 1,556`, cone weight `43`, `V(Q^+(7,2)) = 787`, parabolic hyperplane weights `{19:56, 21:64}`).
5. **`PRB-11` Metod Saniga's Dec 18–20 $Q^-(9,2)$ Deletion Triad & Regular `GF(2^{10})` `165`-Spread Theorem** ([`SanigaDeletionTriadAndFanoCert.lean`](lean/PauliContextualityAtlas/SanigaDeletionTriadAndFanoCert.lean), Theorem 23; [`FiveQubitAndEvenNBounds.lean`](lean/PauliContextualityAtlas/FiveQubitAndEvenNBounds.lean), Theorem 19; [`prove_prb11_triad_and_prb04_bridges.py`](solvers/prove_prb11_triad_and_prb04_bridges.py))
   - Reconstructs Metod's exact `7,087` whiteboard point-order partition, unique violated `*a-g-a` line `(166, 273, 368)`, and an explicit 5-line all-violated quadratic doily spread (`7,082`); proves in Lean 4's kernel that **ALL `528/528` off-quadric poles split the regular `GF(2^{10})` `165`-line spread $S_{165}$ into `(45 section, 120 outside)` with `0/120` Kramers-120 invariance**; and raises all three deletion lower bounds via $d(Q^-(9,2)) \ge 6{,}512$ to **`[6,511, 7,086]`**, **`[6,507, 7,082]`**, and **`[6,347, 6,922]`** (regular $S_{165}$: `[6,347, 7,004]`).

### Retained `v1.0.0` & `v2.0.0` Flagship Theorems (Theorems 1–18)

- **Theorems 10–18 (`v2.0.0`):** Metod Saniga's Two-Spread Conjecture (`d = 1` for ALL `N ≥ 2` linear & quadratic doilies) & Doily–Spread Parity Duality; `PRB-06` 6Q double-hexagon exact `d = 0` (`23,814` / `27,909` lines); `GAP-08` analytical 3-term SOS `2√2` separable ceiling; Point-Deletion Tower (`2, 8, 18, 60, 306, 1,554, [6,930, 6,932]`); `N = 7..10` world-record lower bounds & `W(19,2) ≤ 43,457,010,784` (`-311.5M` vs WSM); WSM Open Problem 7, `GAP-06`, `GAP-07`, and `PRB-10`.
- **Theorems 1–9 (`v1.0.0`):** `PRB-03` $D_4$-triality `960 + 960` spread taxonomy (`[propext]` only); `PRB-01` `D(45)`-variable elimination & one-bit `IIIY` flip (`1,365 → 1,358`, `[propext]` only); `GAP-02` Kramers-28 dichotomy & `PRB-02` universal 5Q Kramers-120 halving; `BRG-01` hypergram $H^1$ invariance & fractional parity-circuit packing duality.

---

## Complete Atlas & Dossier Architecture (`v3.0.0`)

- **120-Item, 10-Class Diagnostic Dossier:** [`data/atlas_10_class_findings.json`](data/atlas_10_class_findings.json) · [`docs/ATLAS_10_CLASS_DOSSIER.md`](docs/ATLAS_10_CLASS_DOSSIER.md) (`10×12` classes, `204` domain incidences, `77` multi-domain items, `50` primary refs, `12` audited email threads, `9` verified `0thernes` repos)
- **8 Escalation Towers, 14 Bridges & `61`-Row `N=2..13` Ladder:** [`data/towers_and_bridges.json`](data/towers_and_bridges.json) · [`docs/TOWERS_PATHWAYS_BRIDGES.md`](docs/TOWERS_PATHWAYS_BRIDGES.md)
- **Interconnected Knowledge Graph (`83` Nodes, `104` Edges):** [`data/knowledge_graph.json`](data/knowledge_graph.json) · [`graphs/atlas_knowledge_graph.dot`](graphs/atlas_knowledge_graph.dot) · [`graphs/atlas_knowledge_graph.graphml`](graphs/atlas_knowledge_graph.graphml)
- **Interactive Zero-CDN WCAG 2.2 AA Observatory:** [`site/index.html`](site/index.html)
- **Verified Exact Python Solvers (`11` scripts) & JSON Receipts (`10` reports):** [`solvers/`](solvers/) · [`results/`](results/)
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
python3 solvers/prove_point_deletion_tower.py
python3 solvers/audit_wordson_savith_mahibha.py
python3 solvers/prove_n5_exact_finite_and_spectral_obstructions.py
python3 solvers/prove_prb11_triad_and_prb04_bridges.py

cd lean
lake build
lake env lean VerifyAxioms.lean
lake env leanchecker --fresh Solution
```

## License

Code, Lean 4 formalizations, JSON registries, and web observatory: **Apache-2.0** ([`LICENSE`](LICENSE)).  
Monograph and documentation prose: **CC-BY-4.0** ([`LICENSE-DOCS`](LICENSE-DOCS)).
