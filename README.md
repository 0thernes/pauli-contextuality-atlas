# Pauli Contextuality Atlas (`pauli-contextuality-atlas`)

**Author:** Alexander Stephen Donahue (`Alexander S. Donahue`), Independent Researcher, Spokane, WA, USA  
**ORCID:** [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648) · **Contact:** `0_0@0thernes.art` · **Portfolio:** [`github.com/0thernes`](https://github.com/0thernes)  
**Version:** `2.0.0` · **Lean 4.35.0 (`zero-Mathlib`, `18` Theorems, `leanchecker` PASS)** · **Tectonic AMS-LaTeX PDF (`0` warnings)**

---

## Flagship Machine-Checked Breakthroughs (`v2.0.0` — 18 Exported Lean 4 Theorems)

All **18 exported theorems** in [`lean/Solution.lean`](lean/Solution.lean) compile cleanly with **zero Mathlib**, **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, **zero custom axioms**, and pass both **`VerifyAxioms.lean`** (strictly within `[propext, Classical.choice, Quot.sound]`) and independent **`leanchecker Solution`** (exit `0`).

### New Breakthroughs in `v2.0.0` (Theorems 10–18)

1. **Proof of Metod Saniga's Unpublished Two-Spread Conjecture (All $N \ge 2$) & Doily–Spread Parity Duality** ([`TwoSpreadConjecture.lean`](lean/PauliContextualityAtlas/TwoSpreadConjecture.lean), Theorems 10–11)
   - Explicit rank-10 $\mathbb{F}_2$ coboundary pivot inverse on $GQ(2,2)$ proving that **EVERY two-spread $T_k = D \setminus S_k$ ($15$ points, $10$ lines, Petersen line graph) of EVERY $N$-qubit linear or quadratic doily for ALL $N \ge 2$ has exact contextuality degree `1`**.
   - Proves $\bigoplus_{\ell \in D} s(\ell) \oplus \bigoplus_{\ell \in S_k} s(\ell) = 1$: odd-$n^-$ linear doilies have strictly even-negative spreads (`0, 2, 4`), whereas even-$n^-$ quadratic doilies (`4, 6, 8, 10, 12`) have strictly odd-negative spreads (`1, 3, 5`).
2. **Exact Degree Zero on Six-Qubit Polar-Disjoint $PG(5,2)$ Double-Hexagons (`PRB-06`)** ([`HexagonDoubleLiftZero.lean`](lean/PauliContextualityAtlas/HexagonDoubleLiftZero.lean), Theorem 12, strictly **`[propext, Quot.sound]`**)
   - Matrix-verified classical split Cayley hexagon $H(2) \subset W(5,2)$ (`63` points, `63` planar lines, `24` negative lines, $\mathbb{F}_2$ rank `49/63`) has **exact degree `0`** (witness `0xa0c8e669999ee`), forcing **exact degree `0`** across ALL `23,814` solid-dot-dot lines + `126` hexagon lines + `3,969` solid-solid-dot connecting lines = **`27,909` lines** in $W(11,2)$.
3. **Exact Analytical Closure of `GAP-08` ($2+2$ Separable Ceiling $2\sqrt{2}$)** ([`OvoidSeparableCeiling.lean`](lean/PauliContextualityAtlas/OvoidSeparableCeiling.lean), Theorem 13)
   - Proves $\mathrm{Tr}(M_B)=0$, $\mathrm{Tr}(M_B^2)=12\|a\|^4$, exact 3-term polynomial sum-of-squares positivity $p(\pm 2\sqrt{2}(R^2+r^2)) \ge 0$ with all-positive discriminant $4A_s C_s - B_s^2 = 2048 R^5 r^5(8R^6+7R^5r+8R^4r^2+26R^3r^3+8R^2r^4+7Rr^5+8r^6) \ge 0$, strict positivity for all $|\lambda| > 2\sqrt{2}\|a\|^2$, AND exact $\mathbb{Z}[\sqrt{2}]$ sharpness witness $\langle \tilde{a}\otimes\tilde{b}|H_O|\tilde{a}\otimes\tilde{b}\rangle = 128\sqrt{2}$.
4. **Exact Multi-Qubit Point-Deletion Tower ($N = 2\text{--}5$)** ([`PointDeletionTower.lean`](lean/PauliContextualityAtlas/PointDeletionTower.lean), Theorems 14–15; Theorem 15 strictly **`[propext, Quot.sound]`**)
   - Extends the $W(5,2)$ orbit census to `61` orbits ($n \le 93$, `30,473,920` classes) and refutes all `61 × 56 = 3,416` outer-point ellipsoid matrices (high-case $v_1 \ge 36 \implies 308 > 306$) to establish $d(Q^-(7,2)\setminus\{p\}) = 306$, cascading via Lean 4 double-counting transfers and explicit witnesses to:
     - $d(W(3,2)\setminus\{p\}) = 2$, $d(Q^-(5,2)\setminus\{p\}) = 8$, $d(Q^+(5,2)\setminus\{p\}) = 18$, $d(W(5,2)\setminus\{p\}) = 60$,
     - $d(Q^+(7,2)\setminus\{p\}) = 308$, $d(Q^-(7,2)\setminus\{p\}) = 306$, $d(W(7,2)\setminus\{p\}) = 1{,}554$, $d(Q^+(9,2)\setminus\{p\}) \in [6{,}930,\, 6{,}932]$.
5. **12 All-Time World-Record Lower Bounds ($N = 7\text{--}10$) & $N = 10\text{--}12$ Upper Bounds** ([`HighDimBoundsAndBridges.lean`](lean/PauliContextualityAtlas/HighDimBoundsAndBridges.lean), Theorem 16 + [`prove_highdim_mod32_lp_bounds.py`](solvers/prove_highdim_mod32_lp_bounds.py))
   - Zero-float `fractions.Fraction` + `math.isqrt` analytical-tail LP using universal $a_u \equiv a_0 \pmod 4$ & $\sum_u a_u = 0$ Walsh compression + mod-32 affine residues lifts **all 12 lower bounds strictly past pure Kramers floors** (`+41` to `+10,255`, culminating in $Q^+(21,2) \ge 172{,}066{,}802{,}805$).
   - Multiplicative trace product $\tau_7 \tau_3$ yields **$d(W(19,2)) \le 43{,}457{,}010{,}784$** — beating Wordson–Savith–Mahibha (`43,768,473,840`) by **`311,463,056` contexts** — alongside $d(W(21,2)) \le 708{,}102{,}473{,}824$ and $d(W(23,2)) \le 11{,}466{,}450{,}204{,}256$.
6. **Closure of Wordson–Savith–Mahibha Open Problem 7, `GAP-06`, `GAP-07`, & `PRB-10`** ([`HighDimBoundsAndBridges.lean`](lean/PauliContextualityAtlas/HighDimBoundsAndBridges.lean), Theorems 16–18)
   - 1-line exact integer closure of WSM Open Problem 7 from their own Cor. 3.10(iii) + Thm. 5.5 (plus constructive $Q^+(2N-1,2)$ real-phase bound $0.409\cdot 2^{-N/2}$), Lévay–Saniga's $(3,5)$ pentagon real solid (`GAP-06`), explicit $2k$-qubit disjoint doily stack of exact degree $3k$ (`GAP-07`), and hypergram nonlocal game / depolarizing visibility bridge (`PRB-10`).

### Retained `v1.0.0` Flagship Theorems (Theorems 1–9)

- **`PRB-03` CLOSED — $D_4$-Triality Preservation of $2+2$ Spread Splits on $Q^+(7,2)$** ([`SpreadSplitsTriality.lean`](lean/PauliContextualityAtlas/SpreadSplitsTriality.lean), strictly **`[propext]` only!**)
- **`PRB-01` Exact $D(45)$-Variable Elimination ($2^{255}\to 2^{210}$), $U$-Flip Conservation & One-Bit `IIIY` Flip (`1,365 → 1,358`)** ([`NonadComplementBound.lean`](lean/PauliContextualityAtlas/NonadComplementBound.lean) + [`KramersAndNonadCerts.lean`](lean/PauliContextualityAtlas/KramersAndNonadCerts.lean), witness strictly **`[propext]` only!**)
- **`GAP-02` Punctured $E'_{0,1,2}$ `3` Type-A vs `7` Type-B Kramers-28 Dichotomy** & **`PRB-02` Universal 5Q $Q^-(9,2)$ `120 × 120` Kramers–Hermitian Block Reduction** ([`KramersAndNonadCerts.lean`](lean/PauliContextualityAtlas/KramersAndNonadCerts.lean))
- **`BRG-01` General Hypergram $H^1$ Invariance & Fractional Parity-Circuit Packing Duality** ([`ParityCircuitDuality.lean`](lean/PauliContextualityAtlas/ParityCircuitDuality.lean))

---

## Complete Atlas & Dossier Architecture (`v2.0.0`)

- **120-Item, 10-Class Diagnostic Dossier:** [`data/atlas_10_class_findings.json`](data/atlas_10_class_findings.json) · [`docs/ATLAS_10_CLASS_DOSSIER.md`](docs/ATLAS_10_CLASS_DOSSIER.md) (`10×12` classes, `204` domain incidences, `77` multi-domain items, `50` primary refs, `12` audited email threads, `9` verified `0thernes` repos)
- **8 Escalation Towers, 11 Bridges & `53`-Row `N=2..12` Ladder:** [`data/towers_and_bridges.json`](data/towers_and_bridges.json) · [`docs/TOWERS_PATHWAYS_BRIDGES.md`](docs/TOWERS_PATHWAYS_BRIDGES.md)
- **Interconnected Knowledge Graph (`74` Nodes, `86` Edges):** [`data/knowledge_graph.json`](data/knowledge_graph.json) · [`graphs/atlas_knowledge_graph.dot`](graphs/atlas_knowledge_graph.dot) · [`graphs/atlas_knowledge_graph.graphml`](graphs/atlas_knowledge_graph.graphml)
- **Interactive Zero-CDN WCAG 2.2 AA Observatory:** [`site/index.html`](site/index.html)
- **Verified Exact Python Solvers (`9` scripts) & JSON Receipts (`8` reports):** [`solvers/`](solvers/) · [`results/`](results/)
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

cd lean
lake build
lake env lean VerifyAxioms.lean
lake env leanchecker --fresh Solution
```

## License

Code, Lean 4 formalizations, JSON registries, and web observatory: **Apache-2.0** ([`LICENSE`](LICENSE)).  
Monograph and documentation prose: **CC-BY-4.0** ([`LICENSE-DOCS`](LICENSE-DOCS)).
