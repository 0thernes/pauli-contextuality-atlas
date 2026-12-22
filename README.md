# Pauli Contextuality Atlas (`pauli-contextuality-atlas`)

**Author:** Alexander Stephen Donahue (`Alexander S. Donahue`), Independent Researcher, Spokane, WA, USA  
**ORCID:** [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648) · **Contact:** `0_0@0thernes.art` · **Portfolio:** [`github.com/0thernes`](https://github.com/0thernes)  
**Version:** `1.0.0` · **Lean 4.35.0 (`zero-Mathlib`, `leanchecker` PASS)** · **Tectonic AMS-LaTeX PDF**

---

## Flagship Machine-Checked Breakthroughs (`v1.0.0` — 9 Exported Lean 4 Theorems)

All nine theorems in [`lean/Solution.lean`](lean/Solution.lean) compile cleanly with **zero Mathlib**, **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, **zero `set_option maxRecDepth`**, and pass both **`VerifyAxioms.lean`** and independent **`leanchecker Solution`** (`3.55s`, exit `0`):

1. **`PRB-03` CLOSED — $D_4$-Triality Preservation of $2+2$ Spread Splits on $Q^+(7,2)$** ([`SpreadSplitsTriality.lean`](lean/PauliContextualityAtlas/SpreadSplitsTriality.lean), strictly **`[propext]` only!**)
   - Exhaustively proves inside Lean 4's kernel across all **`270 = 135 Latin + 135 Greek` solids** and all **`960 + 960 = 1,920` spreads** of $Q^+(7,2)$ that EVERY balanced $2+2$ spread-split pair obeys the **Exact Affine Conservation Law** $(\#\text{Doily}, \#\text{Hyperplane}, \#\text{Product}) = (2p, 9 - 3p, p)$ ($p \in \{0,1,2,3\}$) with **zero exceptions** in exact geometric ratios **`72 : 216 : 648 : 1,944 = 1 : 3 : 9 : 27`**, preserving the **Zero-Two Gap `[760, 192, 0, 8]`** identically across ovoids, Latin spreads, and Greek spreads (`8` universal zero-product spreads per family; `13` $B_4^+$-orbits `[192, 192, 96, 96, 96, 64, 64, 48, 48, 24, 24, 8, 8]` verified in Python) — proving a stark **Triality Dichotomy** against Theorem 23 ($d(Q^+\setminus S) = 210 \neq 252 = d(Q^+\setminus O)$)!
2. **`PRB-01` Exact $D(45)$-Variable Elimination, $U$-Flip Conservation & One-Bit `IIIY` Flip Theorem** ([`NonadComplementBound.lean`](lean/PauliContextualityAtlas/NonadComplementBound.lean) + [`KramersAndNonadCerts.lean`](lean/PauliContextualityAtlas/KramersAndNonadCerts.lean), witness strictly **`[propext]` only!**)
   - Proves universally $V(\mathcal{L}_{9Q}, f) + V(\mathcal{L}_{9Q}, \mathrm{flip}_U(f)) = 2 V(L_{1,2}, f) + 3{,}150$ and eliminates all `45` $D(45)$-variables in closed form ($2^{255} \to 2^{210}$).
   - Proves that `cssSign4` (`1,365`) has $D(45)$ star-violation histogram `{7:9, 9:14, 13:21, 21:1}`, with a **unique overloaded star at `code 17 = decadPair 0 1 = IIIY`**; flipping **ONLY that single bit** (`cssSign4Flip17`) drops `483 → 476` and yields `(M=238, L_{1,2}=476, L_{3,0}=882) ⇒ 1,358`!
3. **`GAP-02` Punctured $E'_{0,1,2}$ `3` Type-A vs `7` Type-B Kramers-28 Dichotomy** ([`KramersAndNonadCerts.lean`](lean/PauliContextualityAtlas/KramersAndNonadCerts.lean))
   - Proves universally across **all $2^{63}$ section sign masks** that all `3` Type-A intact poles (`{17, 35, 50}`) of Theorem 28's $E'_{0,1,2}$ admit exact gauged $28\times 28$ Kramers–Hermitian block reduction (`B_00 = B_11`, `B_01 = -B_10`), while all `7` Type-B poles break $u \mapsto u \oplus P$ line closure.
4. **`PRB-02` Universal Five-Qubit $Q^-(9,2)$ `120 × 120` Kramers–Hermitian Block Reduction** ([`KramersAndNonadCerts.lean`](lean/PauliContextualityAtlas/KramersAndNonadCerts.lean))
   - Proves universally across **all $2^{255}$ section sign masks** that splitting $Q^-(9,2)$ (`495 = 255 + 240`) by $X_0$ yields exact zero-gauge $120 \times 120$ Kramers–Hermitian block symmetry (`Λ_σ(a⊕1, b⊕1) = Λ_σ(a, b)`, `Λ_σ(a⊕1, b) = -Λ_σ(a, b⊕1)`).
5. **`BRG-01` / `GAP-04,05` General Hypergram $H^1$ Invariance & Fractional Parity-Circuit Packing Duality** ([`ParityCircuitDuality.lean`](lean/PauliContextualityAtlas/ParityCircuitDuality.lean))
   - Machine-checked bridge linking Muller–Giorgetti hypergrams (`arXiv:2410.14463`), Abramsky–Raussendorf $H^1(-, \mathbb{Z}_2)$ cohomology, and fractional weighted $\mathbb{F}_2$ negative-parity-circuit lower-bound duality.

---

## Complete Atlas & Dossier Architecture

- **100-Item, 10-Class Diagnostic Dossier:** [`data/atlas_10_class_findings.json`](data/atlas_10_class_findings.json) · [`docs/ATLAS_10_CLASS_DOSSIER.md`](docs/ATLAS_10_CLASS_DOSSIER.md) (`10×10` classes, `161` domain incidences, `32` primary refs, `9` verified `0thernes` repos)
- **6 Escalation Towers, 8 Bridges & `31`-Row `N=2..8` Ladder:** [`data/towers_and_bridges.json`](data/towers_and_bridges.json) · [`docs/TOWERS_PATHWAYS_BRIDGES.md`](docs/TOWERS_PATHWAYS_BRIDGES.md)
- **Interconnected Knowledge Graph (`56` Nodes, `58` Edges):** [`data/knowledge_graph.json`](data/knowledge_graph.json) · [`graphs/atlas_knowledge_graph.dot`](graphs/atlas_knowledge_graph.dot) · [`graphs/atlas_knowledge_graph.graphml`](graphs/atlas_knowledge_graph.graphml)
- **Interactive Zero-CDN WCAG 2.2 AA Observatory:** [`site/index.html`](site/index.html)
- **Verified Exact Python Solvers & JSON Receipts:** [`solvers/`](solvers/) · [`results/`](results/)
- **Compiled AMS-LaTeX Monograph:** [`paper/main.tex`](paper/main.tex) · [`paper/main.pdf`](paper/main.pdf)
- **Honest Claims & Limitations:** [`CLAIMS.md`](CLAIMS.md) · [`LIMITATIONS.md`](LIMITATIONS.md)

## Quick Reproducibility

```bash
python solvers/verify_atlas_integrity.py
python solvers/attack_q7plus_960_spreads_splits.py
python solvers/attack_nonad_19orbit_kramers28.py
python solvers/attack_5q_ladder_and_hypergrams.py
python solvers/attack_nonad_1260_1358.py

cd lean
lake build
lake env lean VerifyAxioms.lean
lake env leanchecker Solution
```

## License

Code, Lean 4 formalizations, JSON registries, and web observatory: **Apache-2.0** ([`LICENSE`](LICENSE)).  
Monograph and documentation prose: **CC-BY-4.0** ([`LICENSE-DOCS`](LICENSE-DOCS)).
