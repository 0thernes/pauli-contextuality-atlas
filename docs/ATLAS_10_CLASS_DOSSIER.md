# Pauli Contextuality Atlas — Complete 100-Item, 10-Class Dossier

**Author:** Alexander Stephen Donahue (`Alexander S. Donahue`), Independent Researcher, Spokane, WA, USA (`ORCID: 0009-0006-8168-9648`)
**Machine-Readable Source:** [`data/atlas_10_class_findings.json`](../data/atlas_10_class_findings.json)
**Taxonomy Standard:** 10 distinct classes (`bug`, `error`, `issue`, `problem`, `concern`, `dilemma`, `conflict`, `gap`, `hole`, `blindspot`) × 10 rigorously grounded findings = **100 findings**, indexed across **7 mathematical/engineering domains** and **6 origin lineages**.

> **Honest Scope Notice (`ISS-01` / `MAIL-10`):** Every finding below is grounded in audited local repositories, published/preprint literature (`LIT-01`–`LIT-32`), verified correspondence through Dec 15, 2026 (`MAIL-01`–`MAIL-09`), and all `v1.0.0` executable Python solvers & Lean 4.35.0 + `leanchecker` proofs. Post-Dec 15 email traffic (`MAIL-10`) remains explicitly marked `UNAUDITED_PENDING_GMAIL_SANDBOX` because the sandboxed `gmail` CLI requires `run_command` in a workspace-bound session (`ISS-01`).

---

## 1. Executive Matrices & Overlap Topology

### 1.1 Exact 10-Class × 7-Domain Overlap Matrix (161 Domain-Tag Incidences across 100 Findings)

| Finding Class | `DOM-SYMP` | `DOM-SPEC` | `DOM-COHO` | `DOM-SAT` | `DOM-QEC` | `DOM-LEAN` | `DOM-PHYS` | Row Tags | Multi-Domain Items |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **1. `bug`** (`BUG-01..10`) | 1 | 0 | 0 | 1 | 1 | 6 | 3 | 12 | 2 |
| **2. `error`** (`ERR-01..10`) | 4 | 3 | 0 | 0 | 2 | 3 | 1 | 13 | 3 |
| **3. `issue`** (`ISS-01..10`) | 2 | 1 | 0 | 3 | 0 | 6 | 1 | 13 | 3 |
| **4. `problem`** (`PRB-01..10`) | 6 | 4 | 4 | 3 | 2 | 0 | 1 | 20 | 8 |
| **5. `concern`** (`CON-01..10`) | 1 | 3 | 0 | 4 | 0 | 5 | 2 | 15 | 5 |
| **6. `dilemma`** (`DIL-01..10`) | 4 | 0 | 2 | 3 | 0 | 6 | 2 | 17 | 7 |
| **7. `conflict`** (`CNF-01..10`) | 5 | 5 | 0 | 2 | 2 | 1 | 1 | 16 | 6 |
| **8. `gap`** (`GAP-01..10`) | 4 | 0 | 2 | 3 | 2 | 8 | 1 | 20 | 10 |
| **9. `hole`** (`HOL-01..10`) | 1 | 1 | 1 | 5 | 0 | 6 | 1 | 15 | 5 |
| **10. `blindspot`** (`BLD-01..10`) | 7 | 4 | 4 | 2 | 1 | 1 | 1 | 20 | 8 |
| **Column Totals** | **35** | **21** | **13** | **26** | **10** | **42** | **14** | **161** | **57** |

### 1.2 Severity Distribution (Exact across 100 Findings)

| Severity | Count | Key Highlights |
|---|---:|---|
| **Critical** | **11** | `ISS-01` (env block), `PRB-01` (`L_9Q(O)` nonad), `PRB-02` (5Q/6Q ladder), `PRB-07` (CNC $\Lambda$-polytopes), `HOL-04` (`native_decide`), `BLD-01..04,06,10` |
| **High** | **37** | Triality split (`CNF-02`), $+64$ quasi-quadric rupture (`CNF-03`), `css_sign` 1,365 barrier (`CNF-04`), `PG(7,2)` 4.75M no-go (`CNF-05`), `PRB-03..06,09`, `GAP-01,02,04..06,10`, `HOL-01..03,05,06` |
| **Medium** | **40** | Live doc bugs (`BUG-01,02`), SWH/Zenodo/coauthor ops (`ISS-02..08`), methodological dilemmas (`DIL-01..05,07`), noise/entanglement caveats (`ERR-05`, `CNF-08`, `CON-08`) |
| **Low** | **12** | `BUG-03`, historical arithmetic/scope notes (`ERR-02,07,08`), Git size / Eshkol CI ops (`ISS-09,10`), publishing policies (`DIL-06,08..10`), explicit 2k-qubit doily coordinates (`GAP-07`) |

### 1.3 Cross-Class Causality Map

```mermaid
flowchart LR
    BLD["Blindspots (BLD-01..10)<br/>Structural & Cross-Domain Silos"] --> CNF["Conflicts (CNF-01..10)<br/>Broken Intuitions & Chasms"]
    BLD --> GAP["Gaps (GAP-01..10)<br/>Unbridged Formal & Theory Links"]
    GAP --> PRB["Open Problems (PRB-01..10)<br/>Frontier Targets"]
    HOL["Holes (HOL-01..10)<br/>Soundness & TCB Vulnerabilities"] --> CON["Concerns (CON-01..10)<br/>Trust, Scaling & Prior-Art Risks"]
    CON --> DIL["Dilemmas (DIL-01..10)<br/>Architecture & Strategy Tradeoffs"]
    BUG["Bugs & Errors (BUG/ERR 01..10)<br/>Caught Code, Math & Doc Flaws"] --> ISS["Issues (ISS-01..10)<br/>Active Operational Blockers"]
    PRB --> SOL["Active Solvers & Lean 4 Bridges<br/>(solvers/ + lean/)"]
    GAP --> SOL
```

---

## 2. Class 1 — Bugs (`BUG-01` to `BUG-10`)

| ID | Sev | Status | Domains | Origins | Title & Grounded Summary | Action Pathway |
|---|---|---|---|---|---|---|
| `BUG-01` | Medium | `open_local_fix_ready` | `DOM-LEAN` | `ORG-0THERNES` | **Stale v3.8.0 claims in `pauli-contextuality-lab/LIMITATIONS.md` (lines 16, 29).** Still states `Theorems 23–28`, `35` targets, and calls Theorem 25 brackets open despite `v3.9.0` Theorems 29–30 (`37` targets). | Patch in `v3.9.1` + add `LIMITATIONS.md` parity test in `tests/test_repo_integrity.py`. |
| `BUG-02` | Medium | `open_local_fix_ready` | `DOM-LEAN` | `ORG-0THERNES` | **Stale v2.2.0 metadata and omitted `QCB-010` in `pauli-doily-bridge/LIMITATIONS.md`.** Lines 43 & 49 still cite `v2.2.0` / `v3.8.0` and omit the `v2.3.0` `QCB-010` exact quasi-quadric closures. | Patch in `v2.3.1` + enforce `VERSION` sync in pytest. |
| `BUG-03` | Low | `open_local_fix_ready` | `DOM-LEAN` | `ORG-0THERNES` | **Missing `v3.9.0` row in `pauli-contextuality-lab/ERRATA.md`.** Corrections log stops at `v3.8.0`, omitting Theorems 29–30 and Zenodo DOI `10.5281/zenodo.25225733`. | Append `v3.9.0` row in `v3.9.1`. |
| `BUG-04` | High | `resolved_historical` | `DOM-PHYS`, `DOM-LEAN` | `ORG-0THERNES` | **Track 2 independent-readout threshold doc bug (`22.48%/16.56%` vs `6.32%/5.99%`).** `v3.3.0` prose misreported $(1-(2/3)^{1/3})/2=6.32\%$ and $(1-(3/5)^{1/4})/2=5.99\%$ despite exact Lean proof; fixed `v3.4.0`. | Permanently regression-tested in `tests/test_repo_integrity.py`. |
| `BUG-05` | High | `resolved_historical` | `DOM-SAT` | `ORG-0THERNES` | **Unbounded `fscanf("%s")` heap overflow in `legacy-search/geom.h`.** Fixed in `v2.7.0` under ASan/UBSan + 100k fuzzing. | Enforce `-Werror -Wconversion -Wshadow` + ASan/UBSan on all C11 code. |
| `BUG-06` | High | `resolved_historical` | `DOM-SYMP`, `DOM-PHYS` | `ORG-SANIGA`, `ORG-0THERNES` | **Draft PPIG chord-misalignment bug caught by Saniga's `ppig_bw.pdf`.** Fixed to `<1e-9` px exact Euclidean outer-rim collinearity in `v3.5.1`. | Automated coordinate test in `tests/test_web_models.mjs`. |
| `BUG-07` | High | `resolved_historical` | `DOM-QEC` | `ORG-0THERNES` | **CSS distance bug on $Q_3^*$ (`d=2` vs `d=3`).** Early `schur-clifford-frontier` draft claimed $[[64,56,3]]_5$ before weight-2 logical $e_0 + e_{(2,2,2)}$ proved $[[64,56,2]]_5$. | Require exhaustive or LRAT-certified minimum-weight logical checks. |
| `BUG-08` | Medium | `mitigated` | `DOM-PHYS` | `ORG-AI-ATP`, `ORG-0THERNES` | **WASM32 struct-offset ABI coupling in Moonlab state readout.** `HEAPU32[(ptr+8)>>2]` depends on upstream `tsotchke/moonlab` C struct layout; guarded by 6-probe ABI canary. | Keep runtime ABI canary mandatory before every WASM replay. |
| `BUG-09` | Medium | `active_mitigation` | `DOM-LEAN` | `ORG-0THERNES` | **LaTeX `\nolinkurl` space stripping & PowerShell bracketed-path wildcarding.** Missing `[obeyspaces,spaces]{url}` drops spaces; PowerShell treats `[Vibe Coded (AI)]` as wildcard without `-LiteralPath`. | Always load `\usepackage[obeyspaces,spaces]{url}` before `hyperref` and pass `-LiteralPath`. |
| `BUG-10` | High | `resolved_historical` | `DOM-LEAN` | `ORG-0THERNES` | **Masked 300s `leanchecker` timeout (`|| true`) in early `v3.0.0` CI.** Hid non-completion on `Evidence`; fixed `v3.1.0` via parallel unmasked jobs. | Zero `|| true` masking on any verifier/linter CI step. |

---

## 3. Class 2 — Errors (`ERR-01` to `ERR-10`)

| ID | Sev | Status | Domains | Origins | Title & Grounded Summary | Action Pathway |
|---|---|---|---|---|---|---|
| `ERR-01` | High | `resolved_historical` | `DOM-SYMP` | `ORG-SANIGA`, `ORG-0THERNES` | **Misnaming totally isotropic $PG(3,2)$ subspace $D_{15}$ as a four-qubit symplectic doily.** Caught by Saniga (Nov 25, 2026); $D_{15}$ is all-$Z/I$ (105/105 commuting) with abstract doily violation graph, not symplectic $W(3,2)$. | Fixed `v2.7.1`; separate abstract $GQ(2,2)$ subgraphs from symplectic $W(3,2)$ embeddings. |
| `ERR-02` | Low | `documented` | `DOM-SYMP` | `ORG-SANIGA` | **Correspondence transposition $L(Q^-(9,2)) = 19{,}365$ vs exact $19{,}635$.** Nov 25 email transposed two digits; exact value $19{,}635$ gives $6{,}510/19{,}635 = 62/187$. | Verified in `HoggarBound.Kramers.five_qubit_elliptic_contexts`. |
| `ERR-03` | Medium | `resolved_historical` | `DOM-SYMP` | `ORG-0THERNES` | **Early 2-tier `{1:1575, 4:3150}` nonad line-multiplicity error.** Exact Lean enumeration proved true 4-tier distribution `{1:315, 2:1260, 3:1260, 4:1890}`. | Kernel-checked in `OctadOvoidQuadrics.lean` & `NonadS10Decad.lean`. |
| `ERR-04` | High | `resolved_historical` | `DOM-SPEC`, `DOM-LEAN` | `ORG-JONAH`, `ORG-0THERNES` | **Overstated Theorem 19 prose "Conjecture E is therefore true" prior to Theorem B4 boundary.** Lean proves representative failure; whole-case orbit transfer cites Jonah Theorem B4 outside Lean. | Narrowed `v3.1.0`; formal `IsCaseC1..IsCaseC15` predicates added `v3.2.0`. |
| `ERR-05` | Medium | `resolved_historical` | `DOM-PHYS`, `DOM-SYMP` | `ORG-0THERNES` | **Potential misreading of $Cl_9$ ovoid witness $H_O > 2\sqrt{2}$ as $1|3$ genuine multipartite entanglement.** Explicit $1|3$ product eigenstate on $O_4$ achieves $\langle H_{O_4}\rangle = 3.0$; witnesses simultaneous all-3 $2+2$ entanglement only. | Documented as Remark + Moonlab WASM verification. |
| `ERR-06` | Medium | `resolved_historical` | `DOM-QEC` | `ORG-0THERNES` | **Failure of naive 3-kink concavity envelope beyond $M=1$ block (`H-002`).** Formalized as `p3_h002_concavity_counterexample` in `nonlocal-magic-spectral-frontier`. | Require explicit multi-copy Karamata proofs before extrapolating envelopes. |
| `ERR-07` | Low | `resolved_historical` | `DOM-SPEC` | `ORG-0THERNES` | **`NormPhaseFamily` comment overclaiming $m=1$ contextual.** $|\Psi_{3m}\rangle$ is floor-attaining for $m\ge 1$ but strictly contextual only for $m\ge 2$ ($d=0$ at $m=1$). | State $m\ge 2$ explicitly everywhere. |
| `ERR-08` | Low | `resolved_historical` | `DOM-LEAN` | `ORG-0THERNES` | **Conflating kernel theorem constants with authored declarations.** Separated into `3,361` kernel constants, `1,907` authored declarations, and `319` explicit `#print axioms`. | Always report all three metrics distinctly. |
| `ERR-09` | Medium | `resolved_historical` | `DOM-LEAN` | `ORG-0THERNES` | **Unformed "0thernes LLC" legal entity assertion in early `v1.x` headers.** Replaced with `Alexander Stephen Donahue, Independent Researcher, Spokane, WA, USA`. | Guarded permanently by archive pytest firewall. |
| `ERR-10` | Medium | `active_watch` | `DOM-QEC`, `DOM-SPEC` | `ORG-FOUNDATIONS`, `ORG-0THERNES` | **Prior-art misattribution hazards in MUB/Alltop/SIC/Okumura literature.** Alltop (1980), Klappenecker–Rötteler (2004), Ball–Simoens, and Okumura (1974) are frequently rediscovered unattributed. | Mandatory pre-release prior-work ledger audit. |

---

## 4. Class 3 — Issues (`ISS-01` to `ISS-10`)

| ID | Sev | Status | Domains | Origins | Title & Grounded Summary | Action Pathway |
|---|---|---|---|---|---|---|
| `ISS-01` | Critical | `partially_mitigated_gmail_pending` | `DOM-LEAN`, `DOM-SAT` | `ORG-0THERNES` | **Conversation `scratch` symlink blocks `run_command` (Dec 15–22 Gmail sandbox still pending).** Local solvers, Lean 4.35.0 + `leanchecker`, Tectonic PDF, and GitHub publish succeeded via explicit-`Cwd` `run_workflow`; ONLY sandboxed `gmail` CLI (`MAIL-10`) remains pending. | Open `pauli-contextuality-atlas` as active workspace in a fresh session to audit `MAIL-10`. |
| `ISS-02` | Medium | `open_queued` | `DOM-LEAN` | `ORG-AI-ATP`, `ORG-0THERNES` | **Software Heritage Save Code Now rate limits delaying `v3.9.0` / `v2.3.0` / archive SWHIDs.** Requests `#2765480` and `#2765481` queued; archive Save Code Now throttled. | Poll `#2765480`/`#2765481` and submit archive once cooldown clears. |
| `ISS-03` | Medium | `open` | `DOM-SPEC` | `ORG-JONAH` | **Unpublished raw datasets for 3-qubit Conjecture E base pairs in Jonah `[J3]`.** Replaced by explicit deterministic algebraic constructions in Theorem 17 / Table 6. | Publish deterministic generators and SHA-256 receipts for all witnesses. |
| `ISS-04` | Medium | `open` | `DOM-SAT`, `DOM-SYMP` | `ORG-SANIGA` | **Qontextium C heuristics emit upper-bound assignments without machine-checkable duals.** Fast at $N=4..6$ but cannot certify optimality (e.g., `1,365` plateau on `L_9Q(O)`). | Pair Qontextium search with parity-circuit LP and Kronecker–Cholesky dual certifiers. |
| `ISS-05` | Medium | `open` | `DOM-LEAN` | `ORG-0THERNES` | **`pauli-doily-bridge` lacks a Zenodo DOI.** Currently relies on GitHub Release + SLSA + DigiCert TSA + OTS + SWH. | Enable Zenodo GitHub webhook for `pauli-doily-bridge` and `pauli-contextuality-atlas`. |
| `ISS-06` | Medium | `open` | `DOM-LEAN` | `ORG-0THERNES` | **Independent human line-by-line statement fidelity sign-off unrecorded (`false`).** Automated 6-kernel + `NonVacuity` + `AdversarialTests` pass, but human line review is pending. | Solicit review from Saniga/Giorgetti/Muller or Lean reviewers during joint-paper prep. |
| `ISS-07` | Medium | `open` | `DOM-LEAN` | `ORG-0THERNES` | **Zero recorded independent third-party human replications (Build Standard B44: partial).** All replications to date are author-local or 3-OS CI. | Publish 3-command replication recipe and log external replication PRs. |
| `ISS-08` | Medium | `open` | `DOM-SYMP`, `DOM-LEAN` | `ORG-SANIGA`, `ORG-0THERNES` | **Joint $Q^+(7,2)$ draft awaiting coauthor confirmation & `arXiv` `ESPEJ6` action.** Saniga agreed in principle Dec 5; collaborator feedback post-Dec 15 draft awaits `MAIL-10` audit. | Check Gmail immediately upon shell unblock. |
| `ISS-09` | Low | `open` | `DOM-SAT` | `ORG-0THERNES` | **Git 100 MB cap prevents committing multi-GB 5D $B(5,1)$ DRAT/LRAT proof logs.** | Archive multi-GB proof bundles on Zenodo/OSF with Git-pinned SHA-256 manifests. |
| `ISS-10` | Low | `open` | `DOM-PHYS` | `ORG-AI-ATP`, `ORG-0THERNES` | **Local LLVM Eshkol `v1.3.6` compiler absent from cloud GitHub Actions runners.** | Package portable Linux Eshkol runner or retain exact Python dual-number oracle in CI. |

---

## 5. Class 4 — Hard Open Problems (`PRB-01` to `PRB-10`)

| ID | Sev | Status | Domains | Origins | Title & Grounded Statement | Active Attack Pathway |
|---|---|---|---|---|---|---|
| `PRB-01` | **Critical** | `open_reduced_lean4_v1` | `DOM-SYMP`, `DOM-COHO`, `DOM-SAT` | `ORG-SANIGA`, `ORG-0THERNES` | **Exact contextuality degree of the four-qubit hyperbolic nonad $\mathcal{L}_{9Q}(O) \in [1{,}260,\, 1{,}358]$.** Exact $D(45)$-elimination ($2^{255}\to 2^{210}$), $U$-flip conservation, and the **One-Bit `IIIY` Flip** (`cssSign4Flip17` $\to 1{,}358$, `[propext]`) are now Lean 4 verified; 6M reduced SA steps did not beat `1,358`. | Apply $S_{10}$-symmetric parity-circuit LP / degree-4 SoS on the exact 210-variable reduced problem to close `[1,260, 1,358]`. |
| `PRB-02` | **Critical** | `open_kramers120_lean4` | `DOM-SYMP`, `DOM-SPEC`, `DOM-SAT` | `ORG-SANIGA`, `ORG-JONAH`, `ORG-LGG`, `ORG-0THERNES` | **Exact degrees of 5- and 6-qubit polar spaces:** $Q^-(9,2) \in [6{,}510,\, 7{,}087]$, $W(9,2) \in [28{,}830,\, 31{,}479]$, $Q^+(11,2) \in [121{,}086,\, 132{,}391]$, $Q^-(11,2) \in [120{,}923,\, 131{,}700]$, $W(11,2) \in [527{,}621,\, 553{,}140]$. Universal zero-gauge `120 × 120` Kramers–Hermitian halving on $Q^-(9,2)$ is now proved in Lean 4 across all $2^{255}$ masks. | Deploy Kramers-120 Hermitian blocks + $31/7$ and $21/5$ ladder cascades (`results/five_qubit_kramers120_report.json`). |
| `PRB-03` | **High** | **`closed_lean4_verified`** | `DOM-SYMP` | `ORG-SANIGA`, `ORG-0THERNES` | **CLOSED IN LEAN 4 (`SpreadSplitsTriality.lean`, strictly `[propext]`):** All `960` Latin and `960` Greek spreads of $Q^+(7,2)$ obey the Exact Affine Conservation Law $(\#\text{Doily}, \#\text{Hyp}, \#\text{Prod}) = (2p, 9-3p, p)$ in exact `1:3:9:27` ratio (`72:216:648:1944`), preserving the Zero-Two Gap `[760, 192, 0, 8]` and `13` $B_4^+$-orbits identically under $D_4$ triality! | Closed and verified in `lean/PauliContextualityAtlas/SpreadSplitsTriality.lean` & `results/q7plus_960_spreads_splits.json`. |
| `PRB-04` | High | `open_active_attack` | `DOM-SYMP`, `DOM-QEC` | `ORG-SANIGA`, `ORG-0THERNES` | **Five-qubit $Q^+(9,2)$ subgeometry degrees & Lévay–Saniga 2026 $2+3$/$3+4$ secret-sharing decompositions.** Spread deletions, $Q(8,2)$ deletions, maximal partial ovoids, pentagon/heptagon codes (`arXiv:2602.08410`). | Kramers blocks + $Q^+(7,2)$ section double-counting + `UniversalRealSolids` bridge (`BRG-07`). |
| `PRB-05` | High | `open` | `DOM-SPEC` | `ORG-FOUNDATIONS`, `ORG-JONAH`, `ORG-0THERNES` | **Classification of all non-closed spectral-floor-saturating Pauli configurations.** Known: $S_B$ ($N=4, d=75$), $S_5/\Phi_5$ ($N=5, d=480$), $\Phi_7$ ($N=7, d=729{,}344$), $|\Psi_{3m}\rangle$ ($N=3m$). | Classify flat pure states via $(2^N-1)|S| = \square$ and cubic-phase forms on $\mathbb{F}_2^N$. |
| `PRB-06` | High | `open` | `DOM-SYMP`, `DOM-SAT` | `ORG-SANIGA`, `ORG-0THERNES` | **Six-qubit polar-disjoint $PG(5,2)$ hexagons ($23{,}814$ lines) & $N=7,8$ upper bounds.** Can $W(11,2) \le 553{,}140$, $W(13,2) \le 9{,}406{,}024$, $W(15,2) \le 161{,}360{,}335$ be beaten? | Fiber-flip / non-$PG(N-1,2)$ tabu search + double-counting duals. |
| `PRB-07` | **Critical** | `open` | `DOM-QEC`, `DOM-SPEC` | `ORG-FOUNDATIONS`, `ORG-0THERNES` | **All-$n$ Zurel–Okay–Raussendorf $\Lambda$-polytope CNC Conjectures 1 & 2 ($n\ge 3$).** Degree-2 RLT+SoS fails (`quantum-phasespace-rigidity` T3d). | Bridge CNC vertices to $d(S)=0$ closed subsets (`BRG-06`) + degree-4 SoS / parity-circuit cuts. |
| `PRB-08` | Medium | `open` | `DOM-SYMP`, `DOM-COHO` | `ORG-SANIGA`, `ORG-0THERNES` | **Exhaustive $N\ge 5$ quadratic doily multiplicity census & polynomial hypergram realizability (`arXiv:2410.14463`).** | $Sp(10,2)$ orbit representatives + Muller–Giorgetti hypergram rank criteria. |
| `PRB-09` | High | `open` | `DOM-SPEC`, `DOM-COHO` | `ORG-JONAH`, `ORG-0THERNES` | **Exact asymptotic decay exponent of $\frac{1}{2} - d(W(2N-1,2))/L(W(2N-1,2))$ as $N\to\infty$.** Spectral floor proves $O(2^{-N/2})$; true exponent vs random Max-3-XOR covering radius is open. | Compare symplectic Pauli covering radii against random $\mathbb{F}_2$-linear 3-uniform hypergraphs. |
| `PRB-10` | Medium | `open` | `DOM-PHYS`, `DOM-COHO` | `ORG-FOUNDATIONS`, `ORG-SANIGA`, `ORG-0THERNES` | **Sharp depolarizing & readout noise thresholds across doily-like and hypergram nonlocal games (`arXiv:2612.12092`).** | Unify hypergram degree $d(H)$ with depolarizing critical visibility $v_{\mathrm{crit}}(H)$ in Lean 4. |

---

## 6. Class 5 — Concerns (`CON-01` to `CON-10`)

| ID | Sev | Status | Domains | Origins | Title & Grounded Summary | Action Pathway |
|---|---|---|---|---|---|---|
| `CON-01` | High | `mitigated_in_0thernes` | `DOM-LEAN` | `ORG-AI-ATP`, `ORG-LGG`, `ORG-0THERNES` | **Single-kernel monoculture across Lean 4 formalizations.** Mitigated via 6-kernel Palomar Comparator + live tamper gates. | Require 6-kernel replay on every release. |
| `CON-02` | High | `active_watch` | `DOM-SPEC` | `ORG-JONAH` | **Unreviewed / AI-refereed preprint chain in Jonah's Oct 2026 Zenodo deposits (`[J1]–[J3]`).** | Independently formalize every cited step (especially Theorem B4). |
| `CON-03` | High | `mitigated_in_0thernes` | `DOM-SAT`, `DOM-SPEC` | `ORG-AI-ATP`, `ORG-0THERNES` | **Floating-point rounding invalidity in SDP/eigenvalue lower bounds.** Float64 errors can shift integer ceilings by $\pm 1$. | Require zero-float integer $LDL^T$ / Kronecker Gaussian-integer Cholesky + Gershgorin margins. |
| `CON-04` | High | `active_watch` | `DOM-SAT` | `ORG-SANIGA` | **Heuristic local-minimum trapping mistaken for optimality.** Demonstrated by `css_sign` `1,365` basin on $\mathcal{L}_{9Q}(O)$ and `+199` single-flip wall at $W(11,2)=553{,}140$. | Always publish lower-bound gaps alongside upper-bound witnesses. |
| `CON-05` | Medium | `open` | `DOM-SAT`, `DOM-LEAN` | `ORG-0THERNES` | **Incomplete HOL4 `cake_lpr` replay on 3 largest KS pools & 82/83 dim-5 branches.** | Batch-convert DRUP → LRAT → `cake_lpr` on cloud runners. |
| `CON-06` | Medium | `open` | `DOM-SPEC`, `DOM-LEAN` | `ORG-AI-ATP`, `ORG-0THERNES` | **Uncompared overlap with concurrent Nov 26, 2026 Zenodo deposit `10.5281/zenodo.24567331`.** | Audit public metadata & theorem statements to document exact boundaries. |
| `CON-07` | Medium | `mitigated_in_0thernes` | `DOM-PHYS` | `ORG-AI-ATP`, `ORG-0THERNES` | **Conflating classical CPU WASM/PRNG simulation with physical quantum hardware.** | Enforce Real-vs-Metaphor tables and `numerical_approximation` tags. |
| `CON-08` | Medium | `documented` | `DOM-PHYS`, `DOM-SYMP` | `ORG-0THERNES` | **Circuit-count optimal Pauli spreads can worsen Neyman shot variance (`48.0` vs `32.0` on AF Heisenberg singlet).** | Report covariance-aware Neyman variance alongside clique count. |
| `CON-09` | High | `mitigated_in_0thernes` | `DOM-LEAN` | `ORG-AI-ATP`, `ORG-0THERNES` | **Specification drift and vacuous hypotheses in AI-assisted formalization.** | Require isolated `Challenge.lean`, `NonVacuity`, `AdversarialTests`, and `STATEMENT_FIDELITY.md`. |
| `CON-10` | Medium | `open` | `DOM-LEAN`, `DOM-SAT` | `ORG-0THERNES` | **Lean `decide +kernel` scaling wall at $N \ge 5$ ($19{,}635$–$86{,}955$ lines).** | Use $Sp(2N,2)$ symmetry reduction, Kramers blocks, and sharded LRAT/Cholesky checkers. |

---

## 7. Class 6 — Dilemmas (`DIL-01` to `DIL-10`)

| ID | Sev | Status | Domains | Origins | Title & Grounded Summary | Strategic Resolution |
|---|---|---|---|---|---|---|
| `DIL-01` | Medium | `dual_resolved` | `DOM-LEAN` | `ORG-0THERNES` | **Zero-Mathlib minimal TCB vs. Mathlib real/complex spectral analysis.** | Keep two-repo architecture: choice-free combinatorial proofs in PDB/Atlas, real/complex spectral analysis in PCL. |
| `DIL-02` | Medium | `open_design` | `DOM-SYMP`, `DOM-LEAN` | `ORG-SANIGA`, `ORG-0THERNES` | **Single 4-thread joint $Q^+(7,2)$ paper vs. splitting 960-ovoid $AG(2,3)$ from contextuality degrees.** | Decide jointly with Saniga, Muller, Holweck, Kelleher, Giorgetti. |
| `DIL-03` | Medium | `open_design` | `DOM-SAT`, `DOM-LEAN` | `ORG-LGG`, `ORG-JONAH`, `ORG-0THERNES` | **Opaque SAT+DRAT/`cake_lpr` proofs vs. structured Kramers-SDP / parity-circuit certificates.** | Combine both: SAT+LRAT for exhaustive orbit censuses, Kramers/parity-circuits for conceptual duals. |
| `DIL-04` | Medium | `open_design` | `DOM-LEAN`, `DOM-SAT` | `ORG-0THERNES` | **Internalizing multi-million-case censuses in Lean vs. fast 6-kernel CI replay.** | Parallel shard CI jobs (as in `VerifyQ7Minus42`) plus lean fast Comparator targets. |
| `DIL-05` | Medium | `open_design` | `DOM-COHO`, `DOM-SYMP` | `ORG-SANIGA`, `ORG-0THERNES` | **Abstract hypergram generality (Muller–Giorgetti) vs. Pauli-specific $D_4$/$S_{10}$/Kramers symmetry.** | Formalize hypergram/cohomology duality as base layer (`ParityCircuitDuality.lean`), instantiate with Pauli symmetries. |
| `DIL-06` | Low | `open_design` | `DOM-PHYS`, `DOM-SYMP` | `ORG-0THERNES` | **Minimum circuit count (spread clique cover) vs. minimum Neyman shot variance.** | Covariance-weighted adaptive Pauli grouping. |
| `DIL-07` | Medium | `open_design` | `DOM-COHO`, `DOM-SAT` | `ORG-0THERNES` | **Parity-circuit LP packing vs. degree-2/4 SoS + MET-SDP duals.** | Hybrid decomposition: complement partition + orbit SDP + targeted parity-circuit cuts. |
| `DIL-08` | Low | `active_policy` | `DOM-LEAN` | `ORG-0THERNES` | **Rapid open release velocity vs. arXiv endorsement and journal pacing.** | Batch milestones for email outreach; maintain one canonical Concept DOI. |
| `DIL-09` | Low | `active_policy` | `DOM-PHYS` | `ORG-0THERNES` | **Deterministic PRNG reproducibility vs. physical quantum entropy sampling.** | Label CI seeds explicitly as classical PRNGs; archive physical transcripts separately. |
| `DIL-10` | Low | `active_policy` | `DOM-SYMP`, `DOM-LEAN` | `ORG-0THERNES` | **Publishing open brackets honestly (`[1,260, 1,358]`) vs. withholding until closure.** | Publish certified lifts with explicit `[OPEN]` badges and exact falsification thresholds. |

---

## 8. Class 7 — Conflicts (`CNF-01` to `CNF-10`)

| ID | Sev | Status | Domains | Origins | Title & Grounded Summary | Resolution / Pathway |
|---|---|---|---|---|---|---|
| `CNF-01` | High | `resolved_by_proof` | `DOM-SPEC` | `ORG-JONAH`, `ORG-0THERNES` | **Strict completion-spectrum law vs. universal 9-case failure ($N\ge 4$).** Binary optima $368 \ne 344$ in `C3`. | Closed in `ConjectureE.lean` & `C3ExactOptima.lean`. |
| `CNF-02` | High | `resolved_by_proof` | `DOM-SYMP` | `ORG-SANIGA`, `ORG-0THERNES` | **$D_4$ triality equivalence of spreads & ovoids vs. Pauli contextuality split ($210 \ne 252$).** | Resolved by Theorem 23: spread leaves all 135 pts intact so 36 $DW(5,2)$ cores absorb 105 deleted lines. |
| `CNF-03` | High | `resolved_by_proof` | `DOM-SYMP`, `DOM-SPEC` | `ORG-SANIGA`, `ORG-0THERNES` | **Identical $(135, 71/63)$ quasi-quadric parameters vs. $+64$ floor-saturation rupture on $S_B^{(4)}$.** $d(S_B)=75$ saturates floor, while $d(S_B^{(4)})=123 = 59 + 64$. | Closed by Theorem 29 & `QCB-010`. |
| `CNF-04` | High | `resolved_by_proof` | `DOM-SYMP`, `DOM-SAT` | `ORG-SANIGA`, `ORG-0THERNES` | **Global optimality of `css_sign` on $W(7,2)$ (`1,575`) vs. strict suboptimality on $\mathcal{L}_{9Q}(O)$ (`1,365 > 1,358`).** | Closed in `NonadS10Decad.lean` (`QCB-009`) across all 130,560 nonads. |
| `CNF-05` | High | `resolved_by_proof` | `DOM-SYMP`, `DOM-SPEC` | `ORG-SANIGA`, `ORG-0THERNES` | **$PG(N-1,2)$ optimality at $N=4,5$ vs. provable 4.75M-context failure at $N=8$.** Theorem 24 proves $\ge 166{,}115{,}415$ vs witness $161{,}360{,}335$. | Explained by $P_+ T P_+ = 0$ (`PGRigidity.lean`). |
| `CNF-06` | Medium | `open` | `DOM-SAT`, `DOM-SPEC` | `ORG-SANIGA`, `ORG-JONAH`, `ORG-0THERNES` | **Widening 5–9% upper-vs-lower chasm at $N=5,6$** (`28,830` vs `31,479` on $W(9,2)$; `527,621` vs `553,140` on $W(11,2)$). | Attack `Q^-(9,2)` first (`PRB-02`). |
| `CNF-07` | Medium | `documented` | `DOM-LEAN` | `ORG-AI-ATP`, `ORG-FOUNDATIONS`, `ORG-0THERNES` | **Priority & scope boundaries with concurrent Nov 2026 Lean deposits** (`Zenodo 24567331`; `Kernaghan arXiv:2603.16988v10`). | Anchor transparently on RFC 3161 TSA, Bitcoin OTS, GitHub tags, and DOIs. |
| `CNF-08` | Medium | `resolved_by_proof` | `DOM-PHYS` | `ORG-0THERNES` | **Simultaneous $2+2$ entanglement witness $H_O > 2\sqrt{2}$ vs. $1|3$ biseparable attainment $\langle H_{O_4}\rangle = 3.0$.** | Separate balanced $2+2$ witnesses from full 7-bipartition GME witnesses. |
| `CNF-09` | Medium | `open` | `DOM-QEC`, `DOM-SYMP` | `ORG-FOUNDATIONS`, `ORG-SANIGA`, `ORG-0THERNES` | **Ray-based Kochen–Specker minimality (`0/1` orthogonal rays) vs. Pauli observable contextuality (`±1` commuting triples).** | Functorial translation in Bridge 5 (`BRG-05`). |
| `CNF-10` | Medium | `open` | `DOM-SPEC`, `DOM-QEC` | `ORG-FOUNDATIONS`, `ORG-0THERNES` | **Continuous spherical / degree-2 RLT+SoS relaxations vs. discrete binary/CNC optima** (`347` vs `368` in `C3`; `QPR` T3d barrier). | Upgrade to MET-SDP, parity-circuit LPs, and degree-4 SoS. |

---

## 9. Class 8 — Gaps (`GAP-01` to `GAP-10`)

| ID | Sev | Status | Domains | Origins | Title & Grounded Summary | Closure Pathway |
|---|---|---|---|---|---|---|
| `GAP-01` | High | `open` | `DOM-LEAN`, `DOM-SAT` | `ORG-JONAH`, `ORG-0THERNES` | **External C11 42-orbit $W(5,2)$ ($n\le 92$) census in Theorem 30.** Lean checks all 42/42 orbit lower bounds; the $Sp(6,2)$ reduction remains in `w52_census_verify.c`. | Formalize canonical $Sp(6,2)$ orbit reduction or LRAT completeness in Lean 4. |
| `GAP-02` | High | `typeA_kramers28_lean4` | `DOM-LEAN`, `DOM-SAT` | `ORG-0THERNES` | **External 19-orbit / 18,240-matrix zero-float SDP verifier in Theorem 28 ($d(E')=252$).** `KramersAndNonadCerts.lean` now proves the exact `3` Type-A (`{17,35,50}`) vs `7` Type-B Kramers-28 dichotomy across all $2^{63}$ masks (zero gauge at pole `17=IIIY`). | Internalize the 19-orbit integer Cholesky proofs using the Lean-verified pole-`17` `28×28` Hermitian block reduction. |
| `GAP-03` | Medium | `open` | `DOM-LEAN`, `DOM-SYMP` | `ORG-JONAH`, `ORG-0THERNES` | **Unformalized Witt/symplectic transitivity (Jonah Theorem B4) in Conjecture E.** | Formalize symplectic transvection transitivity on the 9 hyperplane types in Lean 4. |
| `GAP-04` | High | **`closed_lean4_verified`** | `DOM-COHO`, `DOM-LEAN` | `ORG-SANIGA`, `ORG-0THERNES` | **CLOSED IN LEAN 4 (`ParityCircuitDuality.lean`, `leanchecker` PASS):** Bridges Muller–Giorgetti hypergrams (`arXiv:2410.14463`) to fractional weighted $\mathbb{F}_2$ parity-circuit packing duality. | Closed in `lean/PauliContextualityAtlas/ParityCircuitDuality.lean`. |
| `GAP-05` | High | **`closed_lean4_verified`** | `DOM-COHO`, `DOM-LEAN` | `ORG-FOUNDATIONS`, `ORG-0THERNES` | **CLOSED IN LEAN 4 (`ParityCircuitDuality.lean`, `[Quot.sound]`):** Proved violation-spectrum and contextuality-degree invariance across coboundary cosets $[s] = s + \operatorname{im}(\delta^0) \in H^1(G, \mathbb{Z}_2)$. | Closed in `lean/PauliContextualityAtlas/ParityCircuitDuality.lean`. |
| `GAP-06` | High | `open` | `DOM-SYMP`, `DOM-QEC` | `ORG-SANIGA`, `ORG-0THERNES` | **Unbridged link between Lévay–Saniga 2026 secret-sharing factorizations (`arXiv:2602.08410`) and `UniversalRealSolids`.** | Map $(3,5)$ pentagon & $(4,7)$ heptagon stabilizer subspaces into `UniversalRealSolids.lean` (`BRG-07`). |
| `GAP-07` | Low | `open` | `DOM-SYMP`, `DOM-LEAN` | `ORG-SANIGA`, `ORG-0THERNES` | **Missing explicit $2k$-qubit Pauli matrices for $k$ disjoint doilies in PCL Track 2.** | Construct explicit tensor-product $2k$-qubit doily stack in `SeedSupport.lean`. |
| `GAP-08` | Medium | `open` | `DOM-PHYS`, `DOM-LEAN` | `ORG-0THERNES` | **$2+2$ separable ceiling $2\sqrt{2}$ on Type G ovoid splits checked numerically, not in Lean.** | Prove via SVD / Tsirelson bound on the $9\times 9$ real correlation matrix. |
| `GAP-09` | Low | `open` | `DOM-SAT`, `DOM-LEAN` | `ORG-0THERNES` | **8-qubit witnesses `161,360,335` and `38,088,999` verified in C11+Python, outside Lean.** | Retain dual C11/Python exact receipts or compress to algebraic formula over $\mathbb{F}_2^8$. |
| `GAP-10` | High | `open` | `DOM-QEC`, `DOM-SYMP` | `ORG-FOUNDATIONS`, `ORG-0THERNES` | **Unconnected formal bridge across 0thernes's 9 quantum repositories.** | Unified in this Atlas's knowledge graph, 6 Towers, and 8 Bridges. |

---

## 10. Class 9 — Holes (`HOL-01` to `HOL-10`)

| ID | Sev | Status | Domains | Origins | Title & Grounded Summary | Seal / Safeguard |
|---|---|---|---|---|---|---|
| `HOL-01` | High | `active_field_hole` | `DOM-SAT` | `ORG-SANIGA` | **Zero certified lower bounds in heuristic-only search pipelines.** | Require dual certificates for every exactness claim. |
| `HOL-02` | High | `active_field_hole` | `DOM-SAT`, `DOM-LEAN` | `ORG-LGG`, `ORG-AI-ATP` | **Unverified symmetry-breaking clause soundness in SAT+CAS pipelines.** | Formally prove symmetry-breaking & CNF-encoder soundness in Lean 4. |
| `HOL-03` | High | `mitigated_in_0thernes` | `DOM-SAT`, `DOM-SPEC` | `ORG-AI-ATP`, `ORG-0THERNES` | **Unrounded float64 SDP/eigenvalue solvers violating PSD constraints.** | Strict integer $LDL^T$ / Gaussian-integer Cholesky + Gershgorin margin $> 0$. |
| `HOL-04` | **Critical** | `mitigated_in_0thernes` | `DOM-LEAN` | `ORG-AI-ATP`, `ORG-0THERNES` | **`native_decide` / `Lean.trustCompiler` / custom axiom bypass.** | Strict `VerifyAxioms.lean` + 6-kernel Palomar Comparator + live tamper gates. |
| `HOL-05` | High | `mitigated_in_0thernes` | `DOM-LEAN` | `ORG-AI-ATP`, `ORG-0THERNES` | **Vacuously true Lean theorems from contradictory hypotheses.** | Mandatory `NonVacuity` witnesses + `AdversarialTests` refutations. |
| `HOL-06` | High | `mitigated_in_0thernes` | `DOM-COHO`, `DOM-LEAN` | `ORG-0THERNES` | **Base-$2^{20}$ / $2^{44}$ Kronecker lane overflow hole without carry guard.** | Proved carry-free precondition $\sum w_j |C_j| < 2^{20}$ inside Lean theorem. |
| `HOL-07` | Medium | `open_local_fix_ready` | `DOM-LEAN` | `ORG-0THERNES` | **Documentation/boundary desynchronization hole across `README`, `CLAIMS`, `LIMITATIONS`, `ERRATA`.** | Cross-file version & target-count assertion in pytest. |
| `HOL-08` | Medium | `mitigated_in_0thernes` | `DOM-PHYS` | `ORG-0THERNES` | **Unpinned CDN script injection hole in web observatories.** | Strictly zero-CDN self-contained HTML observatories (`site/index.html`). |
| `HOL-09` | Medium | `open` | `DOM-SYMP`, `DOM-SAT` | `ORG-JONAH`, `ORG-0THERNES` | **Unchecked orbit-transitivity assumptions when lifting canonical-copy bounds.** | Prove explicit $Sp(2N,2)$ / $O^+(2N,2)$ transvection transitivity in Lean. |
| `HOL-10` | Medium | `mitigated_in_0thernes` | `DOM-SAT`, `DOM-LEAN` | `ORG-0THERNES` | **Unvalidated DIMACS CNF parity-clause encoding hole.** | Zero-axiom Lean equivalence theorem (`prove_t4a`) + small-instance brute force. |

---

## 11. Class 10 — Blindspots (`BLD-01` to `BLD-10`)

| ID | Sev | Status | Domains | Origins | Title & Grounded Summary | Piercing Breakthrough / Active Attack |
|---|---|---|---|---|---|---|
| `BLD-01` | **Critical** | `partially_pierced` | `DOM-SPEC`, `DOM-COHO` | `ORG-JONAH`, `ORG-0THERNES` | **Spectral-floor blindness to $\mathbb{F}_2$ parity obstructions ($+64$ on $S_B^{(4)}$, $+48$ on $Q^+\setminus O$).** | Combine spectral floors with $\mathbb{F}_2$ parity-circuit duals (`QuasiQuadricExact.lean`). |
| `BLD-02` | **Critical** | `pierced_v390` | `DOM-SYMP`, `DOM-COHO` | `ORG-0THERNES` | **Pairwise-disjoint Peres–Mermin grid blindness to overlapping parity circuits.** Stalled at `87` on $K_{103}$ and `112` on $S_B^{(4)}$; fractional parity-circuit packings closed both to `107` and `123`. | Standardized as `ParityCircuitDuality.lean`. |
| `BLD-03` | **Critical** | `pierced_v320` | `DOM-SPEC` | `ORG-JONAH`, `ORG-0THERNES` | **Carrier-spectrum blindness to central-Pauli block allocation (Conjecture E).** | Pierced by Theorem 22 block-resolved cubic-trace identity $\operatorname{tr}(A^2 P_u)$. |
| `BLD-04` | **Critical** | `pierced_v340` | `DOM-SYMP`, `DOM-SPEC` | `ORG-SANIGA`, `ORG-0THERNES` | **Point-hyperplane $PG(N-1,2)$ intuition blindness for $N\ge 6$.** | Pierced by Theorem 24 ($4.75\text{M}$ no-go at $N=8$). |
| `BLD-05` | High | `pierced_v380` | `DOM-SYMP`, `DOM-SAT` | `ORG-SANIGA`, `ORG-0THERNES` | **Single-quadric `css_sign` basin blindness on multi-quadric unions (`1,365` plateau).** | Pierced by `QCB-009` ($S_{10}$ Decad orbit stratification reaching `1,358`). |
| `BLD-06` | **Critical** | **`pierced_lean4_verified`** | `DOM-SYMP`, `DOM-COHO` | `ORG-0THERNES` | **PIERCED IN LEAN 4 (`NonadComplementBound.lean` + `KramersAndNonadCerts.lean`):** Proved exact $U$-flip law, closed-form $D(45)$ elimination ($2^{255}\to 2^{210}$), and the One-Bit `IIIY` (`code 17`) Flip Theorem ($1{,}365 \to 1{,}358$, `[propext]`)! | Apply $S_{10}$-symmetric parity-circuit / degree-4 SoS duals on the reduced 210-variable problem. |
| `BLD-07` | High | **`pierced_lean4_verified`** | `DOM-SYMP` | `ORG-SANIGA`, `ORG-0THERNES` | **PIERCED & CLOSED IN LEAN 4 (`SpreadSplitsTriality.lean`, `[propext]`):** Exhaustively classified all `960 + 960` spreads of $Q^+(7,2)$, proving Exact Affine Conservation `(2p, 9-3p, p)` in `1:3:9:27` and Zero-Two Gap `[760, 192, 0, 8]` survive $D_4$ triality! | Closed in `lean/PauliContextualityAtlas/SpreadSplitsTriality.lean` & `results/q7plus_960_spreads_splits.json`. |
| `BLD-08` | High | **`pierced_lean4_5q`** | `DOM-SPEC`, `DOM-SAT` | `ORG-JONAH`, `ORG-0THERNES` | **PIERCED IN LEAN 4 (`KramersAndNonadCerts.lean`):** Extended Kramers–Hermitian halving both to Theorem 28's $E'_{0,1,2}$ (`3` Type-A poles `{17,35,50}` across all $2^{63}$ masks) AND universally to five-qubit $Q^-(9,2)$ (`120 × 120` zero-gauge across all $2^{255}$ masks)! | Deploy Kramers-28 for Theorem 28 internalization and Kramers-120 for five-qubit $Q^-(9,2)$ SDP attacks. |
| `BLD-09` | High | `open` | `DOM-PHYS`, `DOM-SYMP` | `ORG-FOUNDATIONS`, `ORG-SANIGA`, `ORG-0THERNES` | **Blindness to bipartition-dependent entanglement & covariance penalties in finite-geometry games.** | Require full bipartition + Neyman covariance audits. |
| `BLD-10` | **Critical** | `open_active_attack` | `DOM-SYMP`, `DOM-QEC`, `DOM-COHO`, `DOM-LEAN` | `ORG-SANIGA`, `ORG-FOUNDATIONS`, `ORG-0THERNES` | **Silo blindness separating Pauli polar spaces, CNC $\Lambda$-polytopes, Weyl magic, and secret sharing.** | Pierced structurally by Towers I–VI and Bridges 1–8 of this Atlas. |
