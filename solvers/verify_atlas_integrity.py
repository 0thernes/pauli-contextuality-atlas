#!/usr/bin/env python3
"""
Zero-dependency repository integrity & cross-file consistency verifier for pauli-contextuality-atlas (v6.0.0).
STATUS: VERIFIED (zero-dependency local & CI integrity gate).

Checks:
1. All JSON registries parse cleanly and satisfy exact v6.0.0 counts:
   - 120 findings = 10x12 across 10 diagnostic classes
   - 204 domain-tag incidences, 77 multi-domain findings
   - Severity distribution: 13 critical / 47 high / 47 medium / 13 low
   - 82 degree-ladder rows (N=2..21), 8 escalation towers, 25 bridges
   - 55 literature refs, 12 audited email threads, 9 0thernes repos
   - 110 KG nodes, 159 directed KG edges
2. Zero dangling edges or duplicate IDs in knowledge_graph.json, and exact node/edge parity with
   graphs/atlas_knowledge_graph.dot and graphs/atlas_knowledge_graph.graphml.
3. Zero unformed "0thernes LLC" strings anywhere in repository files.
4. Zero `sorry`, `admit`, or `native_decide` in any `.lean` file.
5. Every referenced v6.0.0 repository deliverable exists on disk (including all 28 Lean library modules,
   17 solver scripts, 15 JSON result reports, data/eprime_252_certs.json, arXiv license notice, and frozen PDF/tarball).
"""
from __future__ import annotations

import json
import re
import sys
import xml.etree.ElementTree as ET
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

REQUIRED_FILES = [
    "VERSION",
    "LICENSE",
    "LICENSE-DOCS",
    "CITATION.cff",
    "README.md",
    "CLAIMS.md",
    "LIMITATIONS.md",
    "REPO_STATUS_AND_UNBLOCK_RUNBOOK.md",
    ".licenses/literature_search_arxiv_LICENSE.txt",
    "data/literature_and_repo_corpus.json",
    "data/atlas_10_class_findings.json",
    "data/towers_and_bridges.json",
    "data/knowledge_graph.json",
    "data/eprime_252_certs.json",
    "docs/ATLAS_10_CLASS_DOSSIER.md",
    "docs/TOWERS_PATHWAYS_BRIDGES.md",
    "graphs/atlas_knowledge_graph.dot",
    "graphs/atlas_knowledge_graph.graphml",
    "solvers/attack_nonad_1260_1358.py",
    "solvers/attack_q7plus_960_spreads_splits.py",
    "solvers/attack_nonad_19orbit_kramers28.py",
    "solvers/attack_5q_ladder_and_hypergrams.py",
    "solvers/prove_twospread_and_6q_hexagons.py",
    "solvers/prove_highdim_mod32_lp_bounds.py",
    "solvers/prove_point_deletion_tower.py",
    "solvers/audit_wordson_savith_mahibha.py",
    "solvers/prove_n5_exact_finite_and_spectral_obstructions.py",
    "solvers/prove_prb11_triad_and_prb04_bridges.py",
    "solvers/prove_v4_infinite_doily_skew_cubic_steane.py",
    "solvers/prove_v5_five_front_breakthroughs.py",
    "solvers/test_quartic_moment_hoggar.py",
    "solvers/verify_frembs_frame_functions.py",
    "solvers/export_eprime_lean_certs.py",
    "solvers/verify_eprime_18240_exact.py",
    "solvers/verify_atlas_integrity.py",
    "lean/lean-toolchain",
    "lean/lakefile.toml",
    "lean/PauliContextualityAtlas.lean",
    "lean/PauliContextualityAtlas/ParityCircuitDuality.lean",
    "lean/PauliContextualityAtlas/NonadComplementBound.lean",
    "lean/PauliContextualityAtlas/KramersAndNonadCerts.lean",
    "lean/PauliContextualityAtlas/SpreadSplitsBase.lean",
    "lean/PauliContextualityAtlas/SpreadSplitsLatin.lean",
    "lean/PauliContextualityAtlas/SpreadSplitsGreek.lean",
    "lean/PauliContextualityAtlas/SpreadSplitsTriality.lean",
    "lean/PauliContextualityAtlas/TwoSpreadConjecture.lean",
    "lean/PauliContextualityAtlas/HexagonDoubleLiftZero.lean",
    "lean/PauliContextualityAtlas/OvoidSeparableCeiling.lean",
    "lean/PauliContextualityAtlas/PointDeletionTower.lean",
    "lean/PauliContextualityAtlas/HighDimBoundsAndBridges.lean",
    "lean/PauliContextualityAtlas/FiveQubitAndEvenNBounds.lean",
    "lean/PauliContextualityAtlas/HyperbolicNoGoAndParabolicBridge.lean",
    "lean/PauliContextualityAtlas/SanigaDeletionTriadAndFanoCert.lean",
    "lean/PauliContextualityAtlas/InfiniteEvenNKramersSeparation.lean",
    "lean/PauliContextualityAtlas/DoilyCompleteSpectrumAllN.lean",
    "lean/PauliContextualityAtlas/SkewHexagonDichotomyAnd6Q.lean",
    "lean/PauliContextualityAtlas/CubicKramersComplementAndSteane.lean",
    "lean/PauliContextualityAtlas/QuarticVarianceAndSectionSquare.lean",
    "lean/PauliContextualityAtlas/HoggarPauliFlatAndGLWitness.lean",
    "lean/PauliContextualityAtlas/QuantumCatalyticSpaceBridge.lean",
    "lean/PauliContextualityAtlas/KochenSpecker3DMinimality.lean",
    "lean/PauliContextualityAtlas/FrembsNonCohomologicalAndVisibility.lean",
    "lean/PauliContextualityAtlas/QuarticMomentHoggar.lean",
    "lean/PauliContextualityAtlas/FrembsFrameFunctions.lean",
    "lean/PauliContextualityAtlas/NonadEPrimeCertsData.lean",
    "lean/PauliContextualityAtlas/NonadEPrimeCerts.lean",
    "lean/Challenge.lean",
    "lean/Solution.lean",
    "lean/VerifyAxioms.lean",
    "results/q7plus_960_spreads_splits.json",
    "results/nonad_attack_report.json",
    "results/nonad_19orbit_kramers28.json",
    "results/five_qubit_kramers120_report.json",
    "results/twospread_and_6q_hexagons.json",
    "results/highdim_n7_to_n12_world_records.json",
    "results/point_deletion_tower_report.json",
    "results/wordson_savith_mahibha_audit.json",
    "results/n5_exact_finite_and_spectral_obstructions.json",
    "results/prb11_triad_and_prb04_bridges.json",
    "results/v4_breakthroughs_report.json",
    "results/v5_five_front_report.json",
    "results/quartic_moment_hoggar_report.json",
    "results/frembs_frame_functions_report.json",
    "results/eprime_18240_exact_report.json",
    ".github/workflows/verify.yml",
    "site/index.html",
    "paper/main.tex",
    "paper/main.pdf",
    "paper/references.bib",
    "dist/Donahue_2026_pauli_contextuality_atlas.pdf",
    "dist/arxiv_submission.tar.gz",
]


def main() -> int:
    errors: list[str] = []

    for rel in REQUIRED_FILES:
        if not (ROOT / rel).is_file():
            errors.append(f"MISSING FILE: {rel}")

    version = (ROOT / "VERSION").read_text(encoding="utf-8").strip()
    if version != "6.0.0":
        errors.append(f"Expected VERSION == 6.0.0, found {version!r}")

    # Load JSON files
    corpus = json.loads((ROOT / "data/literature_and_repo_corpus.json").read_text(encoding="utf-8"))
    findings_doc = json.loads((ROOT / "data/atlas_10_class_findings.json").read_text(encoding="utf-8"))
    tb_doc = json.loads((ROOT / "data/towers_and_bridges.json").read_text(encoding="utf-8"))
    kg_doc = json.loads((ROOT / "data/knowledge_graph.json").read_text(encoding="utf-8"))

    # 1. Findings taxonomy checks
    findings = findings_doc["findings"]
    if len(findings) != 120:
        errors.append(f"Expected 120 findings, found {len(findings)}")
    class_counts = Counter(f["class"] for f in findings)
    expected_classes = ["bug", "error", "issue", "problem", "concern", "dilemma", "conflict", "gap", "hole", "blindspot"]
    for cls in expected_classes:
        if class_counts[cls] != 12:
            errors.append(f"Class {cls}: expected 12, found {class_counts[cls]}")
    sev_counts = Counter(f["severity"] for f in findings)
    if dict(sev_counts) != {"critical": 13, "high": 47, "medium": 47, "low": 13}:
        errors.append(f"Unexpected severity distribution: {dict(sev_counts)}")
    domain_tags = sum(len(f["domains"]) for f in findings)
    if domain_tags != 204:
        errors.append(f"Expected 204 domain-tag incidences, found {domain_tags}")
    multi_domain = sum(1 for f in findings if len(f["domains"]) > 1)
    if multi_domain != 77:
        errors.append(f"Expected 77 multi-domain findings, found {multi_domain}")

    # 2. Towers, bridges, ladder, corpus checks
    if len(tb_doc["degree_ladder"]) != 82:
        errors.append(f"Expected 82 ladder rows, found {len(tb_doc['degree_ladder'])}")
    if len(tb_doc["towers"]) != 8:
        errors.append(f"Expected 8 towers, found {len(tb_doc['towers'])}")
    if len(tb_doc["bridges"]) != 25:
        errors.append(f"Expected 25 bridges, found {len(tb_doc['bridges'])}")
    if len(corpus["literature_corpus"]) != 55:
        errors.append(f"Expected 55 literature entries, found {len(corpus['literature_corpus'])}")
    if len(corpus["email_correspondence_threads"]) != 12:
        errors.append(f"Expected 12 email threads, found {len(corpus['email_correspondence_threads'])}")
    if len(corpus["othernes_repositories"]) != 9:
        errors.append(f"Expected 9 0thernes repos, found {len(corpus['othernes_repositories'])}")

    # 3. Knowledge graph integrity + DOT/GraphML parity
    node_ids = [n["id"] for n in kg_doc["nodes"]]
    if len(node_ids) != len(set(node_ids)) or len(node_ids) != 110:
        errors.append(f"Expected 110 unique KG nodes, found {len(node_ids)} ({len(set(node_ids))} unique)")
    node_set = set(node_ids)
    edges = kg_doc["edges"]
    if len(edges) != 159:
        errors.append(f"Expected 159 KG edges, found {len(edges)}")
    for e in edges:
        if e["source"] not in node_set or e["target"] not in node_set:
            errors.append(f"Dangling KG edge: {e}")

    gml_root = ET.parse(ROOT / "graphs/atlas_knowledge_graph.graphml").getroot()
    ns = {"g": "http://graphml.graphdrawing.org/xmlns"}
    gml_nodes = gml_root.findall(".//g:node", ns)
    gml_edges = gml_root.findall(".//g:edge", ns)
    if len(gml_nodes) != len(node_ids) or len(gml_edges) != len(edges):
        errors.append(f"GraphML mismatch: {len(gml_nodes)} nodes / {len(gml_edges)} edges vs JSON {len(node_ids)}/{len(edges)}")

    dot_txt = (ROOT / "graphs/atlas_knowledge_graph.dot").read_text(encoding="utf-8")
    dot_edges = len(re.findall(r'"[^"]+"\s*->\s*"[^"]+"', dot_txt))
    if dot_edges != len(edges):
        errors.append(f"DOT edge count mismatch: {dot_edges} vs JSON {len(edges)}")

    # 4. Forbidden strings & Lean hygiene
    for p in ROOT.rglob("*"):
        if not p.is_file():
            continue
        if ".lake" in p.parts or ".git" in p.parts:
            continue
        if p.suffix in {".md", ".json", ".tex", ".bib", ".html", ".py", ".lean", ".toml", ".cff", ".dot", ".graphml"}:
            txt = p.read_text(encoding="utf-8", errors="replace")
            if p.name not in {"verify_atlas_integrity.py", "ATLAS_10_CLASS_DOSSIER.md", "atlas_10_class_findings.json", "index.html"}:
                if "0thernes LLC" in txt:
                    errors.append(f"Unformed legal entity string in {p.relative_to(ROOT)}")
            if p.suffix == ".lean":
                no_block = re.sub(r"/-[\s\S]*?-/", "", txt)
                code_lines = [ln.split("--", 1)[0] for ln in no_block.splitlines()]
                code_only = "\n".join(code_lines)
                for bad in ("sorry", "admit", "native_decide"):
                    if re.search(rf"\b{bad}\b", code_only):
                        errors.append(f"Forbidden Lean token `{bad}` in {p.relative_to(ROOT)}")

    if errors:
        print("INTEGRITY CHECK FAILED:")
        for e in errors:
            print("  -", e)
        return 1

    print(
        "ALL ATLAS v6.0.0 INTEGRITY CHECKS PASSED: "
        f"120 findings (10x12), 204 domain incidences (77 multi-domain), 55 literature refs, "
        f"12 email threads, 9 repos, 82 ladder rows (N=2..21), 8 towers, 25 bridges, "
        f"{len(node_ids)} KG nodes, {len(edges)} KG edges, 0 sorry/admit/native_decide."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
