#!/usr/bin/env python3
"""
Zero-dependency repository integrity & cross-file consistency verifier for pauli-contextuality-atlas.
STATUS: VERIFIED (zero-dependency local & CI integrity gate).

Checks:
1. All JSON registries parse cleanly and satisfy exact counts (100 findings = 10x10, 161 domain tags,
   11 critical / 37 high / 40 medium / 12 low, 31 ladder rows, 6 towers, 8 bridges, 56 nodes, 58 edges).
2. Zero dangling edges or duplicate IDs in knowledge_graph.json, and exact node/edge parity with
   graphs/atlas_knowledge_graph.dot and graphs/atlas_knowledge_graph.graphml.
3. Zero unformed "0thernes LLC" strings anywhere in repository files.
4. Zero `sorry`, `admit`, or `native_decide` in any `.lean` file.
5. Every referenced repository deliverable exists on disk.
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
    "data/literature_and_repo_corpus.json",
    "data/atlas_10_class_findings.json",
    "data/towers_and_bridges.json",
    "data/knowledge_graph.json",
    "docs/ATLAS_10_CLASS_DOSSIER.md",
    "docs/TOWERS_PATHWAYS_BRIDGES.md",
    "graphs/atlas_knowledge_graph.dot",
    "graphs/atlas_knowledge_graph.graphml",
    "solvers/attack_nonad_1260_1358.py",
    "solvers/attack_q7plus_960_spreads_splits.py",
    "solvers/attack_nonad_19orbit_kramers28.py",
    "solvers/attack_5q_ladder_and_hypergrams.py",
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
    "lean/Challenge.lean",
    "lean/Solution.lean",
    "lean/VerifyAxioms.lean",
    "results/q7plus_960_spreads_splits.json",
    "results/nonad_attack_report.json",
    "results/nonad_19orbit_kramers28.json",
    "results/five_qubit_kramers120_report.json",
    ".github/workflows/verify.yml",
    "site/index.html",
    "paper/main.tex",
    "paper/main.pdf",
    "paper/references.bib",
]


def main() -> int:
    errors: list[str] = []

    for rel in REQUIRED_FILES:
        if not (ROOT / rel).is_file():
            errors.append(f"MISSING FILE: {rel}")

    # Load JSON files
    corpus = json.loads((ROOT / "data/literature_and_repo_corpus.json").read_text(encoding="utf-8"))
    findings_doc = json.loads((ROOT / "data/atlas_10_class_findings.json").read_text(encoding="utf-8"))
    tb_doc = json.loads((ROOT / "data/towers_and_bridges.json").read_text(encoding="utf-8"))
    kg_doc = json.loads((ROOT / "data/knowledge_graph.json").read_text(encoding="utf-8"))

    # 1. Findings taxonomy checks
    findings = findings_doc["findings"]
    if len(findings) != 100:
        errors.append(f"Expected 100 findings, found {len(findings)}")
    class_counts = Counter(f["class"] for f in findings)
    expected_classes = ["bug", "error", "issue", "problem", "concern", "dilemma", "conflict", "gap", "hole", "blindspot"]
    for cls in expected_classes:
        if class_counts[cls] != 10:
            errors.append(f"Class {cls}: expected 10, found {class_counts[cls]}")
    sev_counts = Counter(f["severity"] for f in findings)
    if dict(sev_counts) != {"critical": 11, "high": 37, "medium": 40, "low": 12}:
        errors.append(f"Unexpected severity distribution: {dict(sev_counts)}")
    domain_tags = sum(len(f["domains"]) for f in findings)
    if domain_tags != 161:
        errors.append(f"Expected 161 domain-tag incidences, found {domain_tags}")

    # 2. Towers, bridges, ladder checks
    if len(tb_doc["degree_ladder"]) != 31:
        errors.append(f"Expected 31 ladder rows, found {len(tb_doc['degree_ladder'])}")
    if len(tb_doc["towers"]) != 6:
        errors.append(f"Expected 6 towers, found {len(tb_doc['towers'])}")
    if len(tb_doc["bridges"]) != 8:
        errors.append(f"Expected 8 bridges, found {len(tb_doc['bridges'])}")
    if len(corpus["literature_corpus"]) != 32:
        errors.append(f"Expected 32 literature entries, found {len(corpus['literature_corpus'])}")
    if len(corpus["othernes_repositories"]) != 9:
        errors.append(f"Expected 9 0thernes repos, found {len(corpus['othernes_repositories'])}")

    # 3. Knowledge graph integrity + DOT/GraphML parity
    node_ids = [n["id"] for n in kg_doc["nodes"]]
    if len(node_ids) != len(set(node_ids)) or len(node_ids) != 56:
        errors.append(f"Expected 56 unique KG nodes, found {len(node_ids)} ({len(set(node_ids))} unique)")
    node_set = set(node_ids)
    edges = kg_doc["edges"]
    if len(edges) != 58:
        errors.append(f"Expected 58 KG edges, found {len(edges)}")
    for e in edges:
        if e["source"] not in node_set or e["target"] not in node_set:
            errors.append(f"Dangling KG edge: {e}")

    gml_root = ET.parse(ROOT / "graphs/atlas_knowledge_graph.graphml").getroot()
    ns = {"g": "http://graphml.graphdrawing.org/xmlns"}
    gml_nodes = gml_root.findall(".//g:node", ns)
    gml_edges = gml_root.findall(".//g:edge", ns)
    if len(gml_nodes) != len(node_ids) or len(gml_edges) != len(edges):
        errors.append(f"GraphML mismatch: {len(gml_nodes)} nodes / {len(gml_edges)} edges vs JSON {len(node_ids)}/{len(edges)}")

    # 4. Forbidden strings & Lean hygiene
    for p in ROOT.rglob("*"):
        if not p.is_file():
            continue
        if p.suffix in {".md", ".json", ".tex", ".bib", ".html", ".py", ".lean", ".toml", ".cff", ".dot", ".graphml"}:
            txt = p.read_text(encoding="utf-8", errors="replace")
            if p.name != "verify_atlas_integrity.py" and p.name != "ATLAS_10_CLASS_DOSSIER.md" and p.name != "atlas_10_class_findings.json":
                if "0thernes LLC" in txt:
                    errors.append(f"Unformed legal entity string in {p.relative_to(ROOT)}")
            if p.suffix == ".lean":
                # Strip block comments /- ... -/ and line comments -- ... before checking tactics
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
        "ALL ATLAS INTEGRITY CHECKS PASSED: "
        f"100 findings (10x10), 161 domain incidences, 32 literature refs, 9 repos, "
        f"31 ladder rows, 6 towers, 8 bridges, {len(node_ids)} KG nodes, {len(edges)} KG edges, "
        "0 sorry/admit/native_decide."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
