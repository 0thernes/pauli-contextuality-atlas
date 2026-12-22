#!/usr/bin/env python3
"""
PRB-03 / BLD-07 / BRG-04 Exact Attack Engine: Complete 960+960 Spread Balanced 2+2 Split Taxonomy of Q+(7,2).
STATUS: VERIFIED (PRB-03 CLOSED -> results/q7plus_960_spreads_splits.json & SpreadSplitsTriality.lean [propext]).

Background:
- Theorem 27 / QCB-008 classified all 960 ovoids (9-point sets) of Q+(7,2) under the 3 balanced 2+2
  qubit splits (01|23, 02|13, 03|12), discovering 13 B_4-orbits and the Zero-Two Gap [760, 192, 0, 8].
- Under D_4 triality, the 135 points of Q+(7,2) dualize to 135 Latin PG(3,2) solids and 135 Greek
  PG(3,2) solids; the 960 ovoids dualize to 960 Latin spreads and 960 Greek spreads (each a partition
  of all 135 points of Q+(7,2) into 9 pairwise-disjoint 15-point solids).
- Theorem 23 proved Pauli contextuality BREAKS D_4 triality: d(Q+ \\ S) = 210 != 252 = d(Q+ \\ O).
- This script enumerates ALL 960 Latin spreads and ALL 960 Greek spreads exhaustively and classifies
  their balanced 2+2 qubit split projections to resolve PRB-03: does the Zero-Two Gap survive or break
  under D_4 triality?
"""
from __future__ import annotations

import json
import time
from collections import Counter
from pathlib import Path


def pop4(n: int) -> int:
    return bin(n & 0xF).count("1")


def comm4(u: int, v: int) -> bool:
    ux, uz = u & 0xF, (u >> 4) & 0xF
    vx, vz = v & 0xF, (v >> 4) & 0xF
    return ((pop4(ux & vz) + pop4(uz & vx)) & 1) == 0


def is_real4(u: int) -> bool:
    return (pop4((u & 0xF) & ((u >> 4) & 0xF)) & 1) == 0


def enumerate_q7plus_solids():
    """Enumerate all 270 totally isotropic PG(3,2) solids (15 pts each) on Q+(7,2), split into 135 Latin + 135 Greek."""
    pts = [u for u in range(1, 256) if is_real4(u)]
    assert len(pts) == 135
    pt_set = set(pts)
    adj = {u: {v for v in pts if v != u and comm4(u, v)} for u in pts}

    # Find all maximal isotropic 4-spaces (solids): recursively pick 4 independent generators
    solids_set: set[frozenset[int]] = set()

    for a in pts:
        cand_b = [b for b in adj[a] if b > a]
        for b in cand_b:
            ab = a ^ b
            if ab not in pt_set:
                continue
            cand_c = [c for c in (adj[a] & adj[b]) if c > b and c != ab]
            for c in cand_c:
                ac, bc, abc = a ^ c, b ^ c, ab ^ c
                if ac not in pt_set or bc not in pt_set or abc not in pt_set:
                    continue
                plane = {a, b, ab, c, ac, bc, abc}
                cand_d = [d for d in (adj[a] & adj[b] & adj[c]) if d > c and d not in plane]
                for d in cand_d:
                    solid = frozenset(plane | {d} | {x ^ d for x in plane})
                    if len(solid) == 15 and solid <= pt_set:
                        solids_set.add(solid)

    solids = sorted(solids_set, key=lambda s: tuple(sorted(s)))
    assert len(solids) == 270, f"Expected 270 solids, got {len(solids)}"

    # Partition into Latin (family 0) and Greek (family 1):
    # Two distinct solids in the SAME family intersect in 0 or 3 points (even intersection mod 2 -> 0 or 3; wait:
    # 0 is even, 3 is odd; actually in Q+(7,2) two solids in the same family intersect in dim -1 (0 pts) or dim 1 (3 pts),
    # while opposite families intersect in dim 0 (1 pt) or dim 2 (7 pts)! So |S1 ∩ S2| in {0, 3} iff SAME family!).
    s0 = solids[0]
    latin = [s for s in solids if len(s & s0) in (0, 3, 15)]
    greek = [s for s in solids if len(s & s0) in (1, 7)]
    assert len(latin) == 135 and len(greek) == 135
    return pts, latin, greek


def enumerate_spreads(family_solids: list[frozenset[int]], pts: list[int]) -> list[tuple[int, ...]]:
    """Exact backtracking (Algorithm X style) to enumerate all 960 spreads of 9 pairwise-disjoint solids."""
    pt_idx = {p: i for i, p in enumerate(pts)}
    masks = []
    pt_to_solids: list[list[int]] = [[] for _ in range(135)]
    for si, s in enumerate(family_solids):
        m = 0
        for p in s:
            idx = pt_idx[p]
            m |= 1 << idx
            pt_to_solids[idx].append(si)
        masks.append(m)

    full_mask = (1 << 135) - 1
    spreads: list[tuple[int, ...]] = []

    def backtrack(covered: int, chosen: list[int]):
        if covered == full_mask:
            spreads.append(tuple(sorted(chosen)))
            return
        # Pick uncovered point with minimum branching (MRV)
        uncovered = full_mask ^ covered
        # Lowest set bit is already uniform by symmetry, pick MRV for speed
        best_pt = -1
        best_cands = None
        tmp = uncovered
        while tmp:
            lsb = tmp & -tmp
            p = lsb.bit_length() - 1
            cands = [si for si in pt_to_solids[p] if (masks[si] & covered) == 0]
            if not cands:
                return
            if best_cands is None or len(cands) < len(best_cands):
                best_pt = p
                best_cands = cands
                if len(best_cands) == 1:
                    break
            tmp ^= lsb

        for si in best_cands:
            chosen.append(si)
            backtrack(covered | masks[si], chosen)
            chosen.pop()

    backtrack(0, [])
    return spreads


def project_code(u: int, qubits: tuple[int, int]) -> int:
    """Project 4-qubit Pauli code u onto a 2-qubit subset (returns 4-bit code in 0..15)."""
    # Slot s in {0,1,2,3} uses bit (3-s) in low nibble (X) and bit (4 + 3-s) in high nibble (Z)
    x_out = 0
    z_out = 0
    for out_pos, q in enumerate(qubits):
        shift = 3 - q
        xb = (u >> shift) & 1
        zb = (u >> (4 + shift)) & 1
        x_out |= xb << (1 - out_pos)
        z_out |= zb << (1 - out_pos)
    return x_out | (z_out << 2)


def comm2(a: int, b: int) -> bool:
    ax, az = a & 3, (a >> 2) & 3
    bx, bz = b & 3, (b >> 2) & 3
    return ((bin(ax & bz).count("1") + bin(az & bx).count("1")) & 1) == 0


def solid_split_type(solid: frozenset[int], left_q: tuple[int, int], right_q: tuple[int, int]) -> str:
    """
    Classify how a 15-point PG(3,2) solid projects onto a 2+2 bipartition:
    - 'DOILY_ISO': projects bijectively onto all 15 nonzero points of W_L(3,2) and W_R(3,2) (symplectic bijection!)
    - 'RANK3_L_R': projects onto 7-point subspaces (1-pt kernel on each side)
    - 'PRODUCT_3x3': decomposes cleanly as a 2-qubit stabilizer x 2-qubit stabilizer (kernel size 3 on each side, 3*3+3+3=15!)
    """
    l_proj = {project_code(u, left_q) for u in solid} - {0}
    r_proj = {project_code(u, right_q) for u in solid} - {0}
    kl = sum(1 for u in solid if project_code(u, right_q) == 0)
    kr = sum(1 for u in solid if project_code(u, left_q) == 0)
    if len(l_proj) == 15 and len(r_proj) == 15:
        return "DOILY_15_15"
    if len(l_proj) == 7 and len(r_proj) == 7:
        return "HYPERPLANE_7_7"
    if len(l_proj) == 3 and len(r_proj) == 3:
        return "PRODUCT_3_3"
    return f"OTHER_{len(l_proj)}_{len(r_proj)}_{kl}_{kr}"


def analyze_spreads(name: str, spreads: list[tuple[int, ...]], solids: list[frozenset[int]]):
    splits = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
    # Precompute solid split type for all 135 solids x 3 splits
    stype = [[solid_split_type(s, lq, rq) for lq, rq in splits] for s in solids]
    solid_type_counts = [dict(Counter(stype[si][k] for si in range(len(solids)))) for k in range(3)]

    # For each spread, compute its signature across each of the 3 splits
    per_split_hist = Counter()
    triple_signature_hist = Counter()
    zero_product_count_hist = Counter()  # How many of the 3 splits have ZERO product solids (purely entangled/nonlocal spread!)
    all_doily_count_hist = Counter()     # How many of the 3 splits consist of 9 pure DOILY_15_15 solids

    for sp in spreads:
        sigs = []
        n_zero_prod = 0
        n_all_doily = 0
        for k in range(3):
            c = Counter(stype[si][k] for si in sp)
            sig = (c.get("DOILY_15_15", 0), c.get("HYPERPLANE_7_7", 0), c.get("PRODUCT_3_3", 0))
            sigs.append(sig)
            per_split_hist[sig] += 1
            if sig[2] == 0:
                n_zero_prod += 1
            if sig[0] == 9:
                n_all_doily += 1
        triple_signature_hist[tuple(sorted(sigs))] += 1
        zero_product_count_hist[n_zero_prod] += 1
        all_doily_count_hist[n_all_doily] += 1

    return {
        "family": name,
        "spread_count": len(spreads),
        "solid_split_type_counts": solid_type_counts,
        "per_split_histogram_D_H_P": {str(k): v for k, v in sorted(per_split_hist.items())},
        "triple_sorted_signature_histogram": {str(k): v for k, v in sorted(triple_signature_hist.items())},
        "splits_with_zero_product_solids_histogram": dict(sorted(zero_product_count_hist.items())),
        "splits_with_9_doily_solids_histogram": dict(sorted(all_doily_count_hist.items())),
    }


def main():
    t0 = time.time()
    pts, latin, greek = enumerate_q7plus_solids()
    latin_spreads = enumerate_spreads(latin, pts)
    greek_spreads = enumerate_spreads(greek, pts)
    assert len(latin_spreads) == 960, len(latin_spreads)
    assert len(greek_spreads) == 960, len(greek_spreads)

    report = {
        "problem": "PRB-03 (Complete 960+960 Spread Balanced 2+2 Split Taxonomy of Q+(7,2))",
        "elapsed_sec": round(time.time() - t0, 3),
        "latin": analyze_spreads("Latin", latin_spreads, latin),
        "greek": analyze_spreads("Greek", greek_spreads, greek),
    }

    out_path = Path(__file__).resolve().parent.parent / "results" / "q7plus_960_spreads_splits.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
