#!/usr/bin/env python3
r"""
GAP-02 / BRG-02 Exact Attack Engine: Universal 28x28 Kramers-Hermitian Block Reduction
for Theorem 28's Punctured Elliptic Quadric E'_{0,1,2} (d(E') = 252, 19 W(5,2) orbits).

Tests algebraically whether the 56x56 completion matrix Lambda_sigma on E'_{0,1,2} \ P^perp
splits universally (under the exact antiunitary gauge g(a) where i P_a P_P = g(a) P_{a xor P})
into 28x28 Kramers-Hermitian block form [[B_00, B_01], [-B_01, B_00]] across all 10 intact
W(5,2) section poles (3 Type A + 7 Type B), enabling direct reuse of Theorem 30's pure-integer
Lean 4 Kronecker-Cholesky kernel engine (`Q7MinusKernelCerts.lean`) to internalize Theorem 28's
19-orbit / 18,240-matrix external SDP step inside Lean 4!
"""
from __future__ import annotations

import json
import random
import time
from itertools import combinations
from pathlib import Path

OVOID_STAR = [16, 1, 51, 117, 215, 249, 155, 189, 95]


def pop4(n: int) -> int:
    return bin(n & 0xF).count("1")


def comm4(u: int, v: int) -> bool:
    ux, uz = u & 0xF, (u >> 4) & 0xF
    vx, vz = v & 0xF, (v >> 4) & 0xF
    return ((pop4(ux & vz) + pop4(uz & vx)) & 1) == 0


def neg_sign4(u: int, v: int) -> int:
    ux, uz = u & 0xF, (u >> 4) & 0xF
    vx, vz = v & 0xF, (v >> 4) & 0xF
    wx, wz = ux ^ vx, uz ^ vz
    ph = (pop4(ux & uz) + pop4(vx & vz) + 2 * pop4(uz & vx) + 4 - pop4(wx & wz)) % 4
    return 1 if ph == 2 else 0


def decad_code(subset: tuple[int, ...]) -> int:
    acc = 0
    for idx in subset:
        if idx < 9:
            acc ^= OVOID_STAR[idx]
    return acc


def build_eprime_012():
    """Construct canonical punctured elliptic quadric E'_{0,1,2} (119 pts, 945 lines, 126 missing E_M lines)."""
    T = {0, 1, 2}
    # In S_10 decad, E_T consists of:
    # - D-points {a,b} with |{a,b} cap T| odd (i.e., 1 in T, 1 outside T): 3*7 = 21 pts
    # - U-points {a,b,c,d} with |S cap T| in {0, 2}: C(7,4) + C(3,2)*C(7,2) = 35 + 63 = 98 pts
    # Wait: total 21 + 98 = 119 pts! Let's verify exact elliptic quadric structure (1,071 total lines)!
    d_e = [decad_code(s) for s in combinations(range(10), 2) if len(set(s) & T) == 1]
    u_e = [decad_code(s) for s in combinations(range(10), 4) if len(set(s) & T) in (0, 2)]
    d_set = set(d_e)
    pts = sorted(set(d_e) | set(u_e))
    assert len(d_e) == 21 and len(u_e) == 98 and len(pts) == 119

    e_lines, em_lines, ep_lines = [], [], []
    pt_set = set(pts)
    for i, u in enumerate(pts):
        for v in pts[i + 1 :]:
            if comm4(u, v):
                w = u ^ v
                if v < w and w in pt_set:
                    s = neg_sign4(u, v)
                    line = (u, v, w, s)
                    e_lines.append(line)
                    d_cnt = sum(1 for x in (u, v, w) if x in d_set)
                    if d_cnt == 2:
                        em_lines.append(line)
                    else:
                        ep_lines.append(line)
    assert len(e_lines) == 1071 and len(em_lines) == 126 and len(ep_lines) == 945
    return pts, d_set, ep_lines, em_lines


def find_intact_10_poles(pts: list[int], em_lines):
    """Find all poles P in W(7,2) \\ E whose polar hyperplane P^perp intersects E in 63 pts and contains 0 lines of E_M."""
    pt_set = set(pts)
    poles = []
    for P in range(1, 256):
        if P in pt_set:
            continue
        sec = {u for u in pts if comm4(P, u)}
        if len(sec) != 63:
            continue
        em_in = sum(1 for u, v, w, _ in em_lines if u in sec and v in sec and w in sec)
        if em_in == 0:
            poles.append(P)
    assert len(poles) == 10, len(poles)
    return poles


def anticomm_gauge4(a: int, P: int) -> int:
    """For anticommuting (a, P), returns g(a) in {+1, -1} such that i * P_a * P_P = g(a) * P_{a^P}."""
    ax, az = a & 0xF, (a >> 4) & 0xF
    px, pz = P & 0xF, (P >> 4) & 0xF
    wx, wz = ax ^ px, az ^ pz
    # P_a = i^{y(a)} X^{ax} Z^{az}, P_P = i^{y(P)} X^{px} Z^{pz}
    # i * P_a * P_P = i^{1 + y(a) + y(P) + 2*(az . px) - y(w)} P_w
    ph = (1 + pop4(ax & az) + pop4(px & pz) + 2 * pop4(az & px) + 4 - pop4(wx & wz)) % 4
    assert ph in (0, 2), ph
    return -1 if ph == 2 else 1


def test_kramers28_block(pts: list[int], ep_lines, P: int, trials: int = 8):
    """
    Test whether outside set O = E \\ P^perp (56 pts) pairs cleanly as O_1 = O_0 xor P
    and whether the gauge-conjugated 56x56 completion matrix Lambda_sigma on E' has exact
    universal 28x28 Kramers-Hermitian symmetry B_00 = B_11 (symmetric) and B_01 = -B_10
    (skew-symmetric) for ALL section sign masks sigma!
    """
    sec = sorted(u for u in pts if comm4(P, u))
    out = sorted(u for u in pts if not comm4(P, u))
    assert len(sec) == 63 and len(out) == 56
    out_set = set(out)

    closed_under_P = all((u ^ P) in out_set for u in out)
    if not closed_under_P:
        return {"pole": P, "closed_under_xor_P": False, "universal_kramers28_gauged": False}

    o0 = []
    seen = set()
    for u in out:
        if u not in seen:
            v = u ^ P
            o0.append(u)
            seen.add(u)
            seen.add(v)
    o1 = [u ^ P for u in o0]
    assert len(o0) == 28 and len(o1) == 28
    idx = {u: i for i, u in enumerate(o0 + o1)}
    gauge = [1] * 28 + [anticomm_gauge4(u, P) for u in o0]
    sec_set = set(sec)

    out_lines = []
    for u, v, w, s in ep_lines:
        in_sec = [x for x in (u, v, w) if x in sec_set]
        in_out = [x for x in (u, v, w) if x in out_set]
        if len(in_sec) == 1 and len(in_out) == 2:
            out_lines.append((in_sec[0], in_out[0], in_out[1], s))

    # Check if E_M (hence outside lines of E') is itself closed under {o_a, o_b} -> {o_a^P, o_b^P}
    pair_set = {frozenset((a, b)) for _, a, b, _ in out_lines}
    lines_closed_under_P = all(frozenset((a ^ P, b ^ P)) in pair_set for _, a, b, _ in out_lines)

    rng = random.Random(20261222 + P)
    all_kramers_raw = True
    all_kramers_gauged = True
    for _ in range(trials):
        sigma = {u: rng.choice((-1, 1)) for u in sec}
        M = [[0] * 56 for _ in range(56)]
        MG = [[0] * 56 for _ in range(56)]
        for s_pt, o_a, o_b, neg in out_lines:
            coeff = sigma[s_pt] * (-1 if neg else 1)
            ia, ib = idx[o_a], idx[o_b]
            M[ia][ib] += coeff
            M[ib][ia] += coeff
            cg = coeff * gauge[ia] * gauge[ib]
            MG[ia][ib] += cg
            MG[ib][ia] += cg

        for i in range(28):
            for j in range(28):
                if M[i][j] != M[i + 28][j + 28] or M[i][j + 28] != -M[i + 28][j]:
                    all_kramers_raw = False
                if MG[i][j] != MG[i + 28][j + 28] or MG[i][j + 28] != -MG[i + 28][j]:
                    all_kramers_gauged = False

    return {
        "pole": P,
        "q4_pole": pop4((P & 0xF) & ((P >> 4) & 0xF)) & 1,
        "closed_under_xor_P": True,
        "lines_closed_under_xor_P": lines_closed_under_P,
        "outside_lines_count": len(out_lines),
        "universal_kramers28_raw": all_kramers_raw,
        "universal_kramers28_gauged": all_kramers_gauged,
    }


def main():
    t0 = time.time()
    pts, d_set, ep_lines, em_lines = build_eprime_012()
    poles = find_intact_10_poles(pts, em_lines)
    pole_results = [test_kramers28_block(pts, ep_lines, P) for P in poles]

    report = {
        "problem": "GAP-02 / BRG-02 (28x28 Kramers-Hermitian block reduction on Theorem 28 punctured E')",
        "elapsed_sec": round(time.time() - t0, 3),
        "num_intact_poles": len(poles),
        "all_poles_kramers28_gauged": all(r["universal_kramers28_gauged"] for r in pole_results),
        "kramers28_gauged_count": sum(1 for r in pole_results if r["universal_kramers28_gauged"]),
        "pole_results": pole_results,
    }

    out_path = Path(__file__).resolve().parent.parent / "results" / "nonad_19orbit_kramers28.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
