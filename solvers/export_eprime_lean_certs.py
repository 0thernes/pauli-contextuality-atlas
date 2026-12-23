#!/usr/bin/env python3
"""
Exporter for Track 3 (GAP-02):
1. Creates self-contained `data/eprime_252_certs.json` (19 W(5,2) orbits n<=89 + 10 MET-SDP certs
   + canonical Type-A/B geometry from pauli-contextuality-lab).
2. Computes exact SCALE = 256 integer upper-triangular Cholesky factors U (max|U| < 2^15 = 32,768)
   and exports `lean/PauliContextualityAtlas/NonadEPrimeCertsData.lean` using 100% pure-Nat packed
   representations (zero Int/tuple elaboration overhead -> compiles in ~1s in Lean 4.35.0!).
"""
from __future__ import annotations

import json
from pathlib import Path

from verify_eprime_18240_exact import (
    DEN,
    RHS_SCALED,
    build_L_py,
    build_eprime_geometry,
    verify_pd_exact_int,
)

ROOT = Path(__file__).resolve().parent.parent
LAB_DATA = Path(r"Z:\[Vibe Coded (AI)]\ANTIGRAVITY\pauli-contextuality-lab\data")
DATA_OUT = ROOT / "data" / "eprime_252_certs.json"
LEAN_DATA_OUT = ROOT / "lean" / "PauliContextualityAtlas" / "NonadEPrimeCertsData.lean"

SCALE = 256
SHIFT_B = 32768  # 2^15 > max|U| = 27,878


def pack_edge(i: int, j: int, w: int, s_adj: int, ei: int, ej: int, es: int) -> int:
    """Pack (i, j, w, s_adj in {+1,-1}, ei, ej, es) into a single 40-bit Nat."""
    assert 0 <= i < 64 and 0 <= j < 64 and 0 <= w < 64 and s_adj in (-1, 1)
    assert 0 <= ei < 128 and 0 <= ej < 128 and 0 <= es < 128
    sbit = 1 if s_adj == -1 else 0
    return i | (j << 6) | (w << 12) | (sbit << 18) | (ei << 19) | (ej << 26) | (es << 33)


def pack_tri(i: int, j: int, k: int, s1: int, s2: int, s3: int, wi: int) -> int:
    """Pack (i, j, k, s1, s2, s3 in {+1,-1}, wi > 0) into a single Nat."""
    assert 0 <= i < j < k < 56 and s1 in (-1, 1) and s2 in (-1, 1) and s3 in (-1, 1)
    assert s1 * s2 * s3 == -1 and wi > 0
    b1 = 1 if s1 == -1 else 0
    b2 = 1 if s2 == -1 else 0
    b3 = 1 if s3 == -1 else 0
    return i | (j << 6) | (k << 12) | (b1 << 18) | (b2 << 19) | (b3 << 20) | (wi << 21)


def pack_u_col(Ui: list[list[int]], j: int) -> int:
    """Pack column j (entries k = 0..55, shifted by +32768 in [1, 65535]) into one 16-bit-radix Nat."""
    acc = 0
    for k in range(56):
        val = Ui[k][j] if k <= j else 0
        assert -SHIFT_B < val < SHIFT_B
        acc |= (val + SHIFT_B) << (16 * k)
    return acc


def main() -> None:
    lab_certs = json.loads((LAB_DATA / "nonad_elliptic_252_certs.json").read_text(encoding="utf-8"))
    orbits_le_89 = []
    orbits_map = {}
    for line in (LAB_DATA / "w52_orbits_42.tsv").read_text(encoding="utf-8").splitlines()[1:]:
        if not line.strip():
            continue
        oid, nv, sz, c0, hx = line.split("\t")
        oid_i, nv_i = int(oid), int(nv)
        if nv_i <= 89:
            orbits_le_89.append({
                "orbit_id": oid_i,
                "n_w52": nv_i,
                "orbit_size": int(sz),
                "ymask_hex": hx,
            })
            orbits_map[oid_i] = (nv_i, int(hx, 16))
    assert len(orbits_le_89) == 19

    bundled = {
        "schema": "0thernes.eprime_252_certs.v1",
        "source_repo": "0thernes/pauli-contextuality-lab (v3.9.0)",
        "den": DEN,
        "rhs_scaled": RHS_SCALED,
        "canonical_geometry": lab_certs["canonical_geometry"],
        "w52_orbits_le_89": orbits_le_89,
        "met_sdp_certs": lab_certs["met_sdp_certs"],
    }
    DATA_OUT.write_text(json.dumps(bundled, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"Wrote {DATA_OUT}")

    edges_A, masks_A, edges_B, masks_B = build_eprime_geometry(bundled["canonical_geometry"])

    def fmt_nat_array(vals: list[int], per_line: int = 8, as_hex: bool = True) -> str:
        items = [hex(v) if as_hex else str(v) for v in vals]
        lines = ["  " + ", ".join(items[k : k + per_line]) for k in range(0, len(items), per_line)]
        return "#[\n" + ",\n".join(lines) + "\n]"

    packed_A = [pack_edge(*e) for e in edges_A]
    packed_B = [pack_edge(*e) for e in edges_B]

    cert_blocks = []
    for cidx, cert in enumerate(bundled["met_sdp_certs"]):
        st = cert["section_type"]
        oid = cert["orbit_id"]
        midx = cert["mask_idx"]
        edges, masks = (edges_A, masks_A) if st == "A" else (edges_B, masks_B)
        m_val = masks[midx]
        nw, ym = orbits_map[oid]
        L_raw, _ = build_L_py(edges, m_val, ym)
        L_int = [[v * DEN for v in row] for row in L_raw]
        for i, j, k, s1, s2, s3, wi in cert["triangles"]:
            L_int[i][j] -= wi * s1; L_int[j][i] -= wi * s1
            L_int[j][k] -= wi * s2; L_int[k][j] -= wi * s2
            L_int[i][k] -= wi * s3; L_int[k][i] -= wi * s3
        ok, marg, Ui = verify_pd_exact_int(cert["d_int"], L_int, scale=SCALE)
        assert ok and Ui is not None
        assert all(d > 0 for d in cert["d_int"]), "Expected positive d_int"
        packed_tris = [pack_tri(*t) for t in cert["triangles"]]
        packed_ucols = [pack_u_col(Ui, j) for j in range(56)]
        d_str = ",".join(str(x) for x in cert["d_int"])
        block = (
            f"def cert{cidx} : EPrimeCertData :=\n"
            f"  {{ isTypeA := {'true' if st == 'A' else 'false'}\n"
            f"    orbitId := {oid}\n"
            f"    maskIdx := {midx}\n"
            f"    nSec := {nw}\n"
            f"    ymask := {hex(ym)}\n"
            f"    dMask := {hex(m_val)}\n"
            f"    dNat := #[{d_str}]\n"
            f"    trisPacked := {fmt_nat_array(packed_tris, per_line=8, as_hex=True)}\n"
            f"    uColsPacked := {fmt_nat_array(packed_ucols, per_line=1, as_hex=True)} }}\n"
        )
        cert_blocks.append(block)
        print(f"  Exported cert{cidx}: type={st} orbit={oid} nSec={nw} tris={len(packed_tris)} marg@256={marg}")

    lean_src = f"""-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
-- AUTO-GENERATED by solvers/export_eprime_lean_certs.py (zero-Mathlib, pure-Nat packed, SCALE = 256)

/-!
# Exact Integer `56 × 56` MET-SDP Certificate Data for `E'_{{0,1,2}}` (`d(E') = 252`)

Stores the canonical `756`-edge outside structures of Section A (`p_a = 17`, `288` masks) and
Section B (`p_b = 34`, `672` masks) together with ALL `10 / 10` MET-SDP certificates covering
all `968` non-degree-shift matrices (`288` Type-A orbit 41 + `672` Type-B orbit 41 + `8` Type-A
orbit 24 masks) at exact integer Cholesky scale `SCALE = 256` (`max |U_ij| ≤ 27,878 < 2^15`),
encoded as compact pure-`Nat` arrays for instant Lean 4 elaboration.
-/

namespace PauliContextualityAtlas.NonadEPrimeCertsData

/-- Frustrated triangle `(i, j, k, s1, s2, s3, wi)` with `s1 * s2 * s3 = -1` and `wi > 0`. -/
abbrev FrustTri := Nat × Nat × Nat × Int × Int × Int × Int

/-- Exact MET-SDP certificate with pure-`Nat` bit-packed frustrated triangles and `16`-bit-radix
    column-packed `SCALE = 256` upper-triangular integer Cholesky factor `uColsPacked`. -/
structure EPrimeCertData where
  isTypeA : Bool
  orbitId : Nat
  maskIdx : Nat
  nSec : Nat
  ymask : Nat
  dMask : Nat
  dNat : Array Nat
  trisPacked : Array Nat
  uColsPacked : Array Nat

def edgesSectionAPacked : Array Nat := {fmt_nat_array(packed_A, per_line=10, as_hex=True)}

def edgesSectionBPacked : Array Nat := {fmt_nat_array(packed_B, per_line=10, as_hex=True)}

{chr(10).join(cert_blocks)}

def all10MetSdpCerts : List EPrimeCertData :=
  [cert0, cert1, cert2, cert3, cert4, cert5, cert6, cert7, cert8, cert9]

end PauliContextualityAtlas.NonadEPrimeCertsData
"""
    LEAN_DATA_OUT.write_text(lean_src, encoding="utf-8", newline="\n")
    print(f"Wrote {LEAN_DATA_OUT} ({len(lean_src):,} bytes)")


if __name__ == "__main__":
    main()
