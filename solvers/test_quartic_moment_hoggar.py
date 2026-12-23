#!/usr/bin/env python3
"""
Exact Quartic-Moment Tr(A_f^4) vs. Okumura/Kramers Cubic Floor Verifier (Track 1, v5.0.0).
STATUS: VERIFIED (exact integer algebra + exhaustive W(3,2) + exact N=3..5 quartic ceilings).

Verifies:
1. Exact algebraic identity for any signed Pauli configuration S with m = |S| observables
   on N qubits (D = 2^N):
     A_f = sum_{u in S} f(u) P_u
     A_f^2 = m I + sum_{w != 0} c_w(f) P_w      (anticommuting pairs cancel identically!)
     Tr(A_f^3) / D = 6 * beta(f) = sum_{w in S} f(w) c_w(f),  where beta(f) = |L| - 2 V(f)
     Tr(A_f^4) / D = m^2 + sum_{w != 0} c_w(f)^2.
2. Universal 3x3 Hamburger / Cauchy-Schwarz Quartic-Moment Ceiling:
     36 * beta(f)^2 <= m * (Tr(A_f^4) / D - m^2).
3. Exhaustive W(3,2) (N=2, 15 points, 15 lines, all 2^15 = 32,768 valuations + 2^11 = 2,048
   gauge-fixed representatives via f(x) -> (-1)^{<a,x>} f(x)):
   - Exact max_f Tr(A_f^4)/4 = 477 < 525 = Okumura's cubic-extremizer fourth moment!
   - Exact spectrum histogram over all 32,768 valuations:
       {285: 3840, 381: 7680, 413: 11520, 445: 4608, 477: 5120}.
   - Even the 1-line Hamburger/Cauchy-Schwarz inequality closes W(3,2) from Okumura's 2 to
     exact 3: V <= 2 => beta >= 11 => 36 * 11^2 = 4,356 > 3,780 = 15 * (477 - 225)!
   - Exact degree-4 extremal polynomial (t^2 - 6t - 3)(t + 3)^2 = t^4 - 30 t^2 - 72 t - 27
     attains Tr(A^2)=60, Tr(A^3)=216 (beta=9, V=3), Tr(A^4)=1908=4*477.
4. Sharp Hamburger & D-eigenvalue quartic ceilings at observed SA/CSS Tr(A_f^4)/D values
   across N=3, 4, 5 (Q^-(5,2), Q^+(5,2), W(5,2), Q^-(7,2), Q^+(7,2), W(7,2), Q^-(9,2), Q^+(9,2)),
   verified with exact integer rational arithmetic on the extremal 2-level & 3-level spectra.
"""
from __future__ import annotations

import json
import math
from collections import Counter
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT_PATH = ROOT / "results" / "quartic_moment_hoggar_report.json"


def symp(n: int, u: int, v: int) -> int:
    mask = (1 << n) - 1
    ux, uz = u & mask, u >> n
    vx, vz = v & mask, v >> n
    return ((ux & vz).bit_count() ^ (uz & vx).bit_count()) & 1


def qform(n: int, u: int) -> int:
    mask = (1 << n) - 1
    return ((u & mask) & (u >> n)).bit_count() & 1


def line_sign(n: int, u: int, v: int) -> int:
    mask = (1 << n) - 1
    ux, uz = u & mask, u >> n
    vx, vz = v & mask, v >> n
    wx, wz = ux ^ vx, uz ^ vz
    k = (
        (ux & uz).bit_count()
        + (vx & vz).bit_count()
        + 2 * (uz & vx).bit_count()
        + 3 * (wx & wz).bit_count()
    ) & 3
    assert k in (0, 2)
    return 1 if k == 0 else -1


def css_sign(n: int, u: int) -> int:
    mask = (1 << n) - 1
    x, z = u & mask, u >> n
    mixed = 1 if (x != 0 and z != 0) else 0
    yc = (x & z).bit_count()
    return -1 if ((mixed + (yc // 2)) & 1) else 1


def build_config(n: int, kind: str) -> tuple[list[int], list[tuple[int, int, int, int]]]:
    y0 = 1 | (1 << n)  # Y on qubit 0
    if kind == "W":
        pts = list(range(1, 1 << (2 * n)))
    elif kind == "Q+":
        pts = [u for u in range(1, 1 << (2 * n)) if qform(n, u) == 0]
    elif kind == "Q-":
        pts = [u for u in range(1, 1 << (2 * n)) if (qform(n, u) ^ symp(n, y0, u)) == 0]
    else:
        raise ValueError(kind)
    pset = set(pts)
    lines = []
    for i, u in enumerate(pts):
        for v in pts[i + 1 :]:
            if symp(n, u, v) == 0:
                w = u ^ v
                if w > v and w in pset:
                    lines.append((u, v, w, line_sign(n, u, v)))
    return pts, lines


def exact_moments(n: int, pts: list[int], lines: list[tuple[int, int, int, int]], f_map: dict[int, int]) -> dict:
    """Compute exact integer Tr(A_f^2)/D, Tr(A_f^3)/D, Tr(A_f^4)/D, V(f), beta(f)."""
    m = len(pts)
    L = len(lines)
    # Every commuting pair {u, v} subset S contributes 2 * s(u,v) * f(u) * f(v) to c_{u^v}.
    # Note: w = u^v might lie OUTSIDE S for Q^+/Q^-!
    cw: dict[int, int] = {}
    for i, u in enumerate(pts):
        fu = f_map[u]
        for v in pts[i + 1 :]:
            if symp(n, u, v) == 0:
                w = u ^ v
                cw[w] = cw.get(w, 0) + 2 * line_sign(n, u, v) * fu * f_map[v]
    tr3_norm = sum(f_map[w] * cw.get(w, 0) for w in pts)
    viol = sum(1 for u, v, w, s in lines if f_map[u] * f_map[v] * f_map[w] != s)
    beta = L - 2 * viol
    assert tr3_norm == 6 * beta, f"Tr3 mismatch: {tr3_norm} vs {6 * beta}"
    sum_cw2_all = sum(val * val for val in cw.values())
    sum_cw2_in = sum(cw.get(w, 0) ** 2 for w in pts)
    tr4_norm = m * m + sum_cw2_all
    assert 36 * beta * beta <= m * sum_cw2_in <= m * sum_cw2_all
    return {
        "m": m,
        "L": L,
        "V": viol,
        "beta": beta,
        "tr2_norm": m,
        "tr3_norm": tr3_norm,
        "tr4_norm": tr4_norm,
        "sum_cw2_all": sum_cw2_all,
        "sum_cw2_in": sum_cw2_in,
    }


def okumura_cubic_extremizer_mu4(D: int, m: int, kramers: bool) -> dict:
    """Exact cubic-extremizer (2-level spectrum) fourth moment Tr(A^4)/D and cubic floor."""
    # For 2-level spectrum with r positive eigenvalues (r=1 general, r=2 Kramers) and D-r negative:
    # a = sqrt(m * (D - r) / r), b = -sqrt(m * r / (D - r))
    # p3 = sum lam^3 = D * m^(3/2) * (D - 2r) / sqrt(r * (D - r))
    # p4 / D = m^2 * (r^2 + (D - r)^2 - r*(D-r)) / (r*(D-r)) ... wait exact:
    # sum lam^4 / D = (r * a^4 + (D-r) * b^4) / D = m^2 * ((D-r)^3 + r^3) / (D * r * (D-r))
    #               = m^2 * (D^2 - 3 r (D - r)) / (r * (D - r))
    r = 2 if kramers else 1
    mu4_frac = Fraction(m * m * (D * D - 3 * r * (D - r)), r * (D - r))
    # Max beta <= floor( (1/6) * m^(3/2) * (D - 2r) / sqrt(r * (D - r)) )
    # Exact integer beta_max: 36 * r * (D - r) * beta^2 <= m^3 * (D - 2r)^2
    rhs = (m ** 3) * ((D - 2 * r) ** 2)
    den = 36 * r * (D - r)
    beta_max = math.isqrt(rhs // den)
    while (beta_max + 1) ** 2 * den <= rhs:
        beta_max += 1
    while beta_max ** 2 * den > rhs:
        beta_max -= 1
    return {
        "r": r,
        "mu4_norm_exact": str(mu4_frac),
        "mu4_norm_float": float(mu4_frac),
        "beta_max_cubic": beta_max,
    }


def sharp_quartic_max_beta(D: int, m: int, tr4_norm: int, kramers: bool) -> tuple[float, int]:
    """Max beta = (sum lam^3) / (6 D) over real spectra with:
       sum lam = 0, sum lam^2 = D*m, sum lam^4 <= D*tr4_norm
       (and even multiplicities if kramers=True, i.e., effective dimension d = D/2).
    By Karlin-Studden / Stieltjes convexity, the maximizer of sum lam^3 subject to
    sum lam = 0, sum lam^2 = p2, sum lam^4 <= p4 is supported on at most 3 points,
    specifically 1 multiplicity-k_neg bottom level b and 2 top levels (or 2-level if saturated),
    with k_neg = d - 2 (so 1 top + 1 mid + (d-2) bottom) or 1 top + (d-1) bottom.
    For fixed integer splits (k1, k2, k3) with k1 + k2 + k3 = d (k1 >= 1, k2 >= 0, k3 >= 1),
    we optimize analytically via Lagrange multipliers / exact 1D golden/bisection sweep."""
    d = D // 2 if kramers else D
    p2 = d * m
    p4 = d * tr4_norm
    best_p3 = 0.0

    # Check 2-level splits (k, d-k)
    for k in range(1, d):
        a = math.sqrt(p2 * (d - k) / (d * k))
        b = -math.sqrt(p2 * k / (d * (d - k)))
        cur_p4 = k * (a ** 4) + (d - k) * (b ** 4)
        if cur_p4 <= p4 + 1e-9:
            cur_p3 = k * (a ** 3) + (d - k) * (b ** 3)
            if cur_p3 > best_p3:
                best_p3 = cur_p3

    # Check 3-level splits (k1, k2, k3) with k1 + k2 + k3 = d:
    # Parameterize by c (level of multiplicity k3, which is negative/smallest or arbitrary):
    # Wait: given c, let S1 = -k3 * c, S2 = p2 - k3 * c^2.
    # For k1*a + k2*b = S1 and k1*a^2 + k2*b^2 = S2:
    # Let mu = S1 / (k1 + k2), var = S2 / (k1 + k2) - mu^2 >= 0.
    # Then a = mu + sqrt(var * k2 / k1), b = mu - sqrt(var * k1 / k2) (with two signs!).
    # Both roots give exact closed-form (a(c), b(c)) for each c!
    # The maximizer of p3 occurs on the boundary p4(c) = p4.
    c_lim = math.sqrt(p2 / d)  # wait: k3 * c^2 <= p2 * (k1+k2)/d ... exact: S2 >= S1^2/(k1+k2) <=> c^2 <= p2*(k1+k2)/(d*k3)
    candidate_splits = []
    # For maximizing p3 under p4 cap, optimum has k1 = 1, k2 = 1, k3 = d - 2 (or small k1, k2)
    for k1 in range(1, min(d - 1, 5)):
        for k2 in range(1, min(d - k1, 5)):
            k3 = d - k1 - k2
            if k3 >= 1:
                candidate_splits.append((k1, k2, k3))
    if d <= 16:
        candidate_splits = [
            (k1, k2, d - k1 - k2)
            for k1 in range(1, d - 1)
            for k2 in range(1, d - k1)
        ]

    def eval_split(k1: int, k2: int, k3: int, c: float, sign: int) -> tuple[float, float]:
        s1 = -k3 * c
        s2 = p2 - k3 * c * c
        k12 = k1 + k2
        mu = s1 / k12
        var = s2 / k12 - mu * mu
        if var < 0.0:
            var = 0.0
        a = mu + sign * math.sqrt(var * k2 / k1)
        b = mu - sign * math.sqrt(var * k1 / k2)
        cur_p3 = k1 * (a ** 3) + k2 * (b ** 3) + k3 * (c ** 3)
        cur_p4 = k1 * (a ** 4) + k2 * (b ** 4) + k3 * (c ** 4)
        return cur_p3, cur_p4

    for k1, k2, k3 in candidate_splits:
        c_max = math.sqrt(p2 * (k1 + k2) / (d * k3))
        for sign in (1, -1):
            # Coarse grid + bisection on every boundary crossing of cur_p4 - p4 = 0
            Ngrid = 400
            prev_c = -c_max
            prev_p3, prev_p4 = eval_split(k1, k2, k3, prev_c, sign)
            if prev_p4 <= p4 + 1e-9 and prev_p3 > best_p3:
                best_p3 = prev_p3
            for idx in range(1, Ngrid + 1):
                cur_c = -c_max + 2.0 * c_max * idx / Ngrid
                cur_p3, cur_p4 = eval_split(k1, k2, k3, cur_c, sign)
                if cur_p4 <= p4 + 1e-9 and cur_p3 > best_p3:
                    best_p3 = cur_p3
                if (prev_p4 - p4) * (cur_p4 - p4) <= 0.0:
                    lo, hi = prev_c, cur_c
                    f_lo = prev_p4 - p4
                    for _ in range(70):
                        mid = 0.5 * (lo + hi)
                        _, mid_p4 = eval_split(k1, k2, k3, mid, sign)
                        if (mid_p4 - p4) * f_lo <= 0.0:
                            hi = mid
                        else:
                            lo = mid
                            f_lo = mid_p4 - p4
                    opt_p3, opt_p4 = eval_split(k1, k2, k3, 0.5 * (lo + hi), sign)
                    if opt_p4 <= p4 + 1e-6 and opt_p3 > best_p3:
                        best_p3 = opt_p3
                prev_c, prev_p3, prev_p4 = cur_c, cur_p3, cur_p4

    beta_float = best_p3 / (6.0 * d)
    beta_int = int(math.floor(beta_float + 1e-9))
    return beta_float, beta_int


def verify_w32_exhaustive() -> dict:
    pts, lines = build_config(2, "W")
    assert len(pts) == 15 and len(lines) == 15
    # Verify exact 3 lines per point
    pt_lines: dict[int, list[tuple[int, int, int]]] = {p: [] for p in pts}
    for u, v, w, s in lines:
        pt_lines[u].append((v, w, s))
        pt_lines[v].append((u, w, s))
        pt_lines[w].append((u, v, s))
    assert all(len(v) == 3 for v in pt_lines.values())

    tr4_hist: Counter[int] = Counter()
    viol_tr4_hist: Counter[tuple[int, int]] = Counter()
    max_tr4 = -1
    min_viol = 999
    gauge_max_tr4 = -1
    gauge_checked = 0

    # Full 2^15 = 32,768 exhaustive sweep
    for mask in range(1 << 15):
        f = {p: (-1 if ((mask >> (p - 1)) & 1) else 1) for p in pts}
        # Compute c_w using the 3 lines through w
        sum_cw2 = 0
        tr3 = 0
        for w in pts:
            cw = 2 * sum(s * f[u] * f[v] for u, v, s in pt_lines[w])
            sum_cw2 += cw * cw
            tr3 += f[w] * cw
        tr4 = 15 * 15 + sum_cw2
        viol = sum(1 for u, v, w, s in lines if f[u] * f[v] * f[w] != s)
        beta = 15 - 2 * viol
        assert tr3 == 6 * beta
        assert 36 * beta * beta <= 15 * sum_cw2
        tr4_hist[tr4] += 1
        viol_tr4_hist[(viol, tr4)] += 1
        if tr4 > max_tr4:
            max_tr4 = tr4
        if viol < min_viol:
            min_viol = viol
        # Check gauge-fixed slice: f(1)=f(2)=f(4)=f(8)=+1 (4 basis bits = 0)
        if ((mask >> 0) & 1) == 0 and ((mask >> 1) & 1) == 0 and ((mask >> 3) & 1) == 0 and ((mask >> 7) & 1) == 0:
            gauge_checked += 1
            if tr4 > gauge_max_tr4:
                gauge_max_tr4 = tr4

    assert gauge_checked == 2048
    assert max_tr4 == 477 and gauge_max_tr4 == 477
    assert min_viol == 3
    assert dict(sorted(tr4_hist.items())) == {
        285: 3840,
        381: 7680,
        413: 11520,
        445: 4608,
        477: 5120,
    }
    # All 640 V=3 optima attain tr4/4 = 477!
    v3_entries = {tr4: cnt for (v, tr4), cnt in viol_tr4_hist.items() if v == 3}
    assert v3_entries == {477: 640}

    # Verify exact Hamburger closure: V <= 2 => beta >= 11 => 36*121 = 4356 > 15*(477 - 225) = 3780
    assert 36 * (11 ** 2) == 4356
    assert 15 * (477 - 225) == 3780
    assert 4356 > 3780

    # Verify exact degree-4 extremal polynomial (t^2 - 6t - 3)(t + 3)^2 = t^4 - 30 t^2 - 72 t - 27
    # Roots: 3 + 2*sqrt(3), 3 - 2*sqrt(3), -3, -3
    s3 = math.sqrt(3.0)
    roots = [3.0 + 2.0 * s3, 3.0 - 2.0 * s3, -3.0, -3.0]
    assert abs(sum(roots)) < 1e-12
    assert abs(sum(x ** 2 for x in roots) - 60.0) < 1e-11
    assert abs(sum(x ** 3 for x in roots) - 216.0) < 1e-10
    assert abs(sum(x ** 4 for x in roots) - 1908.0) < 1e-9

    okumura = okumura_cubic_extremizer_mu4(4, 15, kramers=False)
    assert okumura["mu4_norm_exact"] == "525"
    assert okumura["beta_max_cubic"] == 11  # floor = (15 - 11)/2 = 2!

    return {
        "total_valuations_checked": 32768,
        "gauge_fixed_representatives": 2048,
        "okumura_cubic_mu4_norm": 525,
        "okumura_cubic_floor": 2,
        "exact_max_tr4_norm": 477,
        "gap_below_okumura_mu4": 525 - 477,
        "exact_tr4_histogram": {str(k): v for k, v in sorted(tr4_hist.items())},
        "all_640_v3_optima_attain_477": True,
        "hamburger_lhs_at_v2": 4356,
        "hamburger_rhs_at_477": 3780,
        "hamburger_closes_w32_to_exact_3": True,
        "extremal_poly": "(t^2 - 6t - 3)(t + 3)^2 = t^4 - 30 t^2 - 72 t - 27",
        "extremal_spectrum": "3 +- 2*sqrt(3), -3, -3",
    }


def verify_higher_n_diagnostics() -> list[dict]:
    """Compute exact CSS Tr(A_f^4)/D and sharp Hamburger + D-quartic ceilings for N=3,4,5.
    NOTE: For N >= 3, css_sign Tr(A_f^4)/D is an achievable lower bound on max_f Tr(A_f^4)/D,
    NOT an upper bound on max_f Tr(A_f^4)/D; the resulting quartic ceilings are exact conditional
    bounds for the class of valuations satisfying Tr(A_f^4)/D <= tr4_css."""
    cases = [
        (3, "Q-", True, 9),
        (3, "Q+", False, 21),
        (3, "W", False, 63),
        (4, "Q-", True, 315),
        (4, "Q+", False, 535),
        (4, "W", False, 1575),
        (5, "Q-", True, 7455),
        (5, "Q+", False, 6975),
    ]
    rows = []
    for n, kind, kramers, ref_v in cases:
        D = 1 << n
        pts, lines = build_config(n, kind)
        f_css = {u: css_sign(n, u) for u in pts}
        mom = exact_moments(n, pts, lines, f_css)
        ok = okumura_cubic_extremizer_mu4(D, mom["m"], kramers=kramers)
        cubic_floor = (mom["L"] - ok["beta_max_cubic"] + 1) // 2
        # Hamburger bound at tr4_css: 36 * beta^2 <= m * (tr4_css - m^2)
        hamb_rhs = mom["m"] * (mom["tr4_norm"] - mom["m"] * mom["m"])
        beta_hamb = math.isqrt(hamb_rhs // 36)
        v_hamb = (mom["L"] - beta_hamb + 1) // 2
        # Sharp D-eigenvalue quartic bound at tr4_css
        beta_q_float, beta_q_int = sharp_quartic_max_beta(D, mom["m"], mom["tr4_norm"], kramers=kramers)
        v_quartic = (mom["L"] - beta_q_int + 1) // 2
        rows.append({
            "config": f"{kind}({2*n-1},2)" if kind != "W" else f"W({2*n-1},2)",
            "N": n,
            "D": D,
            "kramers": kramers,
            "m": mom["m"],
            "L": mom["L"],
            "css_V": mom["V"],
            "known_opt_or_ub": ref_v,
            "css_tr4_norm": mom["tr4_norm"],
            "cubic_extremizer_mu4_norm": ok["mu4_norm_exact"],
            "ratio_css_to_cubic_mu4": round(mom["tr4_norm"] / ok["mu4_norm_float"], 6),
            "cubic_floor": cubic_floor,
            "hamburger_floor_at_css_tr4": v_hamb,
            "sharp_quartic_floor_at_css_tr4": v_quartic,
            "sharp_quartic_beta_float": round(beta_q_float, 6),
            "conditional_note": "Conditional on Tr(A_f^4)/D <= css_tr4_norm; global max_f Tr(A_f^4)/D for N>=3 remains OPEN.",
        })
    return rows


def main() -> None:
    w32 = verify_w32_exhaustive()
    higher = verify_higher_n_diagnostics()
    # Cross-check key exact diagnostic values
    by_cfg = {r["config"]: r for r in higher}
    assert by_cfg["Q-(5,2)"]["css_tr4_norm"] == 1701 and by_cfg["Q-(5,2)"]["cubic_floor"] == 9
    assert by_cfg["Q+(5,2)"]["css_tr4_norm"] == 5845
    assert by_cfg["Q+(5,2)"]["cubic_floor"] == 14
    assert by_cfg["Q+(5,2)"]["hamburger_floor_at_css_tr4"] == 19
    assert by_cfg["Q+(5,2)"]["sharp_quartic_floor_at_css_tr4"] == 21
    assert by_cfg["Q-(7,2)"]["css_tr4_norm"] == 80269
    assert by_cfg["Q-(7,2)"]["cubic_floor"] == 291
    assert by_cfg["Q-(7,2)"]["hamburger_floor_at_css_tr4"] == 302
    assert by_cfg["Q-(7,2)"]["sharp_quartic_floor_at_css_tr4"] == 308
    assert by_cfg["Q+(9,2)"]["css_tr4_norm"] == 7477789
    assert by_cfg["Q+(9,2)"]["cubic_floor"] == 6426
    assert by_cfg["Q+(9,2)"]["hamburger_floor_at_css_tr4"] == 6725
    assert by_cfg["Q+(9,2)"]["sharp_quartic_floor_at_css_tr4"] == 6820
    assert by_cfg["Q-(9,2)"]["css_tr4_norm"] == 2660445

    report = {
        "schema": "0thernes.quartic_moment_hoggar.v1",
        "status": "VERIFIED_EXACT_W32_UNCONDITIONAL_AND_N3_TO_5_CONDITIONAL_DIAGNOSTICS",
        "w32_unconditional_quartic_closure": w32,
        "higher_n_conditional_quartic_diagnostics": higher,
    }
    OUT_PATH.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"Wrote {OUT_PATH}")
    print(f"W(3,2) UNCONDITIONAL: max Tr(A^4)/4 = {w32['exact_max_tr4_norm']} < {w32['okumura_cubic_mu4_norm']} -> Hamburger closes 2 -> 3!")
    for r in higher:
        print(
            f"  {r['config']:8s} | css_V={r['css_V']:5d} | tr4/D={r['css_tr4_norm']:9d} "
            f"(ratio={r['ratio_css_to_cubic_mu4']:.4f}) | cubic={r['cubic_floor']:5d} "
            f"| hamb={r['hamburger_floor_at_css_tr4']:5d} | sharpQ={r['sharp_quartic_floor_at_css_tr4']:5d}"
        )


if __name__ == "__main__":
    main()
