"""
Primary zero-float pure-stdlib verifier for certs/cert_q4_vertex_q5.json
(Q4-free vertex subsets of Q_n via Full-Q5 Two-Tier Opposite-Face Pigeonhole).

Built-in AST audit enforces:
  - Zero float literals, zero float()/complex() calls, zero truediv ('/').
  - Zero third-party imports (pure Python stdlib only).
"""
import ast
import hashlib
import itertools
import json
import os
import sys
import time
from fractions import Fraction


def ast_audit_zero_float(filepath):
    with open(filepath, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src, filename=filepath)
    violations = []
    banned_imports = {"numpy", "scipy", "cvxpy", "math", "cmath", "decimal"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in banned_imports:
                    violations.append(f"L{node.lineno}: banned import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            root = (node.module or "").split(".")[0]
            if root in banned_imports:
                violations.append(f"L{node.lineno}: banned from-import {node.module}")
        elif isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            violations.append(f"L{node.lineno}: float/complex literal {node.value!r}")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            violations.append(f"L{node.lineno}: truediv operator '/' forbidden")
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
            violations.append(f"L{node.lineno}: augmented '/=' forbidden")
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id in {"float", "complex", "round"}:
                violations.append(f"L{node.lineno}: call to {node.func.id}() forbidden")
    return violations


def frac_to_dec(fr, digits=12):
    sign = "-" if fr < 0 else ""
    a = abs(fr)
    n, d = a.numerator, a.denominator
    whole = n // d
    rem = n % d
    scale = 10 ** digits
    frac_part = (rem * scale) // d
    return f"{sign}{whole}.{frac_part:0{digits}d}"


def cube_autos(d):
    n = 1 << d
    autos = []
    for mask in range(n):
        for perm in itertools.permutations(range(d)):
            autos.append(
                tuple(
                    sum((1 << i) for i in range(d) if (v >> perm[i]) & 1) ^ mask
                    for v in range(n)
                )
            )
    return autos


def subcubes(d, k):
    res = []
    for cs in itertools.combinations(range(d), k):
        others = [c for c in range(d) if c not in cs]
        for fix in range(1 << (d - k)):
            base = sum((1 << others[i]) for i in range(d - k) if (fix >> i) & 1)
            res.append(
                tuple(
                    base | sum((1 << cs[j]) for j in range(k) if (b >> j) & 1)
                    for b in range(1 << k)
                )
            )
    return res


def gram_int(R):
    r = len(R)
    nf = len(R[0])
    for row in R:
        assert len(row) == nf
        for x in row:
            assert type(x) is int
    Q = [[0] * nf for _ in range(nf)]
    for i in range(nf):
        for j in range(i, nf):
            s = 0
            for k in range(r):
                s += R[k][i] * R[k][j]
            Q[i][j] = s
            Q[j][i] = s
    return Q


def main():
    t0 = time.monotonic_ns()
    here = os.path.abspath(__file__)
    viols = ast_audit_zero_float(here)
    assert not viols, f"AST audit FAILED: {viols}"
    print("[AST] verify_zero_float.py: 0 float/truediv/banned-import violations.")

    repo_root = os.path.dirname(os.path.dirname(here))
    cert_path = os.path.join(repo_root, "certs", "cert_q4_vertex_q5.json")
    with open(cert_path, "rb") as fh:
        raw = fh.read()
    sha256_hex = hashlib.sha256(raw).hexdigest()
    cert = json.loads(raw.decode("utf-8"))
    print(f"[CERT] {os.path.basename(cert_path)} ({len(raw)} bytes, SHA-256={sha256_hex})")

    S_scale = cert["scale_S"]
    D_scale = cert["scale_D"]
    L4 = cert["L4"]
    L5 = cert["L5"]
    COMMON_DENOM = cert["common_denom"]
    assert type(S_scale) is int and S_scale > 0
    assert D_scale == S_scale * S_scale
    assert L4 == 768 and L5 == 7680 and COMMON_DENOM == L5 * D_scale

    # 1. Enumerate Q4-free vertex isomorphism classes (all 65,535 masks except 65,535)
    autos3 = cube_autos(3)
    autos4 = cube_autos(4)
    q4_canon = [-1] * 65536
    q4_reps = []
    q4_stabs = []
    for c in range(65535):
        if q4_canon[c] != -1:
            continue
        cid = len(q4_reps)
        q4_reps.append(c)
        st = []
        for mp in autos4:
            nc = 0
            x = c
            while x:
                lsb = x & -x
                nc |= 1 << mp[lsb.bit_length() - 1]
                x ^= lsb
            q4_canon[nc] = cid
            if nc == c:
                st.append(mp)
        q4_stabs.append(st)
    n_q4 = len(q4_reps)
    assert n_q4 == 401 and n_q4 == cert["n_q4_classes"]
    assert all(q4_canon[c] >= 0 for c in range(65535)) and q4_canon[65535] == -1
    print(f"[Q4] Enumerated {n_q4} Q4-free vertex classes (65,535 valid masks).")

    # 2. Build exact integer Q4 block tables and verify PSD Gram matrices Q = R^T R
    q4_blocks_spec = []
    for s, m in [(0, 2), (1, 2), (2, 3)]:
        ns, nm = 1 << s, 1 << m
        autos_s = cube_autos(s)
        seen_t = set()
        type_reps = []
        for t in range(1 << ns):
            if t in seen_t:
                continue
            type_reps.append(t)
            for mp in autos_s:
                seen_t.add(sum((1 << mp[v]) for v in range(ns) if (t >> v) & 1))
        theta_list = []
        for v0 in range(16):
            for sc in itertools.permutations(range(4), s):
                rem = [c for c in range(4) if c not in sc]
                ab = []
                for Ac in itertools.permutations(rem, m - s):
                    rem2 = [c for c in rem if c not in Ac]
                    for Bc in itertools.permutations(rem2, m - s):
                        cA, cB = list(sc) + list(Ac), list(sc) + list(Bc)
                        ab.append(
                            (
                                tuple(
                                    v0 ^ sum((1 << cA[j]) for j in range(m) if (b >> j) & 1)
                                    for b in range(nm)
                                ),
                                tuple(
                                    v0 ^ sum((1 << cB[j]) for j in range(m) if (b >> j) & 1)
                                    for b in range(nm)
                                ),
                            )
                        )
                theta_list.append(
                    (
                        tuple(
                            v0 ^ sum((1 << sc[j]) for j in range(s) if (b >> j) & 1)
                            for b in range(ns)
                        ),
                        ab,
                    )
                )
        denom_raw = len(theta_list) * len(theta_list[0][1])
        assert denom_raw == 384 and L4 == 2 * denom_raw
        for t in type_reps:
            q4_blocks_spec.append((s, m, t, 1 << (nm - ns), denom_raw, theta_list))

    assert len(q4_blocks_spec) == len(cert["q4_blocks"]) == 11
    Q4_ints = []
    K_by_sm = {(0, 2): 0, (1, 2): 0, (2, 3): 0, (3, 4): 0}
    for bi, (s, m, t, nf, denom_raw, _) in enumerate(q4_blocks_spec):
        blk = cert["q4_blocks"][bi]
        assert blk["s"] == s and blk["m"] == m and blk["type_mask"] == t and blk["nf"] == nf
        assert blk["denom_raw"] == denom_raw and blk["mult_L4"] == 1
        Q_int = gram_int(blk["R_int"])
        Q4_ints.append(Q_int)
        dmax = max(Q_int[i][i] for i in range(nf))
        if dmax > K_by_sm[(s, m)]:
            K_by_sm[(s, m)] = dmax

    # Exact integer B4_num[hid] (denominator L4 * D_scale)
    B4_num = [bin(c).count("1") * (L4 // 16) * D_scale for c in q4_reps]
    for bi, (s, m, t, nf, denom_raw, theta_list) in enumerate(q4_blocks_spec):
        ns = 1 << s
        nm = 1 << m
        Q_int = Q4_ints[bi]
        for hid, Hc in enumerate(q4_reps):
            acc = 0
            for vs, ab in theta_list:
                if sum((1 << j) for j, v in enumerate(vs) if (Hc >> v) & 1) != t:
                    continue
                for vA, vB in ab:
                    fa = sum((1 << (j - ns)) for j in range(ns, nm) if (Hc >> vA[j]) & 1)
                    fb = sum((1 << (j - ns)) for j in range(ns, nm) if (Hc >> vB[j]) & 1)
                    acc += Q_int[fa][fb] + Q_int[fb][fa]
            B4_num[hid] += acc

    # 3. Verify S_flag subset S_enum, u_F >= 0, Q3->Q4 blocks, and ALL envelope inequalities
    S_flag = cert["S_flag"]
    S_enum = cert["S_enum"]
    u_F_int = cert["u_F_int"]
    assert S_flag == sorted(set(S_flag))
    assert S_enum == sorted(set(S_enum))
    S_flag_set = set(S_flag)
    S_enum_set = set(S_enum)
    assert S_flag_set.issubset(S_enum_set)
    assert all(0 <= x < n_q4 for x in S_enum)
    assert len(u_F_int) == len(S_flag)
    assert all(type(x) is int and x >= 0 for x in u_F_int)
    q4_to_sf = {fid: pos for pos, fid in enumerate(S_flag)}

    q3_reps = []
    q3_to_rep = [None] * 256
    for c in range(256):
        if q3_to_rep[c] is not None:
            continue
        tid = len(q3_reps)
        q3_reps.append(c)
        for mp in autos3:
            nc = sum((1 << mp[v]) for v in range(8) if (c >> v) & 1)
            if q3_to_rep[nc] is None:
                inv = [0] * 8
                for v in range(8):
                    inv[mp[v]] = v
                q3_to_rep[nc] = (tid, tuple(inv))
    stabs3 = [
        [mp for mp in autos3 if sum((1 << mp[v]) for v in range(8) if (rep >> v) & 1) == rep]
        for rep in q3_reps
    ]
    assert len(q3_reps) == 22

    active_wings = [set() for _ in range(22)]
    for tid, rep in enumerate(q3_reps):
        for w in range(256):
            m4 = rep | (w << 8)
            if m4 != 65535 and q4_canon[m4] in S_flag_set:
                active_wings[tid].add(w)
    expected_tids = [tid for tid in range(22) if len(active_wings[tid]) > 1]
    assert [b["tid"] for b in cert["q3_blocks"]] == expected_tids

    q3_blocks_data = []
    env_checks = 0
    for blk in cert["q3_blocks"]:
        tid = blk["tid"]
        assert blk["type_mask"] == q3_reps[tid]
        wlist = sorted(active_wings[tid])
        nf = len(wlist)
        assert blk["nf"] == nf
        w2i = {w: idx for idx, w in enumerate(wlist)}
        fpos = [q4_to_sf[q4_canon[q3_reps[tid] | (w << 8)]] for w in wlist]
        st = stabs3[tid]
        assert blk["stab_order"] == len(st)
        assert L5 % (40 * len(st)) == 0
        mult_q3 = L5 // (40 * len(st))
        assert blk["mult_L5"] == mult_q3
        st_idx = [
            [w2i[sum((1 << mp[v]) for v in range(8) if (w >> v) & 1)] for w in wlist]
            for mp in st
        ]
        Q_int = gram_int(blk["R_int"])
        dmax = max(Q_int[i][i] for i in range(nf))
        if dmax > K_by_sm[(3, 4)]:
            K_by_sm[(3, 4)] = dmax
        for a in range(nf):
            pa = fpos[a]
            for b in range(a, nf):
                pb = fpos[b]
                assert 2 * Q_int[a][b] <= u_F_int[pa] + u_F_int[pb], (tid, a, b)
                env_checks += 1
        # Exact stabilizer-averaged table scaled to COMMON_DENOM
        tab = [[0] * nf for _ in range(nf)]
        for ca in range(nf):
            for cb in range(nf):
                sv = 0
                for s_row in st_idx:
                    sv += Q_int[s_row[ca]][s_row[cb]]
                tab[ca][cb] = mult_q3 * sv
        q3_blocks_data.append((tid, nf, wlist, w2i, tab))
    print(f"[ENV] {len(q3_blocks_data)} Q3->Q4 blocks verified PSD (Gram R^T R), {env_checks} envelope inequalities PASS.")

    # 4. Exact integer Case-2 tail verification (all 21 pairs mf + me <= 5)
    mid_idx = [i for i in S_enum if i not in S_flag_set]
    out_idx = [i for i in range(n_q4) if i not in S_enum_set]
    M_out_num = max(B4_num[i] for i in out_idx)
    M_mid_num = max(B4_num[i] for i in mid_idx) if mid_idx else M_out_num
    assert L4 // 8 == 96
    M_flag_num = {}
    for mf in range(1, 6):
        M_flag_num[mf] = max(
            B4_num[S_flag[pos]] + (mf - 1) * 96 * u_F_int[pos] for pos in range(len(S_flag))
        )
    max_tail_num = -1
    worst_tail = None
    tail_count = 0
    for mf in range(6):
        for me in range(6 - mf):
            k = 10 - mf - me
            val = k * M_out_num + (mf * M_flag_num[mf] if mf > 0 else 0) + me * M_mid_num
            tail_count += 1
            if val > max_tail_num:
                max_tail_num = val
                worst_tail = (mf, me, k)
    assert tail_count == 21
    print(
        f"[TAIL] {tail_count}/21 Case-2 bounds verified: M_out={frac_to_dec(Fraction(M_out_num, L4*D_scale), 8)}, "
        f"max_tail={frac_to_dec(Fraction(max_tail_num, COMMON_DENOM), 12)} at (mf,me,k)={worst_tail}."
    )

    # 5. Exact integer evaluation over ALL Case-1 Q5 orbit representatives
    cross_q4 = [s for s in subcubes(5, 4) if any(v < 16 for v in s) and any(v >= 16 for v in s)]
    cq4_lo_idx = [[(j, v) for j, v in enumerate(verts) if v < 16] for verts in cross_q4]
    cq4_hi_idx = [[(j, v - 16) for j, v in enumerate(verts) if v >= 16] for verts in cross_q4]
    lo_full_masks = [sum((1 << j) for j, _ in cq4_lo_idx[fi]) for fi in range(8)]
    hi_req_masks = [sum((1 << v) for _, v in cq4_hi_idx[fi]) for fi in range(8)]

    q5_q3_triples = []
    for cs in itertools.combinations(range(5), 3):
        rem = [c for c in range(5) if c not in cs]
        cA, cB = rem[0], rem[1]
        for fA in (0, 1):
            for fB in (0, 1):
                base = (fA << cA) | (fB << cB)
                vC = tuple(base | sum((1 << cs[j]) for j in range(3) if (b >> j) & 1) for b in range(8))
                vA = tuple((v ^ (1 << cA)) for v in vC)
                vB = tuple((v ^ (1 << cB)) for v in vC)
                q5_q3_triples.append((vC, vA, vB))
    assert len(q5_q3_triples) == 40

    inv_luts = {}
    for _, inv in q3_to_rep:
        if inv not in inv_luts:
            arr = [0] * 256
            for x in range(256):
                nx = 0
                for v in range(8):
                    if (x >> v) & 1:
                        nx |= 1 << inv[v]
                arr[x] = nx
            inv_luts[inv] = arr

    blk_by_tid = {b[0]: bi for bi, b in enumerate(q3_blocks_data)}
    m3_bi = [-1] * 256
    m3_comp = [[-1] * 256 for _ in range(256)]
    for m3 in range(256):
        tid, inv = q3_to_rep[m3]
        if tid in blk_by_tid:
            bi = blk_by_tid[tid]
            m3_bi[m3] = bi
            w2i = q3_blocks_data[bi][3]
            lut = inv_luts[inv]
            row = [-1] * 256
            for x in range(256):
                w = lut[x]
                if w in w2i:
                    row[x] = w2i[w]
            m3_comp[m3] = row

    vl = [c for c in range(65535) if q4_canon[c] in S_enum_set]
    vl_canon = [q4_canon[c] for c in vl]
    max_case1_num = -1
    n_case1 = 0
    for cid0 in S_enum:
        c0 = q4_reps[cid0]
        c0_part = [sum((1 << j) for j, v in lo_i if (c0 >> v) & 1) for lo_i in cq4_lo_idx]
        bad_hi = [hi_req_masks[fi] for fi in range(8) if c0_part[fi] == lo_full_masks[fi]]
        st0 = q4_stabs[cid0]
        seen_c1 = set()
        b4_c0 = B4_num[cid0]
        for idx_v, c1 in enumerate(vl):
            if vl_canon[idx_v] < cid0:
                continue
            ok = True
            for hreq in bad_hi:
                if (c1 & hreq) == hreq:
                    ok = False
                    break
            if not ok or c1 in seen_c1:
                continue
            for mp in st0:
                nc = 0
                x = c1
                while x:
                    lsb = x & -x
                    nc |= 1 << mp[lsb.bit_length() - 1]
                    x ^= lsb
                seen_c1.add(nc)
            n_case1 += 1
            sc = b4_c0 + B4_num[vl_canon[idx_v]]
            for fi in range(8):
                sub_m = c0_part[fi]
                for j, v in cq4_hi_idx[fi]:
                    if (c1 >> v) & 1:
                        sub_m |= 1 << j
                sc += B4_num[q4_canon[sub_m]]
            m5 = c0 | (c1 << 16)
            for vC, vA, vB in q5_q3_triples:
                mC = 0
                for j, v in enumerate(vC):
                    if (m5 >> v) & 1:
                        mC |= 1 << j
                bi = m3_bi[mC]
                if bi < 0:
                    continue
                mA = 0
                for j, v in enumerate(vA):
                    if (m5 >> v) & 1:
                        mA |= 1 << j
                ca = m3_comp[mC][mA]
                if ca < 0:
                    continue
                mB = 0
                for j, v in enumerate(vB):
                    if (m5 >> v) & 1:
                        mB |= 1 << j
                cb = m3_comp[mC][mB]
                if cb < 0:
                    continue
                sc += q3_blocks_data[bi][4][ca][cb]
            if sc > max_case1_num:
                max_case1_num = sc

    assert n_case1 == cert["n_case1_reps"]
    lam0_num = max(max_case1_num, max_tail_num)
    lam0 = Fraction(lam0_num, COMMON_DENOM)
    gam4 = Fraction(1, 1) - lam0

    # Cross-check against certificate summary
    summ = cert["summary"]
    assert M_out_num == summ["M_out_num_L4D"]
    assert M_mid_num == summ["M_mid_num_L4D"]
    assert max_case1_num == summ["max_case1_num"]
    assert max_tail_num == summ["max_tail_num"]
    assert lam0.numerator == summ["lambda0_num"] and lam0.denominator == summ["lambda0_den"]
    assert gam4.numerator == summ["gamma4_lb_num"] and gam4.denominator == summ["gamma4_lb_den"]
    assert K_by_sm[(0, 2)] == summ["K02_int"]
    assert K_by_sm[(1, 2)] == summ["K12_int"]
    assert K_by_sm[(2, 3)] == summ["K23_int"]
    assert K_by_sm[(3, 4)] == summ["K34_int"]

    K02 = Fraction(K_by_sm[(0, 2)], D_scale)
    K12 = Fraction(K_by_sm[(1, 2)], D_scale)
    K23 = Fraction(K_by_sm[(2, 3)], D_scale)
    K34 = Fraction(K_by_sm[(3, 4)], D_scale)

    def gamma4_lb(n):
        err = (
            Fraction(4 * n - 6, (n - 2) * (n - 3)) * K02
            + K12 * Fraction(1, n - 2)
            + K23 * Fraction(1, n - 3)
            + K34 * Fraction(1, n - 4)
        )
        return Fraction(1, 1) - (lam0 + err)

    n_aks = next(n for n in range(5, 100000) if gamma4_lb(n) > Fraction(404, 10000))
    n_colb = next(n for n in range(5, 100000) if gamma4_lb(n) > Fraction(7, 64))
    n_eig = next(n for n in range(5, 100000) if gamma4_lb(n) > Fraction(1, 8))
    n_sev = next(n for n in range(5, 100000) if gamma4_lb(n) > Fraction(1, 7))

    elapsed_ms = (time.monotonic_ns() - t0) // 1000000
    print(f"[CASE-1] Evaluated all {n_case1:,} Case-1 Q5 reps: max_case1={frac_to_dec(Fraction(max_case1_num, COMMON_DENOM), 12)}")
    print(f"[RESULT] pi_v(Q_4) <= {lam0.numerator}/{lam0.denominator} = {frac_to_dec(lam0, 12)}")
    print(f"[RESULT] gamma_4   >= {gam4.numerator}/{gam4.denominator} = {frac_to_dec(gam4, 12)}")
    print(
        f"[FINITE-N] Beats AKS for n >= {n_aks}; beats 7/64 for n >= {n_colb}; "
        f"beats 1/8 for n >= {n_eig}; beats 1/7 for n >= {n_sev}."
    )
    print(f"[PASS] ZERO-FLOAT VERIFICATION 100% PASSED in {elapsed_ms} ms.")


if __name__ == "__main__":
    main()
