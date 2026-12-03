"""
Full-Q5 Two-Tier Opposite-Face Pigeonhole Flag-Algebra SDP Solver
for Q4-free vertex subsets of Q_n (pi_v(Q_4) = 1 - gamma_4).

All Q4-level blocks ((0,2), (1,2), (2,3)) use ordered coordinate tuples
(itertools.permutations), making every block strictly Aut(Q4)-invariant
with uniform denominator 384 (symmetrized 768 = L4).
All Q5-level Q3->Q4 blocks explicitly average over Stab(Q3), making every
block strictly Aut(Q5)-invariant with denominator 40 * |Stab(Q3)| | 1920 | 7680 = L5.
"""
import itertools, os, time
import numpy as np
import cvxpy as cp

t0 = time.time()
OUT_NPZ = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "certs", "sdp_q4_vertex_q5.npz")

def cube_autos(d):
    n = 1 << d; autos = []
    for mask in range(n):
        for perm in itertools.permutations(range(d)):
            autos.append(tuple(sum((1 << i) for i in range(d) if (v >> perm[i]) & 1) ^ mask for v in range(n)))
    return autos

def subcubes(d, k):
    res = []
    for cs in itertools.combinations(range(d), k):
        others = [c for c in range(d) if c not in cs]
        for fix in range(1 << (d - k)):
            base = sum((1 << others[i]) for i in range(d - k) if (fix >> i) & 1)
            res.append(tuple(base | sum((1 << cs[j]) for j in range(k) if (b >> j) & 1) for b in range(1 << k)))
    return res

autos3, autos4 = cube_autos(3), cube_autos(4)
valid4 = np.arange(65535, dtype=np.int32)

q4_canon = np.full(65536, -1, dtype=np.int32); q4_reps = []; q4_stabs = []
for c in valid4:
    if q4_canon[c] != -1: continue
    cid = len(q4_reps); q4_reps.append(int(c))
    st = []
    for mp in autos4:
        nc = 0; x = int(c)
        while x: lsb = x & -x; nc |= (1 << mp[lsb.bit_length()-1]); x ^= lsb
        q4_canon[nc] = cid
        if nc == int(c): st.append(mp)
    q4_stabs.append(st)
n_q4 = len(q4_reps)
assert n_q4 == 401
dens_q4 = np.array([bin(c).count("1") / 16.0 for c in q4_reps])
print(f"Q4-free vertex classes: {n_q4} (valid=65535)", flush=True)

# Strictly Aut(Q4)-invariant Q4 blocks: ordered permutations for sc, Ac, Bc!
q4_blocks = []
for s, m in [(0, 2), (1, 2), (2, 3)]:
    ns, nm = 1 << s, 1 << m; autos_s = cube_autos(s)
    seen_t = set(); type_reps = []
    for t in range(1 << ns):
        if t in seen_t: continue
        type_reps.append(t)
        for mp in autos_s: seen_t.add(sum((1 << mp[v]) for v in range(ns) if (t >> v) & 1))
    theta_list = []
    for v0 in range(16):
        for sc in itertools.permutations(range(4), s):
            rem = [c for c in range(4) if c not in sc]
            ab = []
            for Ac in itertools.permutations(rem, m - s):
                rem2 = [c for c in rem if c not in Ac]
                for Bc in itertools.permutations(rem2, m - s):
                    cA, cB = list(sc) + list(Ac), list(sc) + list(Bc)
                    ab.append((
                        tuple(v0 ^ sum((1 << cA[j]) for j in range(m) if (b >> j) & 1) for b in range(nm)),
                        tuple(v0 ^ sum((1 << cB[j]) for j in range(m) if (b >> j) & 1) for b in range(nm)),
                    ))
            theta_list.append((tuple(v0 ^ sum((1 << sc[j]) for j in range(s) if (b >> j) & 1) for b in range(ns)), ab))
    denom = float(len(theta_list) * len(theta_list[0][1]))
    assert int(denom) == 384
    for t in type_reps:
        nf = 1 << (nm - ns)
        M = np.zeros((n_q4, nf, nf))
        for hid, Hc in enumerate(q4_reps):
            for vs, ab in theta_list:
                if sum((1 << j) for j, v in enumerate(vs) if (Hc >> v) & 1) != t: continue
                for vA, vB in ab:
                    fa = sum((1 << (j - ns)) for j in range(ns, nm) if (Hc >> vA[j]) & 1)
                    fb = sum((1 << (j - ns)) for j in range(ns, nm) if (Hc >> vB[j]) & 1)
                    M[hid, fa, fb] += 1.0
        q4_blocks.append((s, m, t, nf, (0.5 * (M + np.transpose(M, (0, 2, 1))) / denom).reshape(n_q4, nf * nf)))

# Baseline Q4 solve (strictly Aut(Q4)-invariant)
lam4 = cp.Variable()
Q4_d = [cp.Variable((nf, nf), PSD=True) for _, _, _, nf, _ in q4_blocks]
e4 = dens_q4.copy()
for (_, _, _, nf, Mf), Q in zip(q4_blocks, Q4_d): e4 = e4 + Mf @ cp.vec(Q, order="C")
cp.Problem(cp.Minimize(lam4), [e4 <= lam4]).solve(solver=cp.CLARABEL, verbose=False)
v4 = dens_q4.copy()
for (_, _, _, nf, Mf), Q in zip(q4_blocks, Q4_d): v4 += Mf @ Q.value.reshape(-1)
order_s = np.argsort(lam4.value - v4)
print(f"[Aut(Q4)-inv] Q4 baseline: pi_v(Q_4) <= {lam4.value:.8f} (gamma_4 >= {1 - lam4.value:.8f}) [{time.time()-t0:.1f}s]", flush=True)

# Q3 types & stabilizers
q3_reps = []; q3_to_rep = [None] * 256
for c in range(256):
    if q3_to_rep[c] is not None: continue
    tid = len(q3_reps); q3_reps.append(c)
    for mp in autos3:
        nc = sum((1 << mp[v]) for v in range(8) if (c >> v) & 1)
        if q3_to_rep[nc] is None:
            inv = [0] * 8
            for v in range(8): inv[mp[v]] = v
            q3_to_rep[nc] = (tid, tuple(inv))
stabs = [[mp for mp in autos3 if sum((1 << mp[v]) for v in range(8) if (rep >> v) & 1) == rep] for rep in q3_reps]

cross_q4 = [s for s in subcubes(5, 4) if any(v < 16 for v in s) and any(v >= 16 for v in s)]
cq4_lo_idx = [[(j, v) for j, v in enumerate(verts) if v < 16] for verts in cross_q4]
cq4_hi_idx = [[(j, v - 16) for j, v in enumerate(verts) if v >= 16] for verts in cross_q4]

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

# Use top 42 / top 80 by Aut(Q4)-invariant Q4 slack (reproducible, self-contained!)
S_flag = set(order_s[:42].tolist())
S_enum = set(order_s[:80].tolist())
sf_sorted = sorted(S_flag); se_sorted = sorted(S_enum)
Kf, Ke = len(sf_sorted), len(se_sorted)

vl = np.array([int(c) for c in valid4 if q4_canon[c] in S_enum], dtype=np.int32)
q5_list = []; q5_faces = []
for cid0 in se_sorted:
    c0 = q4_reps[cid0]
    ok_mask = (q4_canon[vl] >= cid0)
    c0_part = [sum((1 << j) for j, v in lo_i if (c0 >> v) & 1) for lo_i in cq4_lo_idx]
    for fi in range(8):
        lo_full = sum((1 << j) for j, _ in cq4_lo_idx[fi])
        if c0_part[fi] == lo_full:
            hi_req = sum((1 << v) for _, v in cq4_hi_idx[fi])
            ok_mask &= ((vl & hi_req) != hi_req)
    c1_cands = vl[ok_mask]
    st0 = q4_stabs[cid0]; seen_c1 = set()
    for c1 in c1_cands:
        c1i = int(c1)
        if c1i in seen_c1: continue
        for mp in st0:
            nc = 0; x = c1i
            while x: lsb = x & -x; nc |= (1 << mp[lsb.bit_length()-1]); x ^= lsb
            seen_c1.add(nc)
        fids = [cid0, int(q4_canon[c1i])]
        for fi in range(8):
            sub_m = c0_part[fi] | sum((1 << j) for j, v in cq4_hi_idx[fi] if (c1i >> v) & 1)
            fids.append(int(q4_canon[sub_m]))
        q5_list.append(c0 | (c1i << 16))
        q5_faces.append(fids)
N5 = len(q5_list)
q5_arr = np.array(q5_list, dtype=np.uint32)
q5_farr = np.array(q5_faces, dtype=np.int16)
print(f"Enumerated Q5 Case-1 reps: Kf={Kf}, Ke={Ke}, |vl|={len(vl)}, N5={N5:,} ({time.time()-t0:.1f}s)", flush=True)

q4_to_sf = {fid: pos for pos, fid in enumerate(sf_sorted)}
active_wings = [set() for _ in range(len(q3_reps))]
for tid, rep in enumerate(q3_reps):
    for w in range(256):
        m4 = rep | (w << 8)
        if m4 != 65535 and q4_canon[m4] in S_flag:
            active_wings[tid].add(w)

q3_blocks = []
for tid in range(len(q3_reps)):
    if len(active_wings[tid]) <= 1: continue
    wlist = sorted(active_wings[tid])
    w2i = {w: idx for idx, w in enumerate(wlist)}
    nf = len(wlist)
    flag_q4_pos = [q4_to_sf[int(q4_canon[q3_reps[tid] | (w << 8)])] for w in wlist]
    st = stabs[tid]
    st_idx = np.array([[w2i[sum((1 << mp[v]) for v in range(8) if (w >> v) & 1)] for w in wlist] for mp in st], dtype=np.int32)
    q3_blocks.append((tid, nf, wlist, w2i, flag_q4_pos, st_idx))
print(f"Q3->Q4 blocks ({len(q3_blocks)}): dims={[b[1] for b in q3_blocks]}", flush=True)

inv_luts = {}
for tid, inv in q3_to_rep:
    if inv not in inv_luts:
        arr = np.zeros(256, dtype=np.int16)
        for x in range(256):
            nx = 0
            for v in range(8):
                if (x >> v) & 1: nx |= 1 << inv[v]
            arr[x] = nx
        inv_luts[inv] = arr
blk_by_tid = {b[0]: bi for bi, b in enumerate(q3_blocks)}
m3_bi = np.full(256, -1, dtype=np.int8)
m3_comp = np.full((256, 256), -1, dtype=np.int16)
for m3 in range(256):
    tid, inv = q3_to_rep[m3]
    if tid in blk_by_tid:
        bi = blk_by_tid[tid]
        m3_bi[m3] = bi
        w2i = q3_blocks[bi][3]
        r2c = np.full(256, -1, dtype=np.int16)
        for w, idx in w2i.items(): r2c[w] = idx
        m3_comp[m3] = r2c[inv_luts[inv]]

def extract8(arr, verts):
    res = np.zeros(len(arr), dtype=np.int32)
    for j, v in enumerate(verts):
        res |= (((arr >> np.uint32(v)) & np.uint32(1)).astype(np.int32) << j)
    return res

tr_bi = np.empty((40, N5), dtype=np.int8)
tr_ca = np.empty((40, N5), dtype=np.int16)
tr_cb = np.empty((40, N5), dtype=np.int16)
for ti, (vC, vA, vB) in enumerate(q5_q3_triples):
    mC = extract8(q5_arr, vC); mA = extract8(q5_arr, vA); mB = extract8(q5_arr, vB)
    tr_bi[ti] = m3_bi[mC]; tr_ca[ti] = m3_comp[mC, mA]; tr_cb[ti] = m3_comp[mC, mB]

mid_idx = [i for i in se_sorted if i not in S_flag]
out_idx = [i for i in range(n_q4) if i not in S_enum]

b5_init = v4[q5_farr].mean(axis=1)
active = set(np.argsort(-b5_init)[:min(2500, N5)].tolist())
for rnd in range(1, 10):
    act_list = sorted(active); n_act = len(act_list)
    F_cnt = np.zeros((n_act, n_q4))
    for k_i, idx in enumerate(act_list):
        for fid in q5_farr[idx]: F_cnt[k_i, fid] += 0.1
    Q3_mats = []
    for bi, (tid, nf, wlist, w2i, fpos, st_idx) in enumerate(q3_blocks):
        M = np.zeros((n_act, nf, nf))
        sub_bi = tr_bi[:, act_list]; sub_ca = tr_ca[:, act_list]; sub_cb = tr_cb[:, act_list]
        mask = (sub_bi == bi) & (sub_ca >= 0) & (sub_cb >= 0)
        ts, ks = np.nonzero(mask); cas = sub_ca[ts, ks]; cbs = sub_cb[ts, ks]
        w_sc = 1.0 / (40.0 * len(st_idx))
        for s_row in st_idx: np.add.at(M, (ks, s_row[cas], s_row[cbs]), w_sc)
        Q3_mats.append((0.5 * (M + np.transpose(M, (0, 2, 1)))).reshape(n_act, nf * nf))

    lam = cp.Variable()
    u_F = cp.Variable(Kf, nonneg=True)
    M_flag = cp.Variable(6); M_mid = cp.Variable(); M_out = cp.Variable()
    Q4s = [cp.Variable((nf, nf), PSD=True) for _, _, _, nf, _ in q4_blocks]
    Q3s = [cp.Variable((b[1], b[1]), PSD=True) for b in q3_blocks]

    B4_expr = dens_q4.copy()
    for (_, _, _, nf, Mf), Q in zip(q4_blocks, Q4s): B4_expr = B4_expr + Mf @ cp.vec(Q, order="C")
    q5_expr = F_cnt @ B4_expr
    for M3, Q3 in zip(Q3_mats, Q3s): q5_expr = q5_expr + M3 @ cp.vec(Q3, order="C")

    cons = [q5_expr <= lam, B4_expr[out_idx] <= M_out]
    if mid_idx: cons.append(B4_expr[mid_idx] <= M_mid)
    else: cons.append(M_mid == M_out)
    for bi, (tid, nf, wlist, w2i, fpos, st_idx) in enumerate(q3_blocks):
        u_vec = u_F[np.array(fpos)]
        ones = np.ones((1, nf))
        cons.append(Q3s[bi] <= 0.5 * (cp.reshape(u_vec, (nf, 1), order="C") @ ones + ones.T @ cp.reshape(u_vec, (1, nf), order="C")))
    for mf in range(1, 6):
        cons.append(B4_expr[sf_sorted] + ((mf - 1) / 8.0) * u_F <= M_flag[mf])
    for mf in range(6):
        for me in range(6 - mf):
            k = 10 - mf - me
            term = (k / 10.0) * M_out
            if mf > 0: term = term + (mf / 10.0) * M_flag[mf]
            if me > 0: term = term + (me / 10.0) * M_mid
            cons.append(term <= lam)

    prob = cp.Problem(cp.Minimize(lam), cons)
    prob.solve(solver=cp.CLARABEL, verbose=False, max_iter=500)
    b4_val = dens_q4.copy()
    for (_, _, _, nf, Mf), Q in zip(q4_blocks, Q4s): b4_val += Mf @ Q.value.reshape(-1)
    scores = b4_val[q5_farr].mean(axis=1)
    for bi, (tid, nf, wlist, w2i, fpos, st_idx) in enumerate(q3_blocks):
        Qv = Q3s[bi].value; tab = np.zeros_like(Qv)
        for s_row in st_idx: tab += Qv[np.ix_(s_row, s_row)]
        tab /= (40.0 * len(st_idx))
        for ti in range(40):
            m = (tr_bi[ti] == bi) & (tr_ca[ti] >= 0) & (tr_cb[ti] >= 0)
            if np.any(m): scores[m] += tab[tr_ca[ti, m], tr_cb[ti, m]]
    max_sc = float(scores.max())
    viol = np.flatnonzero(scores > lam.value + 1e-6)
    print(f"  [Rnd {rnd} | {prob.status}] n_act={n_act}, pi_v<={lam.value:.7f} (gamma_4>={1-lam.value:.7f}), max={max_sc:.7f}, viol={len(viol)}, M_out={M_out.value:.5f} ({time.time()-t0:.1f}s)", flush=True)
    if len(viol) == 0 or max_sc - lam.value < 5e-6:
        np.savez(OUT_NPZ, S_flag=np.array(sf_sorted), S_enum=np.array(se_sorted), u_F=u_F.value,
                 **{f"Q4_{i}": Q.value for i, Q in enumerate(Q4s)},
                 **{f"Q3_{b[0]}": Q.value for b, Q in zip(q3_blocks, Q3s)})
        print(f"SAVED {OUT_NPZ}: pi_v(Q_4)<={max_sc:.7f}, gamma_4>={1-max_sc:.7f}", flush=True)
        break
    active.update(viol[np.argsort(-scores[viol])[:800]].tolist())
