"""
Round the numerical Full-Q5 Two-Tier Opposite-Face Pigeonhole SDP solution
for Q4-free vertex subsets of Q_n into an EXACT integer Gram certificate:
  Q_b = (1 / D) * R_b^T R_b   (exact PSD, D = S^2),
verify all Q4 envelopes, Case-2 tail inequalities, and all 108,473 Case-1 Q5
orbit representatives in exact Python integer arithmetic (zero floats),
and export certs/cert_q4_vertex_q5.json.
"""
import itertools, json, math, os, sys, time
from fractions import Fraction
import numpy as np

t0 = time.time()

NPZ_PATH = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "certs", "sdp_q4_vertex_q5.npz")
OUT_PATH = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "certs", "cert_q4_vertex_q5.json")

S_SCALE = 10000          # R entries scaled by S_SCALE; D = S_SCALE^2 = 10^8
D_SCALE = S_SCALE * S_SCALE
L4 = 768                 # Exact LCM of Q4 block denominators (192, 768, 768) and 16
L5 = 7680                # Exact LCM of 10*L4 = 7680, 40*|Stab(Q3)| | 1920 | 7680, and 80 | 7680
COMMON_DENOM = L5 * D_SCALE  # 768,000,000,000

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

def sym_psd_factor_int(Q, scale, eig_tol=1e-7):
    Qs = 0.5 * (Q + Q.T)
    evals, evecs = np.linalg.eigh(Qs)
    keep = evals > eig_tol
    if not np.any(keep):
        return np.zeros((1, Q.shape[0]), dtype=np.int64)
    ev = evals[keep]
    U = evecs[:, keep]
    R_flt = (np.sqrt(ev)[:, None] * U.T) * scale
    R_int = np.rint(R_flt).astype(np.int64)
    # Drop all-zero rows
    nz = np.any(R_int != 0, axis=1)
    R_int = R_int[nz]
    if R_int.shape[0] == 0:
        return np.zeros((1, Q.shape[0]), dtype=np.int64)
    return R_int

print("Building Q4 classes and exact integer flag-algebra tables...", flush=True)
autos3, autos4 = cube_autos(3), cube_autos(4)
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
            nc |= (1 << mp[lsb.bit_length() - 1])
            x ^= lsb
        q4_canon[nc] = cid
        if nc == c:
            st.append(mp)
    q4_stabs.append(st)
n_q4 = len(q4_reps)
assert n_q4 == 401

# Build exact integer Q4 block count matrices (scaled so total weight is M_int / denom_b)
# For each block, (0.5*(M + M^T)) / denom_raw = (M + M^T) / (2 * denom_raw)
# Multiplying by L4 gives exact integer multiplier mult_b = L4 // (2 * denom_raw).
q4_blocks_meta = []
for s, m in [(0, 2), (1, 2), (2, 3)]:
    ns, nm = 1 << s, 1 << m
    autos_s = cube_autos(s)
    seen_t = set(); type_reps = []
    for t in range(1 << ns):
        if t in seen_t: continue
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
                    ab.append((
                        tuple(v0 ^ sum((1 << cA[j]) for j in range(m) if (b >> j) & 1) for b in range(nm)),
                        tuple(v0 ^ sum((1 << cB[j]) for j in range(m) if (b >> j) & 1) for b in range(nm)),
                    ))
            theta_list.append((
                tuple(v0 ^ sum((1 << sc[j]) for j in range(s) if (b >> j) & 1) for b in range(ns)),
                ab,
            ))
    denom_raw = len(theta_list) * len(theta_list[0][1])
    assert L4 % (2 * denom_raw) == 0, (L4, denom_raw)
    mult_b = L4 // (2 * denom_raw)
    for t in type_reps:
        nf = 1 << (nm - ns)
        M_int = np.zeros((n_q4, nf, nf), dtype=np.int64)
        for hid, Hc in enumerate(q4_reps):
            for vs, ab in theta_list:
                if sum((1 << j) for j, v in enumerate(vs) if (Hc >> v) & 1) != t:
                    continue
                for vA, vB in ab:
                    fa = sum((1 << (j - ns)) for j in range(ns, nm) if (Hc >> vA[j]) & 1)
                    fb = sum((1 << (j - ns)) for j in range(ns, nm) if (Hc >> vB[j]) & 1)
                    M_int[hid, fa, fb] += 1
        M_sym = M_int + np.transpose(M_int, (0, 2, 1))
        q4_blocks_meta.append((s, m, t, nf, denom_raw, mult_b, M_sym))

assert len(q4_blocks_meta) == 11

# Load NPZ
data = np.load(NPZ_PATH)
S_flag = [int(x) for x in data["S_flag"].tolist()]
S_enum = [int(x) for x in data["S_enum"].tolist()]
S_flag_set = set(S_flag)
S_enum_set = set(S_enum)
Kf, Ke = len(S_flag), len(S_enum)
q4_to_sf = {fid: pos for pos, fid in enumerate(S_flag)}

# Round Q4 blocks into exact integer Gram factors R_b
R4_list = []
Q4_int_list = []
for bi, (s, m, t, nf, denom_raw, mult_b, M_sym) in enumerate(q4_blocks_meta):
    R_int = sym_psd_factor_int(data[f"Q4_{bi}"], S_SCALE)
    Q_int = R_int.T @ R_int  # exact int64 Gram matrix (scaled by D_SCALE)
    R4_list.append(R_int)
    Q4_int_list.append(Q_int)

# Compute exact integer B4_num[hid] such that B4(hid) = B4_num[hid] / (L4 * D_SCALE)
# Vertex density: popcount(c)/16 = (popcount(c) * (L4//16) * D_SCALE) / (L4 * D_SCALE)
B4_num = [0] * n_q4
for hid, c in enumerate(q4_reps):
    val = bin(c).count("1") * (L4 // 16) * D_SCALE
    for bi, (s, m, t, nf, denom_raw, mult_b, M_sym) in enumerate(q4_blocks_meta):
        # exact Python int dot product
        Q_int = Q4_int_list[bi]
        acc = 0
        for a in range(nf):
            for b in range(nf):
                cnt = int(M_sym[hid, a, b])
                if cnt:
                    acc += cnt * int(Q_int[a, b])
        val += mult_b * acc
    B4_num[hid] = val

# Q3 types & stabs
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

# Active Q3 -> Q4 blocks
active_wings = [set() for _ in range(len(q3_reps))]
for tid, rep in enumerate(q3_reps):
    for w in range(256):
        m4 = rep | (w << 8)
        if m4 != 65535 and q4_canon[m4] in S_flag_set:
            active_wings[tid].add(w)

q3_blocks_meta = []
R3_dict = {}
Q3_int_dict = {}
for tid in range(len(q3_reps)):
    if len(active_wings[tid]) <= 1: continue
    wlist = sorted(active_wings[tid])
    w2i = {w: idx for idx, w in enumerate(wlist)}
    nf = len(wlist)
    fpos = [q4_to_sf[q4_canon[q3_reps[tid] | (w << 8)]] for w in wlist]
    st = stabs[tid]
    st_idx = [[w2i[sum((1 << mp[v]) for v in range(8) if (w >> v) & 1)] for w in wlist] for mp in st]
    R_int = sym_psd_factor_int(data[f"Q3_{tid}"], S_SCALE)
    Q_int = R_int.T @ R_int
    R3_dict[tid] = R_int
    Q3_int_dict[tid] = Q_int
    q3_blocks_meta.append((tid, nf, wlist, w2i, fpos, st_idx))

print(f"Rounded {len(q4_blocks_meta)} Q4 blocks and {len(q3_blocks_meta)} Q3 blocks (S={S_SCALE}, D={D_SCALE}).", flush=True)
print("Q3 factor shapes:", [(b[0], R3_dict[b[0]].shape) for b in q3_blocks_meta], flush=True)

# Compute exact integer u_F_int[pos] (scaled by D_SCALE) satisfying:
#   2 * Q3_int[a, b] <= u_F_int[fpos[a]] + u_F_int[fpos[b]]  for all blocks and all a <= b!
# Start from ceil(D_SCALE * u_F_float) and bump greedily (or via exact LP-free minimal lift) so every pair holds strictly!
u_F_flt = data["u_F"]
u_F_int = [max(0, int(math.ceil(float(x) * D_SCALE))) for x in u_F_flt]

# Check and repair any violation of 2 * Q3_int[a, b] <= u_F_int[pa] + u_F_int[pb]
n_repairs = 0
for tid, nf, wlist, w2i, fpos, st_idx in q3_blocks_meta:
    Q_int = Q3_int_dict[tid]
    # Also check Q_bar (stabilizer-averaged) OR raw Q_int!
    # Wait: raw Q_int[a, b] <= (u[pa] + u[pb])/2 is EVEN STRONGER and implies Q_bar[a,b] <= (u[pa]+u[pb])/2!
    # Let's check raw Q_int first; if raw Q_int has tiny overshoot from rounding, bump u_F_int by exact ceil(deficit/2)!
    for a in range(nf):
        pa = fpos[a]
        for b in range(a, nf):
            pb = fpos[b]
            lhs = 2 * int(Q_int[a, b])
            rhs = u_F_int[pa] + u_F_int[pb]
            if lhs > rhs:
                diff = lhs - rhs
                if pa == pb:
                    u_F_int[pa] += (diff + 1) // 2
                else:
                    inc_a = (diff + 1) // 2
                    inc_b = diff - inc_a
                    u_F_int[pa] += inc_a
                    u_F_int[pb] += inc_b
                n_repairs += 1

# Verify 100% of envelope inequalities hold in exact integer arithmetic!
env_checks = 0
for tid, nf, wlist, w2i, fpos, st_idx in q3_blocks_meta:
    Q_int = Q3_int_dict[tid]
    for a in range(nf):
        pa = fpos[a]
        for b in range(a, nf):
            pb = fpos[b]
            assert 2 * int(Q_int[a, b]) <= u_F_int[pa] + u_F_int[pb]
            env_checks += 1
print(f"Envelope checks: {env_checks} ALL PASS (repairs={n_repairs})", flush=True)

# Exact integer Case-2 tail bounds (numerator over COMMON_DENOM = L5 * D_SCALE = 10 * L4 * D_SCALE):
# B4(hid) = B4_num[hid] / (L4 * D_SCALE)
# On Q5:
#   (1/10) * B4(hid) = B4_num[hid] / (L5 * D_SCALE)
#   (1/10) * ((mf - 1)/8) * u_F(pos) = ((mf - 1) * (L5 // 80) * u_F_int[pos]) / (L5 * D_SCALE)
#   Wait: L5 // 80 = 7680 // 80 = 96!
#   Verify: (1/10) * ((mf-1)/8) * (u_F_int / D) = (mf-1) * u_F_int / (80 * D) = (mf-1) * 96 * u_F_int / (7680 * D)!
#   And for B4(hid)/10: B4_num / (10 * 768 * D) = B4_num / (7680 * D)!
assert L5 // 80 == 96
mid_idx = [i for i in S_enum if i not in S_flag_set]
out_idx = [i for i in range(n_q4) if i not in S_enum_set]

M_out_num = max(B4_num[i] for i in out_idx)          # denominator L4 * D_SCALE
M_mid_num = max(B4_num[i] for i in mid_idx) if mid_idx else M_out_num  # denominator L4 * D_SCALE
M_flag_num = {}                                       # denominator L4 * D_SCALE; wait: (mf-1)/8 * u_F has denom 8*D, so * (L4//8) = 96!
assert L4 // 8 == 96
for mf in range(1, 6):
    M_flag_num[mf] = max(B4_num[S_flag[pos]] + (mf - 1) * 96 * u_F_int[pos] for pos in range(Kf))

# Tail bound for (mf, me) with mf >= 0, me >= 0, mf + me <= 5, k = 10 - mf - me >= 5:
# Total numerator over COMMON_DENOM = 10 * L4 * D_SCALE = L5 * D_SCALE:
#   k * M_out_num + mf * M_flag_num[mf] + me * M_mid_num
max_tail_num = -1
worst_tail = None
for mf in range(6):
    for me in range(6 - mf):
        k = 10 - mf - me
        val = k * M_out_num + (mf * M_flag_num[mf] if mf > 0 else 0) + me * M_mid_num
        if val > max_tail_num:
            max_tail_num = val
            worst_tail = (mf, me, k)

print(f"M_out = {M_out_num / (L4 * D_SCALE):.8f}, M_mid = {M_mid_num / (L4 * D_SCALE):.8f}", flush=True)
print(f"Max Case-2 tail = {max_tail_num / COMMON_DENOM:.10f} at (mf,me,k)={worst_tail}", flush=True)

# Exact integer evaluation over ALL Case-1 Q5 orbit representatives!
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
assert len(q5_q3_triples) == 40

# Precompute exact integer stabilizer-averaged tables tab_int[bi][ca, cb] scaled to COMMON_DENOM = L5 * D_SCALE:
# Each triple contributes (1 / (40 * |Stab|)) * sum_{s in Stab} Q3_int[s(ca), s(cb)] / D_SCALE
# Multiply by L5: mult_q3 = L5 // (40 * |Stab|)  (exact integer since 40 * |Stab| | 1920 | 7680!)
inv_luts = {}
for tid, inv in q3_to_rep:
    if inv not in inv_luts:
        arr = [0] * 256
        for x in range(256):
            nx = 0
            for v in range(8):
                if (x >> v) & 1: nx |= 1 << inv[v]
            arr[x] = nx
        inv_luts[inv] = arr

blk_by_tid = {b[0]: bi for bi, b in enumerate(q3_blocks_meta)}
m3_bi = [-1] * 256
m3_comp = [[-1] * 256 for _ in range(256)]
tab_int = []
for bi, (tid, nf, wlist, w2i, fpos, st_idx) in enumerate(q3_blocks_meta):
    stab_ord = len(st_idx)
    assert L5 % (40 * stab_ord) == 0, (L5, stab_ord)
    mult_q3 = L5 // (40 * stab_ord)
    Q_int = Q3_int_dict[tid]
    # Exact Python int table (symmetric)
    tab = [[0] * nf for _ in range(nf)]
    for ca in range(nf):
        for cb in range(nf):
            s_val = 0
            for s_row in st_idx:
                s_val += int(Q_int[s_row[ca], s_row[cb]])
            tab[ca][cb] = mult_q3 * s_val
    tab_int.append(tab)

for m3 in range(256):
    tid, inv = q3_to_rep[m3]
    if tid in blk_by_tid:
        bi = blk_by_tid[tid]
        m3_bi[m3] = bi
        w2i = q3_blocks_meta[bi][3]
        lut = inv_luts[inv]
        row = [-1] * 256
        for x in range(256):
            w = lut[x]
            if w in w2i:
                row[x] = w2i[w]
        m3_comp[m3] = row

# Enumerate all Case-1 Q5 reps and evaluate exact integer score (numerator over COMMON_DENOM)
vl = [c for c in range(65535) if q4_canon[c] in S_enum_set]
vl_canon = [q4_canon[c] for c in vl]
lo_full_masks = [sum((1 << j) for j, _ in cq4_lo_idx[fi]) for fi in range(8)]
hi_req_masks = [sum((1 << v) for _, v in cq4_hi_idx[fi]) for fi in range(8)]

max_case1_num = -1
worst_q5 = None
n_case1 = 0
t1 = time.time()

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
        if not ok:
            continue
        if c1 in seen_c1:
            continue
        for mp in st0:
            nc = 0; x = c1
            while x:
                lsb = x & -x
                nc |= (1 << mp[lsb.bit_length() - 1])
                x ^= lsb
            seen_c1.add(nc)
        n_case1 += 1
        # Sum of 10 Q4 facets
        sc = b4_c0 + B4_num[vl_canon[idx_v]]
        for fi in range(8):
            sub_m = c0_part[fi]
            for j, v in cq4_hi_idx[fi]:
                if (c1 >> v) & 1:
                    sub_m |= (1 << j)
            sc += B4_num[q4_canon[sub_m]]
        # Sum of 40 Q3 triples
        m5 = c0 | (c1 << 16)
        for vC, vA, vB in q5_q3_triples:
            mC = 0
            for j, v in enumerate(vC):
                if (m5 >> v) & 1: mC |= (1 << j)
            bi = m3_bi[mC]
            if bi < 0:
                continue
            mA = 0
            for j, v in enumerate(vA):
                if (m5 >> v) & 1: mA |= (1 << j)
            ca = m3_comp[mC][mA]
            if ca < 0:
                continue
            mB = 0
            for j, v in enumerate(vB):
                if (m5 >> v) & 1: mB |= (1 << j)
            cb = m3_comp[mC][mB]
            if cb < 0:
                continue
            sc += tab_int[bi][ca][cb]
        if sc > max_case1_num:
            max_case1_num = sc
            worst_q5 = m5

print(f"Evaluated {n_case1:,} Case-1 Q5 reps in exact integer arithmetic in {time.time()-t1:.2f}s!", flush=True)
lam0_num = max(max_case1_num, max_tail_num)
lam0_frac = Fraction(lam0_num, COMMON_DENOM)
gam4_frac = 1 - lam0_frac

print(f"max_case1 = {Fraction(max_case1_num, COMMON_DENOM)} ({max_case1_num / COMMON_DENOM:.12f})", flush=True)
print(f"max_tail  = {Fraction(max_tail_num, COMMON_DENOM)} ({max_tail_num / COMMON_DENOM:.12f})", flush=True)
print(f"EXACT lambda_0 = {lam0_frac.numerator} / {lam0_frac.denominator} = {float(lam0_frac):.12f}", flush=True)
print(f"EXACT gamma_4  >= {gam4_frac.numerator} / {gam4_frac.denominator} = {float(gam4_frac):.12f}", flush=True)

# Exact finite-n error constants K02, K12, K23, K34 (max diagonal entry of Q_int / D_SCALE over mutually exclusive types)
K_by_sm = {(0, 2): 0, (1, 2): 0, (2, 3): 0, (3, 4): 0}
for bi, (s, m, t, nf, denom_raw, mult_b, M_sym) in enumerate(q4_blocks_meta):
    diag_max = max(int(Q4_int_list[bi][i, i]) for i in range(nf))
    if diag_max > K_by_sm[(s, m)]:
        K_by_sm[(s, m)] = diag_max
for tid, nf, wlist, w2i, fpos, st_idx in q3_blocks_meta:
    Q_int = Q3_int_dict[tid]
    diag_max = max(int(Q_int[i, i]) for i in range(nf))
    if diag_max > K_by_sm[(3, 4)]:
        K_by_sm[(3, 4)] = diag_max

K02 = Fraction(K_by_sm[(0, 2)], D_SCALE)
K12 = Fraction(K_by_sm[(1, 2)], D_SCALE)
K23 = Fraction(K_by_sm[(2, 3)], D_SCALE)
K34 = Fraction(K_by_sm[(3, 4)], D_SCALE)
print(f"Finite-n constants: K02={float(K02):.6f}, K12={float(K12):.6f}, K23={float(K23):.6f}, K34={float(K34):.6f}", flush=True)

def gamma4_lb(n):
    err = Fraction(4 * n - 6, (n - 2) * (n - 3)) * K02 + K12 / (n - 2) + K23 / (n - 3) + K34 / (n - 4)
    return 1 - (lam0_frac + err)

for target_name, target in [("AKS log2(6)/64 (~0.04039)", Fraction(404, 10000)),
                             ("Colbourn 7/64 = 0.109375", Fraction(7, 64)),
                             ("1/8 = 0.125", Fraction(1, 8)),
                             ("1/7 = 0.142857...", Fraction(1, 7))]:
    n0 = next(n for n in range(5, 100000) if gamma4_lb(n) > target)
    print(f"  Beats {target_name:28s} for all n >= {n0} (gamma_lb({n0}) = {float(gamma4_lb(n0)):.8f})", flush=True)

# Export compact exact JSON certificate
cert = {
    "problem": "vertex_turan_Q4_in_Qn_via_Q5_two_tier_pigeonhole",
    "scale_S": S_SCALE,
    "scale_D": D_SCALE,
    "L4": L4,
    "L5": L5,
    "common_denom": COMMON_DENOM,
    "n_q4_classes": n_q4,
    "n_case1_reps": n_case1,
    "S_flag": S_flag,
    "S_enum": S_enum,
    "u_F_int": u_F_int,
    "q4_blocks": [
        {
            "s": s, "m": m, "type_mask": t, "nf": nf,
            "denom_raw": denom_raw, "mult_L4": mult_b,
            "R_int": R4_list[bi].tolist(),
        }
        for bi, (s, m, t, nf, denom_raw, mult_b, _) in enumerate(q4_blocks_meta)
    ],
    "q3_blocks": [
        {
            "tid": tid, "type_mask": q3_reps[tid], "nf": nf,
            "stab_order": len(st_idx), "mult_L5": L5 // (40 * len(st_idx)),
            "R_int": R3_dict[tid].tolist(),
        }
        for tid, nf, wlist, w2i, fpos, st_idx in q3_blocks_meta
    ],
    "summary": {
        "M_out_num_L4D": M_out_num,
        "M_mid_num_L4D": M_mid_num,
        "M_flag_num_L4D": {str(k): v for k, v in M_flag_num.items()},
        "max_case1_num": max_case1_num,
        "max_tail_num": max_tail_num,
        "worst_tail_mf_me_k": list(worst_tail),
        "lambda0_num": lam0_frac.numerator,
        "lambda0_den": lam0_frac.denominator,
        "gamma4_lb_num": gam4_frac.numerator,
        "gamma4_lb_den": gam4_frac.denominator,
        "K02_int": K_by_sm[(0, 2)],
        "K12_int": K_by_sm[(1, 2)],
        "K23_int": K_by_sm[(2, 3)],
        "K34_int": K_by_sm[(3, 4)],
    },
}

with open(OUT_PATH, "w", encoding="utf-8") as f:
    json.dump(cert, f, separators=(",", ":"))
sz = os.path.getsize(OUT_PATH)
print(f"Wrote {OUT_PATH} ({sz:,} bytes) in {time.time()-t0:.1f}s total!", flush=True)
