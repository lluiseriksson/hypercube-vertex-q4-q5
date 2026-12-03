# Breaking the $1/7$ Barrier for $\gamma_4 = 1 - \pi_v(Q_4) = \lim \mathrm{CAN}(n-4, n, 2)/2^n$

[![Verify Certificate and Lean 4 Proofs](https://github.com/lluiseriksson/hypercube-vertex-q4-q5/actions/workflows/verify.yml/badge.svg)](https://github.com/lluiseriksson/hypercube-vertex-q4-q5/actions/workflows/verify.yml)

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)

## Main Result

Let $\operatorname{ex}_v(Q_n, Q_4)$ be the maximum cardinality of a $Q_4$-free vertex subset of the $n$-dimensional hypercube $Q_n = \{0,1\}^n$, and let $g(n, 4) = 2^n - \operatorname{ex}_v(Q_n, Q_4) = \mathrm{CAN}(n-4, n, 2)$ be the minimum cardinality of a $Q_4$-vertex transversal (equivalently, the binary covering array number of strength $n-4$ on $n$ factors).

Using a **Two-Tier Opposite-Face Pigeonhole Flag-Algebra Reduction** at the full $Q_5$ level (`401` $Q_4$-free isomorphism classes, `11` $\mathrm{Aut}(Q_4)$-invariant $Q_4$ blocks, `12` $\mathrm{Aut}(Q_5)$-invariant $Q_3 \to Q_4$ blocks, `21,759` exact integer pairwise envelopes, `21` Case-2 tail inequalities, and `97,181` Case-1 $Q_5$ orbit representatives), we establish the certified rational bounds:

$$\pi_v(Q_4) \;\le\; \lambda_0 \;=\; \frac{163{,}283{,}143}{192{,}000{,}000} \;=\; 0.850433036458\overline{3} \;<\; \frac{1701}{2000} \;<\; \frac{6}{7},$$

$$\gamma_4 \;=\; \lim_{n\to\infty}\frac{\mathrm{CAN}(n-4, n, 2)}{2^n} \;\ge\; 1 - \lambda_0 \;=\; \frac{28{,}716{,}857}{192{,}000{,}000} \;=\; 0.149566963541\overline{6} \;>\; \frac{299}{2000} \;>\; \frac{1}{7}.$$

### Explicit Finite-$n$ Covering Array Lower Bound

For every $n \ge 5$,

$$\frac{\mathrm{CAN}(n-4, n, 2)}{2^n} \;=\; \frac{g(n, 4)}{2^n} \;\ge\; \frac{28{,}716{,}857}{192{,}000{,}000} - \frac{4n-6}{(n-2)(n-3)} K_{02} - \frac{K_{12}}{n-2} - \frac{K_{23}}{n-3} - \frac{K_{34}}{n-4},$$

with exact rational constants $K_{02} = 63{,}896{,}115/10^8$, $K_{12} = 19{,}486{,}990/10^8$, $K_{23} = 141{,}804{,}324/10^8$, $K_{34} = 56{,}237{,}001/10^8$:

- Strictly beats Alon–Krech–Szabó ($\log_2(6)/64 \approx 0.040390$) for all **$n \ge 47$**;
- Strictly beats Colbourn–Kéri–Rivas Soriano–Schlage-Puchta ($7/64 = 0.109375$, from $\mathrm{CAN}(6, 10, 2) \ge 112$) for all **$n \ge 122$**;
- Strictly exceeds $1/8 = 0.125$ for all **$n \ge 196$**;
- Strictly exceeds $1/7 \approx 0.142857$ for all **$n \ge 709$**.

## Verification

### 1. Dual AST-Audited Zero-Float Pure-Stdlib Python Verifiers
Both scripts run a built-in AST audit guaranteeing zero float literals, zero `/` true division, and pure Python standard library imports only:
```bash
python3 verify/verify_zero_float.py
python3 verify/verify_cross_and_invariance.py
```
- Certificate: [`certs/cert_q4_vertex_q5.json`](certs/cert_q4_vertex_q5.json) (`144,747` bytes, SHA-256 `0228b47408d8494c2d2dd02d4c76ca9478c95ba7c4fbbdb66647a5771e6d91bf`).
- Runtime: ~`12.6s` (primary verifier) + ~`2.6s` (independent cross-checker and invariance audit).

### 2. Lean 4.31.0 Formalization (`HypercubeVertexQ4/`)
Formalizes 19 theorems with **0 `sorry`**, **0 `admit`**, **0 `native_decide`**, and strictly standard axioms (`[propext, Classical.choice, Quot.sound]`):
```bash
lake exe cache get
lake build HypercubeVertexQ4
lake env lean CheckAxioms.lean
```

### 3. Reproducing the SDP & Rounding Pipeline
```bash
python3 scripts/solve_q5_q4_sdp.py
python3 scripts/round_certificate.py
```

## License
MIT License (see [LICENSE](LICENSE)).
