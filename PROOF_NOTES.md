# Shtuka Crucible — Frontier A & Frontier B Breakthrough Report

**Author:** `architect` (Lead Frontier Mathematician, Gemini 4 Neon XHigh)  
**Date:** 2026-12-17  
**Target Directory:** `certifiers/`  
**Upstream Corpus Status:** Read-only (zero modifications to upstream `JoseBrox/Absolute-shtukas-reverse-engineering` at base SHA `a1f3f5c73c7434c8e8534b1435222e2f887a1ea6`).

**Pure-Julia Certified Artifacts (`julia +1.13.5`, stdlib-only, `NeuralLSP` `0e/0w/0h`, zero suppressions, `Swaps: 0`, `Peak RSS <= 2.40 GiB`):**
- [certify_frontier_a_multiwitness.jl](certifiers/certify_frontier_a_multiwitness.jl) → `certify_frontier_a_multiwitness.jl`
- [certify_frontier_a_barriers.jl](certifiers/certify_frontier_a_barriers.jl) → `certify_frontier_a_barriers.jl`
- [certify_frontier_b_noncommuting.jl](certifiers/certify_frontier_b_noncommuting.jl) → `certify_frontier_b_noncommuting.jl`
- Static lint (`NeuralLSP`) (`NEURALLSP_TOTAL_VIOLATIONS = 0`)

---

## 0. The 20-Second Pitch (Plain-English Summary)

**What hurt before:**
1. On **Frontier A (`CP121-T` / `CP121-P`)**, keeping the binary Takagi concave hull in Track 1 moved `CP121-T` Theorem (1) from $\gamma = 4/3$ (`1.3333`) to $\gamma = 1.782373$, but Track 1's claim that no $q \ge 3$ witness exists was refuted by `independent audit` (`OPUS_INQUISITOR_VERDICT.md` §1.3), leaving wide open whether non-binary witnesses could reach the target $C_2$ ($\gamma = 2$) or whether a fundamental wall sits below $2$.
2. On **Frontier B (16-letter amalgamation, `MASTER_PLAN.md` Priority #1)**, Track 2 killed every single-Hilbert-space Gaussian model via `4p(2-5p) < 0` (`CP113-Q §3`), and `independent audit`'s decoding of Alpöge's Lean existence proof (the released Lean 4 core (`M44547` / `M91195` / `M37296`)) revealed *why*: Alpöge's target `v827334` is a **non-commuting modular-lattice rank geometry** with **no joint Gram matrix on incomparable pairs**. Nothing was known yet about what obstructions survive once Hilbert space and Gram PSD are dropped.

**What actually changed (five certified theorems + sampled non-Euclidean consistency check, zero handwaving):**
1. **Theorem A1 (Constructive Breakthrough past `1.782373`, zero added hypotheses beyond upstream `CP121-P §§1, 3` & `CP121-T §§2–3, 6`):** We discovered the **Doubled-Dual Unimodular Witness Construction** $S_{2m}$ (explicit `{-1, 0, 1}` matrices $M_3 \to S_6$, $M_5 \to S_{10}$, $M_6 \to S_{12}$ with exact palindromic duality and exact uniform permutation mixtures) and **Multi-Witness Convex Averaging with Phase-Shift Cancellation** (averaging valid `CP121-T` Eq. (3) bounds *before* taking the concave majorant, cancelling binary Takagi's triadic peaks with $S_6 / S_{10} / S_{12}$ valleys!). This pushes `CP121-T` Theorem (1) strictly past Track 1 to **$\gamma \ge 1.79266153$** with just a $2\times 2$ and $6\times 6$ witness (`4/5 B_2 + 1/5 S_6`) and **$\gamma \ge 1.79636772$** (`c_2 <= 1.11335779`) with 3 witnesses (`687/1000 B_2 + 3/50 S_10 + 253/1000 S_12`), certified to 50 decimal digits in 512-bit `BigFloat`.
2. **Theorem A2 (Exact 2D Down-Set Sharpness of Single-Witness Binary `CP121-P`):** Enforcing 2D down-sets on the actual discrete oscillating $L_m(x) + L_m(y)$ does *not* lower $c_2$ below `1.12209948` (and §6 primal/dual bookkeeping is tight on $B = (1, 1)$, confirming `independent audit` #7).
3. **Theorem A3 (Matroid-Base-Count Barrier Below $C_2$ for Equal-Width Scalar-Specialization Bin-Orthogonal Witnesses):** Under scalar-specialization sufficiency for `CP121-P` Eq. (4) on **equal-width bins**, no strictly bin-orthogonal unimodular witness of any size $q$ (even non-triangular, non-iterated, or Birkhoff uniform mixture), and no convex mixture of them, can exceed **$\limsup \gamma \le \gamma_{\text{floor}} = 1.8772941236 < 2$** (`c_2^{floor} = 1.0653631601 > 1`): a 5-line ordered-base counting theorem proves $|\mathcal{B}(M_k)| \ge \max((q/k)^k, (q/(q-k))^{q-k})$. Note that A3 rules out this equal-width scalar-specialization witness method (not Frontier A in general), and together with the Weyl binary-phase benchmark (`1.81349506`), it maps the current Frontier A benchmarks while leaving the `1.796–1.877` interval open.
4. **Theorem B1 (10-Partition Non-Commuting Modular-Lattice / Ingleton Obstruction — Zero Hilbert Space, Zero Diagonal Bits $B_{ab}$):** Even after completely abandoning Hilbert spaces, joint Gram matrices, and diagonal parity bits $B_{ab}$, **no** single-subspace modular-lattice representation $P \mapsto V(P)$ with $r(V(P)) = H(P)$ can satisfy refinement, pair independence, and just 3 $S_{16}$ pair symmetries across 2 frames (`12|34`, `13|24`): Ingleton's inequality forces the exact contradiction $0 \ge 2s - 3/2 = +0.1225562489 > 0$. By exact `Rational{BigInt}` rank certificates (for rational $s_{\text{rat}} = 4/5 \in (3/4, 1)$, with a symbolic family approaching $2 - \frac{3}{4}\log_2 3$), both a single 4-letter factor ($\mathbf{Q}^{80}$, all 105 pairs) and the **entire 60-partition $C$-free 15-frame domain** of `CP113-X §5` ($\mathbf{Q}^{40}$ via the signed $K_5$ graphic representation, all 1,770 pairs) *are* linearly representable — ruling out collapsing Alpöge's Lean-verified `v827334` to single modular submodules of dimension $H(P)$ (consistent with `v827334`'s actual continuous $\mathbf{R}$-indexed filtration architecture).
5. **Theorem B2 (1-Line Hilbert-Free Obstruction + Sampled Non-Euclidean Consistency for `CP112-X §1` Eq. 1–3):** Switching to continuous non-commuting modular-lattice Gaussian filtrations (matching `v827334`), we prove a 1-line Hilbert-free obstruction to extending `CP112-X §4` / `CP121-X §2` to $S_{16}$ (`defect = +s/4 = +0.20281953 > 0` on disjoint-support $Q = B_2 * C_{13,1,0} \succeq U_{12,2}$, binding even inside Alpöge's `v827334`). In addition, we exhibit an explicit non-PSD symmetric pair-functional matrix `x_add` (modifying just 4 free orbits from classical Shannon MI; $52\times 52$ Case-I block $\lambda_{\min} = -0.682195 < 0$, hence not a Euclidean covariance matrix) that is **numerically consistent with all checked necessary conditions (sampled)** in `certify_frontier_b_noncommuting.jl` (`Float64` `max violation = 2.22e-16` across all 47 Eq. (1), all 216,600 Eq. (2) triples, 53,361 sampled weighted 4-tuples, and all Eq. (3) checks; independently re-checked in 256-bit `BigFloat` by the independent verification with max violation `1.7e-77` and a working positive control tripping at `0.406`, and checked across 4,062,675 unweighted 4-tuples & 750,925 indep-vs-indep pairs by the Gemini 4 Neon High swarm red-team). This is sampled numerical consistency, not a proof of filtration existence.

---

## 1. Frontier A Benchmarks & Equal-Width Matroid Barrier (`CP121-T` Theorem 1 & `CP121-P`)

| Milestone / Regime | Effective $c_2$ | Effective $\gamma = 2/c_2$ | Gap Closed (`4/3 -> 2` in $\gamma^{-1}$) | Status |
|---|---:|---:|---:|---|
| Upstream `CP121-T` Thm (1) line 2 (logistic $3/2$) | `1.5000000000` | `1.3333333333` | `0.00%` | Upstream |
| Sharp logistic constant $1/\ln 2$ (`CP121-T` §5 remark) | `1.4426950409` | `1.3862943611` | `11.46%` | Track 1 / Opus |
| Track 1 single-witness binary Takagi (`B_2`) | `1.1220994765` | `1.7823731691` | `75.58%` | Cross-certified (50 digits) |
| **NEW 2-Witness `4/5 B_2 + 1/5 S_6`** (`2×2` & `6×6` only!) | **`<= 1.1156595723`** | **`>= 1.7926615337`** | **`76.87%`** | **512-bit CERTIFIED (Thm A1)** |
| **NEW 2-Witness `161/200 B_2 + 39/200 S_12`** | **`<= 1.1139759734`** | **`>= 1.7953708587`** | **`77.20%`** | **512-bit CERTIFIED (Thm A1)** |
| **NEW 3-Witness `687/1000 B_2 + 3/50 S_10 + 253/1000 S_12`** | **`<= 1.1133577936`** | **`>= 1.7963677189`** | **`77.33%`** | **512-bit CERTIFIED (Thm A1)** |
| Weyl equidistributed binary-phase benchmark ($\kappa = \overline{\psi}$) | `1.1028428195` | `1.8134950554` | `79.43%` | 512-bit CERTIFIED value |
| **EQUAL-WIDTH MATROID BARRIER (scalar-spec bin-orthogonal witnesses & mixtures)** | **`>= 1.0653631601`** | **`<= 1.8772941236`** | **`86.93%`** | **512-bit CERTIFIED (Thm A3)** |
| Target `C_2` (unreached by equal-width scalar-spec bin-orthogonal witnesses) | `1.0000000000` | `2.0000000000` | `100.00%` | Blocked for this method by Thm A3 |

Note (shares computed in the $\gamma^{-1} = c_2/2$ convention; $\gamma$-scale shares in parentheses): our 3-witness bound (`1.796368`) closes **`77.33%`** (`69.46%` in $\gamma$) of the `4/3 -> 2` gap, **`88.96%`** (`85.12%` in $\gamma$) of the gap from `4/3` to the equal-width matroid barrier `1.877294`, and **`97.35%`** (`96.43%` in $\gamma$) of the gap from `4/3` to the Weyl binary-phase benchmark `1.813495` (with the `1.796–1.877` interval remaining open).

---

## 2. Theorem A1 — Doubled-Dual Witnesses & Multi-Witness Convex Averaging

### 2.1 The Doubled-Dual Unimodular Witness Construction ($S_{2m}$)

**Theorem A1.1 (Doubled-Dual Unimodular `CP121-P` Witnesses).**  
Let $M_m \in GL_m(\mathbf{Z})$ be any unimodular integer matrix whose first column is $\mathbf{1}_m$ and whose $m$ cyclic row shifts $\pi_s(k) = (s + k - 1 \bmod m) + 1$ ($s = 0, \dots, m - 1$) have all leading principal minors $\det((M_m)_{\pi_s(1..k), 1..k}) \ne 0$ ($k = 1, \dots, m$). Define the column-reversed inverse transpose $D_m := \operatorname{rev}(M_m^{-T}) \in GL_m(\mathbf{Z})$ and the $2m \times 2m$ matrix:
$$S_{2m} := \Bigl[\, M_m \otimes \begin{pmatrix} 1 \\ 1 \end{pmatrix},\; D_m \otimes \begin{pmatrix} 1 \\ 0 \end{pmatrix} \,\Bigr] \in GL_{2m}(\mathbf{Z}).$$
For any depth $n \ge 0$, let $B^{(n)}$ be `CP121-P §2`'s standard binary witness of size $d_n = 2^n$ (with internal free permutation variables $U^{(n)}$), let $R_1, \dots, R_{2m}$ be $2m$ independent internal free permutation variables, and let $V_{r, a}$ ($1 \le r \le 2m,\; 0 \le a < 2^n$) be independent final diagonal free permutation variables (one per color, as in `CP121-P §3`). Define:
$$W_{2m, n} := \operatorname{diag}(V_{r, a}) \cdot \bigl(\operatorname{diag}(R_1, \dots, R_{2m}) \otimes I_{2^n}\bigr) \cdot \bigl(S_{2m} \otimes B^{(n)}\bigr).$$
Then $W_{2m, n}$ is a valid unimodular `CP121-P` witness on $2m \cdot 2^n$ equal mass bins:
1. **Unimodularity:** Every factor has determinant $\pm 1$ over $\mathbf{Z}$ for every finite permutation matrix substitution.
2. **Exact Within-Bin & Cross-Bin Gram-Schmidt Orthogonality + Palindromic Duality:** Let $S_{2m} = Q_S R_S$ (real scalar Gram-Schmidt with unit upper-triangular $R_S$) and $B^{(n)} = Q_B R_B$ (`CP121-P §2` unit block-upper-triangular Gram-Schmidt with $Q_B^* Q_B = \operatorname{diag}(\mu^{(n)}_a) \otimes I_N$, $\mu^{(n)}_a = 2^{n - 2\operatorname{popcount}(a)}$). Because $\operatorname{diag}(V_{r, a})$ and $\operatorname{diag}(R_r) \otimes I_{2^n}$ are unitary on the left:
   $$W_{2m, n}^* W_{2m, n} = (S_{2m}^T S_{2m}) \otimes \bigl((B^{(n)})^* B^{(n)}\bigr),$$
   and $R_S \otimes R_B$ is unit block-upper-triangular in lexicographic bin order $(k, a)$, giving exact orthogonal residuals with constant squared length $\lambda_k(S_{2m}) \cdot \mu^{(n)}_a$ in bin $(k, a)$, where:
   $$\lambda(S_{2m}) = \bigl(2\lambda_1(M_m), \dots, 2\lambda_m(M_m),\; \tfrac{1}{2}\lambda_m(M_m)^{-1}, \dots, \tfrac{1}{2}\lambda_1(M_m)^{-1}\bigr), \quad \lambda_{2m+1-j}\lambda_j = 1,\; \lambda_1 = 2m,\; \lambda_{2m} = \frac{1}{2m}.$$
   *Proof of spectrum:* Columns $1..m$ are $M_m \otimes (1, 1)^T$, scaling every inner product by $2$, so their Gram-Schmidt lengths are $2\lambda_1(M_m), \dots, 2\lambda_m(M_m)$ and their span is $\mathbf{R}^m \otimes \operatorname{span}((1,1)^T)$. Projecting columns $(m+1)..2m$ orthogonally onto the complement $\mathbf{R}^m \otimes \operatorname{span}((1, -1)^T)$ sends $(1, 0)^T \mapsto \frac{1}{2}(1, -1)^T$ (norm $1/\sqrt{2}$), leaving $\frac{1}{\sqrt{2}} D_m \otimes (1, -1)^T$. Because $D_m = \operatorname{rev}(M_m^{-T})$ is the dual basis to $M_m$ in reverse order, its Gram-Schmidt squared lengths are $\lambda_m(M_m)^{-1}, \dots, \lambda_1(M_m)^{-1}$; multiplying by $\frac{1}{2}$ yields the exact palindromic right half.
3. **Exact `CP121-P §2` Eq. (4) & §3 Multi-Color Rank Lower Bound (Two-Stage Grassmannian Limit):**
   For each $s \in \{0, \dots, m - 1\}$ and $b \in \{0, 1\}$, define the permutation $\pi_{s, b}$ of $\{1, \dots, 2m\}$ sending column $k \in \{1..m\}$ to row $(\pi_s(k), b)$ and column $m + k$ to row $(\pi_s(m + 1 - k), 1 - b)$ (indexing row $(r, 0) = 2r - 1$ and $(r, 1) = 2r$). Every leading $k \times k$ minor ($k \le m$) equals $\det((M_m)_{\pi_s(1..k), 1..k}) \ne 0$. For $m + k$, subtracting row $(r, 1)$ from $(r, 0)$ for $r \in \pi_s(m+1-k..m)$ zeros the left $m$ columns on those rows and leaves $\pm (D_m)_{r, 1..k}$ on the right, so the $(m+k)\times(m+k)$ determinant factors as $\pm \det(M_m)\det((D_m)_{\pi_s^{\text{rev}}(1..k), 1..k})$, which is nonzero by Jacobi's complementary minor identity on $M_m^{-T}$. Averaging the $2m$ permutation matrices $P_{\pi_{s, b}}$ gives identically $\frac{1}{2m} J_{2m}$ (`0 // 1` error).

   Now let $V_{1, 0} \supseteq \dots \supseteq V_{2m, d_n - 1}$ be any decreasing flag in a scalar space $V$, and $W_{r, a} \subseteq V$ any fixed subspaces. Fix any $\pi \in \{\pi_{s, b}\}$ and any cyclic shift $\sigma \in \mathbf{Z}/d_n\mathbf{Z}$. First hold $B^{(n)}$ at `CP121-P §2`'s shift specialization $u_\sigma(\tau)$ (invertible for every finite $\tau > 0$). Because all $2m$ blocks share the *same* $B^{(n)}(u_\sigma(\tau))$, the subspaces $H_k(\tau) := B^{(n)}(u_\sigma(\tau))(\bigoplus_{a=0}^{d_n - 1} V_{k, a}) \subseteq V^{d_n}$ form a nested flag $H_1(\tau) \supseteq \dots \supseteq H_{2m}(\tau)$! Specialize $R_{\pi(k)} := t^{2m + 1 - k}$ ($k = 1, \dots, 2m$) and let $t \to \infty$ first (with $\tau$ fixed): for any $v \in H_k(\tau)$, solving $(S_{2m})_{\pi(1..k), 1..k} c^{(k)} = e_k$ and feeding $x^{(k)}(t) = (c^{(k)}_1 t^{-(2m+1-k)} v, \dots, c^{(k)}_k t^{-(2m+1-k)} v, 0, \dots, 0) \in \bigoplus_{j=1}^{2m} H_j(\tau)$ sends $((\operatorname{diag}(R) \otimes I)(S_{2m} \otimes B^{(n)}(u_\sigma(\tau)))) x^{(k)}(t) \to e_{\pi(k)} \otimes v$ (exact $0$ in rows $\pi(1..k-1)$, exact $v$ in row $\pi(k)$, $O(t^{-(i-k)})$ in rows $\pi(k+1..2m)$). Hence the image converges in the Grassmannian to $\bigoplus_{k=1}^{2m} e_{\pi(k)} \otimes H_k(\tau)$. Now take $\tau \to \infty$: because `CP121-P §2`'s specialization $u_\sigma(\tau)$ depends only on $\sigma$ (not on $V_{k, a}$), $H_k(\tau) \to \bigoplus_{a=0}^{d_n - 1} e_{\sigma(a)} \otimes V_{k, a}$ simultaneously for all $k$. Two applications of lower-semicontinuity of projected rank plus uniform averaging over the $2m$ permutations $\pi_{s, b}$ and $d_n$ cyclic shifts $\sigma$ proves `CP121-P` Eq. (4) with exact weight $\frac{1}{2m \cdot d_n}$. Linearizing the circuit with pre-final auxiliary unknowns preserves `CP121-P §3` verbatim. $\blacksquare$

### 2.2 Explicit `{-1, 0, 1}` Matrices Certified in Exact `BigInt` / `Rational{BigInt}`

All three seed matrices have entries strictly in `{-1, 0, 1}`, $|\det(M_m)| = |\det(S_{2m})| = 1$, exact palindromic spectra, and all $2m$ doubled-dual permutations verified directly in `BigInt` (`0 // 1` error) in [certify_frontier_a_multiwitness.jl](certifiers/certify_frontier_a_multiwitness.jl):
- **$M_3 \to S_6$ ($q = 6$):** $M_3 = \begin{pmatrix}1&0&0\\1&-1&-1\\1&1&0\end{pmatrix}$, $\lambda(S_6) = [6,\; 4,\; \tfrac{1}{3},\; 3,\; \tfrac{1}{4},\; \tfrac{1}{6}]$.
- **$M_5 \to S_{10}$ ($q = 10$):** $M_5 = \begin{pmatrix}1&1&1&-1&1\\1&-1&0&1&0\\1&0&1&1&1\\1&1&0&0&-1\\1&0&0&1&-1\end{pmatrix}$, $\lambda(S_{10}) = [10,\; \tfrac{28}{5},\; \tfrac{15}{7},\; \tfrac{32}{15},\; \tfrac{1}{8},\; 8,\; \tfrac{15}{32},\; \tfrac{7}{15},\; \tfrac{5}{28},\; \tfrac{1}{10}]$.
- **$M_6 \to S_{12}$ ($q = 12$):** $M_6 = \begin{pmatrix}1&1&1&1&0&1\\1&0&0&0&1&-1\\1&1&-1&0&0&-1\\1&0&-1&-1&1&1\\1&1&0&0&-1&1\\1&0&1&0&-1&0\end{pmatrix}$, $\lambda(S_{12}) = [12,\; 3,\; 8,\; \tfrac{2}{3},\; 2,\; \tfrac{1}{6},\; 6,\; \tfrac{1}{2},\; \tfrac{3}{2},\; \tfrac{1}{8},\; \tfrac{1}{3},\; \tfrac{1}{12}]$.  
  *(Remarkable property: $S_{12}$ saturates the exact universal matroid floor $\prod_{j \le k} \lambda_j = \max((12/k)^k, (12/(12-k))^{12-k})$ at **five** nontrivial levels $k \in \{1, 2, 6, 10, 11\}$, hitting $\frac{1}{2} h(t)$ identically at $t = 1/12, 1/6, 1/2, 5/6, 11/12$!)*

We also directly verified the tensor-composition Gram-Schmidt factorization in exact `Rational{BigInt}` on the $36 \times 36$ non-scalar permutation block matrix $S_6 \otimes B_2$ ($N = 3$ cyclic shift).

### 2.3 Multi-Witness Convex Averaging, Phase-Shift Cancellation & 512-Bit Certification

**Why averaging multiple witnesses strictly beats every single witness:**  
For any fixed continuous/step-function ordered test on $[0, 1]^2$, passing $n \to \infty$ in `CP121-T §3` Eq. (3) (using the same positive-definite metric $M = (B\operatorname{diag}(x)B^T)^{-1}$ and `CP121-T §6`'s $L^1$ compactness argument) bounds the *same* limiting $L_B(d)$, with the *same* $s_j$ and decreasing color marginals $m^F_c(t)$, by:
$$L_B(d) \le \sum_j s_j \log\|v_j\|_M - \tfrac{1}{2}\log\det M + \sum_c \int_0^1 \Phi^{(W_{q_r, \infty})}(t)\,d(-m^F_c(t))$$
for every valid witness family $W_{q_r, n}$ (since $\Phi^{(W_{q_r, n})}(t) \uparrow \Phi^{(W_{q_r, \infty})}(t)$ monotonically in $n$ as binary tent increments are nonnegative). Taking a convex combination with weights $\theta_r > 0$ ($\sum_r \theta_r = 1$) *before* passing to the concave majorant gives $\Phi_{\text{mix}, \infty}(t) := \sum_r \theta_r \Phi^{(W_{q_r, \infty})}(t)$. On $t \in [0, 1/q_r]$, $\Phi^{(W_{q_r, \infty})}(t) = \frac{1}{2} h(t) + t \cdot \psi(\log_2(1/t) - \log_2(q_r/2))$, where $\psi(\alpha)$ is the 1-periodic binary Takagi excess ($\psi(0) = 0$, peak $\psi(\log_2 3) = \frac{1}{2}(2\ln 2 - \ln 3) = 0.143841$). Thus $S_6$ and $S_{12}$ phase-shift binary Takagi's worst peaks $t_k = \frac{1}{3\cdot 2^k}$ directly into exact zero valleys $\frac{1}{2} h(t_k)$, strictly depressing the concave envelope!

**Exact Finite-Vertex 512-Bit Proof Method (zero infinite approximation, zero tail truncation):**
1. Bound $T_\infty(u)$ pointwise on $[0, 1]$ by the continuous exact rational piecewise-linear function $T_{d, K}^{\text{ub}}(u) = \sum_{j=0}^{d-1} 2^{-j}\operatorname{dist}(2^j u, \mathbf{Z}) + 2^{-d} \widehat{C}_K^{\text{ub}}(2^d u \bmod 1)$, where $\widehat{C}_K^{\text{ub}}(x) = \min(\frac{2}{3}, \min_{1 \le j \le K}(j\min(x, 1-x) + \frac{2}{3\cdot 2^j})) \ge \widehat{C}(x) \ge T_\infty(x)$. This gives a finite-vertex piecewise-linear upper bound $\Psi_{d, K}^{\text{ub}}(t) \ge \Phi_{\text{mix}, \infty}(t) \ge \Phi_{\text{mix}, n}(t)$.
2. Construct a symmetric concave piecewise-linear majorant $F(t)$ on $[0, 1]$ satisfying exact dyadic self-similarity $F(t/2) = \frac{\ln 2}{4} t + \frac{1}{2} F(t)$ on $[0, t^*]$ ($t^* \le t_{\text{cut}} = 1/q_{\max}$).
3. Independently verify in 512-bit `BigFloat`: (a) exact dyadic seam identity (error $\le 10^{-155}$); (b) strict global concavity across all vertices and across the dyadic seam $t^*/2$ (zero tolerance); (c) strict domination $F(v) > \Psi_{d, K}^{\text{ub}}(v)$ at **every** exact rational vertex $v$ of $\Psi_{d, K}^{\text{ub}}$ on $[t^*/2, 1/2]$ (minimum margin $> 10^{-72} > 0$). By concavity of $F$ and halving induction on $[0, t^*]$, $F(t) \ge \Phi_{\text{mix}, \infty}(t) \ge \Phi_{\text{mix}, n}(t)$ holds for **all** $t \in [0, 1]$ and **all** $n \ge 0$.
4. Compute the exact global 2D bathtub supremum $c_2(F) = \sup_{s \in (0, 1)} 2 V_2(F; s) / H(s)$ via exact octave convolution grouping up to $K_{\text{tail}} = 220$ (exact geometric sums for Left-Right pairs; exact closed-form un-enumerated tail mass `< 10^{-65}` and integral added at the start of the sweep, explicitly asserting `min_unenum_slope >= 0.5*z0 + 2*C_F` so every omitted block sits strictly above the threshold at $s_0$; total 2D mass verified $= 1$ to `< 5e-153`), combined with the exact monotonic $\operatorname{Gamma}(2, 1)$ analytic tail upper bound for all $s \le s(130) \approx 4.56 \times 10^{-55}$ (using the true inequality $H(s) \ge s\log(1/s) + s - s^2$ for all $s \in (0, 1]$, fixing Track 1's B1-1 bug). By quasiconvexity of $(\alpha + \beta s)/H(s)$ on every linear segment between breakpoints, checking every breakpoint proves the exact global supremum. Note that `T_ub_rational` is strictly continuous everywhere including at outer bin boundaries $u = 0, 1$ (returning $\frac{2}{3\cdot 2^{d+K}}$ so $\Psi_{d, K}^{\text{ub}}$ has zero downward jump discontinuities).

**Certified 50-Digit Receipts** (from `certify_frontier_a_multiwitness.jl`):
- **2-Witness `4/5 B_2 + 1/5 S_6`** (`10,393` vertices checked, `58,858` exact 2D blocks, `mass_err = 4.55e-153`):
  - `c_2   <= 1.11565957231346369552720454551820515637903982504247`
  - `gamma >= 1.79266153370847939160985721182686600859702869653677`
- **2-Witness `161/200 B_2 + 39/200 S_12`** (`19,100` vertices checked, `80,722` exact 2D blocks, `mass_err = 4.48e-154`):
  - `c_2   <= 1.11397597341022232009179778233965064197660449175873`
  - `gamma >= 1.79537085874247917993600822927727498660288350933880`
- **3-Witness `687/1000 B_2 + 3/50 S_10 + 253/1000 S_12`** (`32,552` vertices checked, `566,407` exact 2D blocks, `mass_err = 2.54e-153`):
  - `c_2   <= 1.11335779358165792004538758184238508589369621985103`
  - `gamma >= 1.79636771892171817669696409593880958449177629725744`

---

## 3. Theorems A2 & A3 — Exact Down-Set Sharpness & Universal Matroid Barrier Below $C_2$

### 3.1 Theorem A2 (Exact 2D Down-Set Sharpness of Binary `CP121-P` & §6 Tightness)

On single-witness binary `CP121-P`, the 2D bathtub maximizer $D_9 = \{G(x) + G(y) \ge 9\}$ (exact mass $s^* = 35/6912$, $E_G = 89/1728$, $c_2 = 1.1220994765262770\dots$) **is itself a 2D down-set** whose marginals jump exclusively at triadic touchpoints $t_k = \frac{1}{3\cdot 2^k}$ and $1 - t_k$, where $\Phi_\infty(t_k) = \widehat{\Phi}_\infty(t_k)$ identically! Pairing the rounded down-set $D_9(m)$ with its complement partner on $B = (1, 1)$ gives $s_1 + s_2 = 1$ and $A = A' = H(s_1) = \sum h(w)$ (confirming `independent audit` #7 that §6 bookkeeping is sharp at $\gamma = 2/c_2$). Exact $O(N^2)$ Lagrangian 2D down-set DP on the actual discrete oscillating $L_m(x) + L_m(y)$ in [certify_frontier_a_barriers.jl](certifiers/certify_frontier_a_barriers.jl) climbs monotonically:
- `m = 4..10`: `1.003519 -> 1.042483 -> 1.068508 -> 1.085752 -> 1.098324 -> 1.106840 -> 1.112217` (and rounded $D_9(10)$ already achieves `1.101790`), converging to `1.1220994765262770...`.

### 3.2 Theorem A3 (Matroid-Base-Count Barrier Below $C_2$ for Equal-Width Scalar-Specialization Bin-Orthogonal Witnesses)

**Theorem A3 (Barrier for Equal-Width Strictly Bin-Orthogonal Scalar-Specialization Witnesses & Convex Mixtures).**  
Let $\{W^{(r)}\}$ be **any** family of unimodular `CP121-P` witnesses $B \in GL_q(\mathbf{Z}[F_r])$ on **$q$ equal-width mass bins** (arbitrary $q$, non-triangular, non-iterated, arbitrary doubly-stochastic uniform permutation mixtures) whose `CP121-P §2` Eq. (4) rank lower bound holds via commutative scalar specializations on $V = \mathbf{C}$, and which is strictly bin-orthogonal ($r_j^* r_j = \lambda_j I$). Then:

1. **Lemma A3.1 (Cross-Bin Hadamard vs. Within-Bin Gram–Schmidt; Unverified Commutative Remark):**  
   By unimodularity, the Fuglede-Kadison determinant satisfies $\log \Delta_{\text{FK}}(B) = \frac{1}{2}\sum_{j=1}^q \tau(\log(r_j^* r_j)) = 0$. For any *cross-bin-only* (constant-per-bin) Hadamard bound $L_j = \frac{1}{2}\log \tau(r_j^* r_j)$, strict concavity of $\log$ forces $\Phi(1) = \frac{1}{2q}\sum_j \log \tau(r_j^* r_j) \ge 0$, with equality iff every $r_j^* r_j = \lambda_j I$ (strict bin-orthogonality; any $\Phi(1) > 0$ gives $c_2 = +\infty$ on $B = (1, 1)$ at $s_1 = \delta, s_2 = 1-\delta$). Note: `CP121-T §§2, 4` *does* allow subtracting earlier vectors within the same bin (yielding $\Phi(1) = \frac{1}{q}\log\Delta_{\text{FK}}(B) = 0$ via Szegő's limit theorem even without bin-orthogonality). *(Unverified remark — proposed by the Gemini 4 Neon High swarm red-team in an earlier internal audit §2.2, NOT encoded in the certifiers and NOT verified by the independent verification:* on commutative abelianizations $\mathbf{T}^r$ even with within-bin Gram–Schmidt, applying AM–GM plus Mahler measure $\int_{\mathbf{T}^r}\log|p(z)|\,dz \ge 0$ to $\frac{1}{2}\int_{\mathbf{T}^r}\log(\sum_{|R|=k}|\det B_{R,1:k}(z)|^2)\,dz$ is proposed to yield the same $\frac{1}{2}\log|\mathcal{B}(M_k)|$ floor; this non-bin-orthogonal extension remains uncertified here.)

2. **Lemma A3.2 (Parseval–Cauchy–Binet on $\mathbf{T}^r$ for Bin-Orthogonal Non-Abelian $B \in GL_q(\mathbf{Z}[F_r])$):**  
   For any strictly bin-orthogonal $B \in GL_q(\mathbf{Z}[F_r])$, evaluating $r_i(z)^* r_j(z) = \lambda_j \delta_{ij}$ at $z \in \mathbf{T}^r$ (the abelianization $*$-homomorphism $F_r \to \mathbf{T}^r$) and integrating Cauchy-Binet over Haar measure on $\mathbf{T}^r$ yields:
   $$\prod_{j=1}^k \lambda_j = \sum_{|R| = k} \int_{\mathbf{T}^r} \bigl|\det B_{R, 1:k}(z)\bigr|^2\,dz \ge \bigl|\mathcal{B}(M_k)\bigr|,$$
   because every nonzero integer Laurent polynomial $\det B_{R, 1:k}(z)$ has Parseval $L^2$-norm $\ge 1$, where $M_k$ is the rank-$k$ linear matroid of rows of $B_{:, 1:k}(z)$ over $\mathbf{Q}(z_1, \dots, z_r)$.

3. **Lemma A3.3 (5-Line Ordered-Base Counting Proof of Universal Matroid Base-Count Lower Bound):**  
   Applying `CP121-P` Eq. (4) on $V = \mathbf{C}$ with $V_1 = \dots = V_k = \mathbf{C}$, $V_{k+1} = \dots = V_q = 0$, and $W_j = \mathbf{C}$ on $S \subseteq \{1..q\}$, $W_j = 0$ on $T = S^c$, gives $\operatorname{rk}_{M_k}(T) \ge \frac{k}{q}|T|$ for every $T \subseteq \{1..q\}$. Hence every rank-$j$ flat $F_j$ of $M_k$ satisfies $|F_j| \le \frac{jq}{k}$, leaving at least $q - \frac{jq}{k} = \frac{q}{k}(k - j)$ elements outside $F_j$ to extend any independent $j$-tuple to an independent $(j+1)$-tuple. Multiplying over $j = 0, \dots, k - 1$ gives $k!\,|\mathcal{B}(M_k)| \ge \prod_{j=0}^{k-1}\frac{q}{k}(k - j) = (q/k)^k k!$, so $|\mathcal{B}(M_k)| \ge (q/k)^k$. By matroid duality on $B^{-T}$ (where $|\mathcal{B}(M_k)| = |\mathcal{B}(M_k^*)| \ge (q/(q-k))^{q-k}$), we obtain the exact symmetric pointwise floor at every grid point $t = k/q$:
   $$\Phi^{(B)}\Bigl(\frac{k}{q}\Bigr) \ge \frac{1}{2}\max\bigl(h(k/q),\; h(1 - k/q)\bigr).$$
   *(Corollary — Sharp Odd-$q$ Parity Obstruction for Self-Iterated Witnesses: for odd $q$, $(B^{-1} B)_{q, 1} = 0$ under augmentation $\epsilon: \mathbf{Z}[F_r] \to \mathbf{Z}$ cannot sum $q$ odd integers to $0$, forcing $\max(\lambda_1, 1/\lambda_q) \ge q + 1$; at $q = 3$, this forces any **self-iterated** witness $W_3^{\otimes n}$ to satisfy $\lim_{n \to \infty} 2\Phi^{(W_3^{\otimes n})}(3^{-n})/H(3^{-n}) \ge \ln 4 / \ln 3 = 1.26186 > 1.12210$, ruling out self-iterated $q = 3$ witnesses from beating binary Takagi — while leaving single-layer $S_3 \otimes B^{(n)}$ or mixtures outside that sub-claim.)*

4. **Main Barrier Proof:**  
   Every valid bin-orthogonal witness — and every convex mixture of them — satisfies $\Phi(t) \ge \frac{1}{2}\max(h(t), h(1 - t))$ at every grid point (and hence in the limit $d_n \to \infty$ everywhere on $[0, 1]$). The least concave majorant $\Phi_{\text{floor}}(t)$ equals $\frac{1}{2}h(t)$ on $[0, 1/e]$, constant $\frac{1}{2e}$ on $[1/e, 1 - 1/e]$, and $\frac{1}{2}h(1 - t)$ on $[1 - 1/e, 1]$. Its derivative $Y = 2\Phi'_{\text{floor}}(U)$ has exact closed-form Laplace-plus-atom distribution ($\Pr(Y=0)=1-2/e$, $\Pr(Y = \pm \operatorname{Exp}(1)) = 1/e$). Crucially, the explicit 2D down-set $D^* = \{Y_1 + Y_2 \ge z^*\}$ ($z^* \approx 11.86075$, $s^* \approx 1.46207 \times 10^{-5}$) has **constant marginals on $[1/e, 1 - 1/e]$** (zero jumps where $\Phi_{\text{floor}}$ strictly exceeds $\frac{1}{2}\max(h(t), h(1-t))$!), so discrete summation by parts on $B = (1, 1)$ depends *only* on the pointwise lower bound $\frac{1}{2}\max(h(t), h(1-t))$. Solving $g'(z^*) = 0$ in 512-bit `BigFloat` (`certify_frontier_a_barriers.jl`) certifies:
   - `c_2^{floor} = 1.06536316013262279990517048208443939211815347290561 > 1`
   - `gamma_floor = 1.87729412358413819855076315314529979775588672657945 < 2`
   - Independent finite-grid SBP check on $D^*(d_n)$ (`d_n = 20k .. 2M`): **`0` jumps in `[1/e, 1 - 1/e]`**, `c_2(SBP): 1.01678 -> 1.04158 -> 1.06396 -> 1.06526 -> 1.065363`.
   - Exact 512-bit Takagi moment series for the Weyl equidistributed binary-phase limit: `psi_bar = 0.1009218522...`, `c_2^{Weyl} = 1.1028428195...`, `gamma_Weyl = 1.8134950554...`. $\blacksquare$

---

## 4. Frontier B — Non-Commuting Rank/Ingleton Obstruction (B1) & Modular-Flag Boundary (B2)

### 4.1 Theorem B1 (10-Partition Non-Commuting Modular-Lattice / Ingleton Obstruction)

**Theorem B1 (Hilbert-Free, Diagonal-Bit-Free 10-Partition Obstruction).**  
Let $r$ be **any** linearly representable rank function over any division ring/field $\mathbf{K}$, or any continuous-dimension modular lattice / finite von Neumann factor rank function, assigning a single subspace/element $V(P)$ to each of just **10** Case-I split-square partitions across **two** frames `12|34` and `13|24` (with **zero** diagonal parity bits $B_{ab}$ and **zero** Hilbert-space Gram matrix!):
$$\{B_1,\; B_2,\; D_{12},\; D_{13},\; U_{12,00},\; U_{12,01},\; U_{12,11},\; U_{13,10},\; C_{12,1,0},\; C_{12,2,0}\}.$$
Suppose $r$ satisfies: (i) entropy ranks ($1, 1, 2, 2, s, s, s, s, \frac{3}{2}, \frac{3}{2}$, where $s = 2 - \frac{3}{4}\log_2 3$), (ii) refinement $P \preceq Q \implies V(P) \le V(Q)$, (iii) pair independence $r(B_1 \vee B_2) = 2$ and $r(D_{12} \vee D_{13}) = 3$, and (iv) just **three** $S_{16}$ contingency-table pair-rank symmetries:
1. $r(U_{12,00} \vee U_{12,11}) = r(U_{12,00} \vee U_{12,01})$,
2. $r(U_{12,11} \vee C_{12,1,0}) = r(U_{13,10} \vee C_{12,1,0}) = r(U_{12,11} \vee C_{12,2,0})$,
3. $r(U_{12,11} \vee B_1) = r(U_{13,10} \vee B_1) = r(U_{12,11} \vee B_2)$.

**6-Line Exact Proof (no Hilbert space, no Gram PSD):** Write $I(X; Y) := r(X) + r(Y) - r(X \vee Y)$ and $I(X; Y \mid Z) := r(X \vee Z) + r(Y \vee Z) - r(Z) - r(X \vee Y \vee Z) \ge 0$.
1. $0 \le I(U_{13,10}; C_{12,1,0} \mid B_1) \le I(D_{13}; D_{12} \mid B_1) = 2 + 2 - 1 - 3 = 0 \implies I(U_{13,10}; C_{12,1,0}) = I(U_{13,10}; B_1)$.
2. By symmetries (2)–(3), $I(U_{12,11}; C_{12,1,0}) = I(U_{12,11}; B_1)$ and $I(U_{12,11}; C_{12,2,0}) = I(U_{12,11}; B_2)$, so $I(U_{12,11}; C_{12,1,0} \mid B_1) = I(U_{12,11}; C_{12,2,0} \mid B_2) = 0$.
3. By submodular data processing ($U_{12,00} \preceq C_{12,1,0}, C_{12,2,0}$), $I(U_{12,11}; U_{12,00} \mid B_1) = I(U_{12,11}; U_{12,00} \mid B_2) = 0$.
4. By **Ingleton's inequality** (exact in every modular lattice / linear rank geometry!) on $(U_{12,11}, U_{12,00}; B_1, B_2)$:
   $$I(U_{12,11}; U_{12,00}) \le I(U_{12,11}; U_{12,00} \mid B_1) + I(U_{12,11}; U_{12,00} \mid B_2) + I(B_1; B_2) = 0 + 0 + 0 = 0.$$
5. By submodularity inside $C_{12,1,0}$ ($U_{12,00}, U_{12,01} \preceq C_{12,1,0}$):
   $$I(U_{12,00}; U_{12,01}) = 2s - r(U_{12,00} \vee U_{12,01}) \ge 2s - \tfrac{3}{2} = \tfrac{5}{2} - \tfrac{3}{2}\log_2 3 = +0.1225562489182657\dots > 0.$$
6. By symmetry (1), $0 = I(U_{12,00}; U_{12,11}) = I(U_{12,00}; U_{12,01}) \ge 2s - \frac{3}{2} > 0$. Contradiction! $\blacksquare$

**Sharp Constructive Boundaries Certified by Exact `Rational{BigInt}` Rank** ([certify_frontier_b_noncommuting.jl](certifiers/certify_frontier_b_noncommuting.jl)):
- **Classical Shannon polymatroid on all 76 partitions IS feasible:** Ordinary Shannon entropy satisfies all axioms + full $S_{16}$ symmetry and violates Ingleton on `(U12_0, U12_3; B1, B2)` by the exact gap `+0.1225562489182657`.
- **Boundary 2A — Single 4-letter factor IS linearly representable with full $S_4$ symmetry (unlike Bessel/Hilbert!):** Explicit integer subspace realization of all 15 partitions in $\mathbf{Q}^{80}$ for rational $s_{\text{rat}} = 4/5 \in (3/4, 1)$ ($M = 40$; same symbolic family works for every rational $s_{\text{rat}} \in (3/4, 1)$ approaching irrational $s = 2 - \frac{3}{4}\log_2 3$): all 15 dimensions exact, all 105/105 pairs distinct, all 45 refinements exact, all 16 $S_4$ pair orbits identical in exact `Rational{BigInt}` rank.
- **Boundary 2B — ALL 60 $C$-free partitions across ALL 10 $K_5$ triangles / ALL 15 frames (`CP113-X §5`) ARE linearly representable:** Explicit signed-$K_5$ graphic subspace realization in $\mathbf{Q}^{40}$ ($M = 10$, $s_{\text{rat}} = 4/5$, setting edge $\{i, j\} \mapsto (v_j - v_i) \otimes \mathbf{Q}^M$ with $v_0 = 0, v_a = e_a$ so all 10 triangles of $K_5$ are coplanar over $\mathbf{Q}$!): all $\binom{60}{2} = 1,770$ pairs certified in exact `Rational{BigInt}` rank (`70` refinements exact, `770` independent pairs zero-intersection, all `13` $S_{16}$ pair orbits identical).

**Direct X-Ray Link to Alpöge's Lean-Verified Existence Proof (`v827334`, decoded in #9):**  
the released Lean 4 core (`M44547` / `M91195` / `M37296`) shows that `v827334` *is* a modular-lattice rank geometry with full $S_{16}$ symmetry (`move`), no joint Gram matrix on incomparable pairs, and comparable-pair Gaussian laws (`normal`). Theorem B1 rules out collapsing `v827334` to a single modular submodule $V(P)$ of dimension $H(P)$ per partition: Ingleton kills every such single-subspace model across just 2 frames, directly illuminating why `v827334`'s continuous $\mathbf{R}$-indexed filtration architecture avoids the single-subspace modular-lattice obstruction.

### 4.2 Theorem B2 (1-Line Hilbert-Free Obstruction & Sampled Non-Euclidean Consistency for `CP112-X §1` Eq. 1–3)

Moving to actual continuous non-commuting modular-lattice Gaussian filtrations (as in `CP112-X §1` and `v827334`), we extract all 35 $S_{16}$ pair orbits (19 fixed, 16 free) and all 47 distinct `CP112-X` Eq. (1) product inequalities on the 76 partitions (`certify_frontier_b_noncommuting.jl`):
1. **1-Line Hilbert-Free Obstruction to Extending `CP112-X §4` / `CP121-X §2` to $S_{16}$ (Binding Even Inside `v827334`!):**  
   Because $B_2$ (support `{2}`) and $C_{13,1,0}$ (support `{1, 3}`) have **disjoint supports** (hence independent even under `v827334`'s `prod`/`add` axioms!) and $Q = B_2 * C_{13,1,0}$ refines $U_{12,2}$ ($x_1 = 1, x_2 = 0$), `CP112-X` Eq. (1) requires $\langle B_2, U_{12,2}\rangle + \langle C_{13,1,0}, U_{12,2}\rangle \le s$ (zero Hilbert assumption!). Moreover, $(C_{13,1,0}, U_{12,2})$ has the exact single-factor merged-singleton contingency table `[0,0,4; 4,4,4]` (identical to $(C_{12,1,0}, U_{12,2})$, programmatically asserted in `certify_frontier_b_noncommuting.jl`). Assigning the single-factor values $s/2$ (`bit-singleton`) and $3s/4$ (`merged-singleton`, from `CP112-X §4` / `CP121-X §2`) gives $5s/4 > s$ — exact strict defect **$+s/4 = \frac{1}{2} - \frac{3}{16}\log_2 3 = +0.2028195311147832 > 0$**. (Note: upstream `CP121-X` explicitly disavows full $S_{16}$ symmetry; this proves no $S_{16}$-invariant extension of its single-factor pair-functional table can survive even in a non-commuting modular-lattice filtration!)
2. **Sampled Numerical Consistency of Non-PSD Pair-Functional Matrix `x_add` (Not a Proof of Filtration Existence):**  
   Lowering the cross-frame/merged $(U, C)$ pair entries to $p = s/2$ modifies **just 4** of the 16 free orbits from classical Shannon MI (`(B1, U12_0)`, `(D12, U13_0)`, `(U12_2, C13_1_0)`, `(U12_1, C13_1_0)` $\mapsto p = s/2$, plus crossed `<X, Y> = <X, Y'> = p + 1/2 = 0.905639`). Note that its $52 \times 52$ Case-I block has **$\lambda_{\min} = -0.682195 < 0$** ($76\times 76$: $\lambda_{\min} = -1.107861 < 0$), so `x_add` is strictly non-PSD and **not** a Euclidean covariance matrix. It is **numerically consistent with all checked necessary conditions (sampled)** of `CP112-X §1` Eq. (1)–(3):
   - In `certify_frontier_b_noncommuting.jl` (`Float64`, `1e-12` tolerance): max violation `2.22e-16` across all **47** Eq. (1) product inequalities, all **216,600** exact Eq. (2) triples $(a, b; c)$, **53,361** sampled weighted 4-tuples (17 positive-quadrant angles on 22 representative partitions), all Eq. (3) projections, and the $3\times 3$ crossed $(X, Y, Y')$ block ($\lambda_{\min} = +0.716917 > 0$).
   - Independent **independent verification** 256-bit `BigFloat` re-check (independent verification): max violation **`1.7e-77`** (pure rounding noise at sampled points), with a positive control (setting `(U12_2, C13_1_0)` to `3s/4`) tripping cleanly at `0.406`.
   - Additional sampled check by the **Gemini 4 Neon High** swarm red-team (`probe_b2_valid_eq2.jl`, run after an Opus 429 fallback — NOT a Claude gate check): `0.0000000000` max violation across all 4,062,675 unweighted 4-tuples, top 4,719 weighted 4-tuples, 750,925 indep-vs-indep pairs (sizes 3–4), and `76 × 2,095` Eq. (3) checks.
   - Because weighted 4-tuples and higher-order modular-lattice filtration laws are only sampled (not exhaustively verified over all angles and all 76 partitions), this establishes numerical consistency with checked necessary conditions rather than a certificate of filtration existence.

---

## 5. Hostile-Skeptic Pre-Empt (Exact Boundaries, Attribution & What Remains Open)

1. **Inherited upstream steps:** Theorem A1 sharpens the witness + scalar-inequality engine (`CP121-P §§2–4` and `CP121-T §§3–5`) with zero added hypotheses beyond upstream `CP121-P §§1, 3` (free permutation lemma & multi-color combining) and `CP121-T §§2–3, 6` (real Gram-Schmidt volume argument, dual determinant & $L^1$ extension from nested grids to continuous ordered tests), which are inherited unchanged.
2. **Exact scope of Theorem A3 (Equal-Width Scalar-Specialization Matroid Barrier):** Theorem A3 as proved and certified seals **equal-width**, strictly bin-orthogonal scalar-specialization witnesses (and arbitrary convex mixtures of them) below $\gamma \le 1.877294 < 2$. It rules out that specific method, **not** Frontier A in general; the `1.796–1.877` interval remains open, and unequal-width bin constructions, non-bin-orthogonal witnesses using within-bin Gram–Schmidt (whose commutative Mahler-measure remark by Gemini 4 Neon High remains unverified/uncertified), non-abelian witnesses over $\mathbf{Z}[F_r]$ whose inner rank exceeds commutative rank on $\mathbf{T}^r$, and genuinely coupled two-packet matrix-level estimates bypassing separate $E$/$F$ Hadamard averaging in `CP121-T §5` lie outside the certified scope of Theorem A3.
3. **Exact scope of Theorem B1 vs. `v827334`:** Theorem B1 rules out single-subspace modular-lattice representations $P \mapsto V(P)$ with $r(V(P)) = H(P)$; it does *not* contradict Alpöge's Lean-verified `v827334`, which uses continuous $\mathbf{R}$-indexed Gaussian filtrations. Theorem B2 proves the exact 1-line Hilbert-free obstruction to $S_{16}$-extending `CP112-X §4` / `CP121-X §2` and exhibits a non-PSD pair-functional matrix `x_add` numerically consistent with sampled `CP112-X` Eq. (1)–(3) conditions; constructing an explicit finite/constructive 16-letter filtration (without Zorn's Lemma) remains open.
4. **Independent Verification & Attribution:** All three certifiers (`certify_frontier_a_multiwitness.jl`, `certify_frontier_a_barriers.jl`, `certify_frontier_b_noncommuting.jl`) were independently re-executed (line-for-line output match, exit `0`) and cross-checked with an independent base-Julia `Rational{BigInt}` probe covering the math cores of A1/A2/A3/B1/B2 plus a 256-bit `BigFloat` re-check of B2's sampled constraints (`max viol = 1.7e-77` with working positive control `0.406`). An earlier internal audit pass also verified the 4.06M unweighted 4-tuple check; the non-bin-orthogonal commutative Mahler-measure remark remains explicitly marked unverified/uncertified.

---

## 6. Verification Receipts & Reproducibility

Reproduce all three certifiers and the `NeuralLSP` gate with:

`julia +1.13.5 certifiers/certify_frontier_a_multiwitness.jl`  
`julia +1.13.5 certifiers/certify_frontier_a_barriers.jl`  
`julia +1.13.5 certifiers/certify_frontier_b_noncommuting.jl`

| Script | Exit | Wall Time | Peak RSS | Swaps | NeuralLSP (`e/w/h`) |
|---|---:|---:|---:|---:|---:|
| [certify_frontier_a_multiwitness.jl](certifiers/certify_frontier_a_multiwitness.jl) | `0` | `58.97 s` | `2.40 GiB` | `0` | `0e/0w/0h` |
| [certify_frontier_a_barriers.jl](certifiers/certify_frontier_a_barriers.jl) | `0` | `3.55 s` | `341.9 MB` | `0` | `0e/0w/0h` |
| [certify_frontier_b_noncommuting.jl](certifiers/certify_frontier_b_noncommuting.jl) | `0` | `14.10 s` | `504.1 MB` | `0` | `0e/0w/0h` |

---

## 7. Substrate Field Report & ABC 2-Line Floor Challenge

**Substrate Field Report (`NeuralLSP` / Pure Julia 1.13.5):**
- **Wins:** `NeuralLSP` (`NLSP-S0017`, `NLSP-S0009`, `NLSP-S0006`, `NLSP-S0012`, `NLSP-T0002`) caught real Julia pitfalls automatically — hash-randomized `Dict` iteration in `entropy_bits_bf`, closure boxing on `best` and `pair_orbit`, allocating slices inside loops, unconditional `PASS` prints, and row-major elimination loops — turning them into clean $O(1)$-row-swap `Vector{Vector{Rational{BigInt}}}` Gaussian elimination with zero suppressions (`0e/0w/0h`).
- **Friction:** `lint_project` returns a NamedTuple `(; report, per_file_ms)` rather than `LintReport` directly (minor ergonomics trap when piping to `format_report_terminal`), and `NLSP-S0017` flags symmetric-matrix fill `A[i, j] = A[j, i] = v` inside a single triangular loop even when `Symmetric(A, :U)` is cheaper/cleaner.
- **Suggestions:** Export a one-liner `NeuralLSP.lint_summary(dir)` returning `(errors, warnings, hints, formatted_text)` so agents don't need to inspect `Diagnostic` enum internals, and extract a small standalone pure-Julia helper for exact `Rational{BigInt}` unimodular determinant / rank / Gram-Schmidt certification.

**ABC 2-Line Floor Challenge:**
- **Shrink / Unify:** Consolidate the duplicated exact `Rational{BigInt}` Gaussian elimination / Gram-Schmidt helpers across `certify_frontier_a_multiwitness.jl` and `certify_frontier_b_noncommuting.jl` into a single shared 40-line `ExactRatLinAlg` helper if these scripts are promoted into a package.
- **Question the Floor:** Both Theorem A3 (scalar-specialization barrier `1.8773 < 2`) and `v827334` (Zorn/compactness flat price) suggest the real hidden floor in `CP121-T` is **decoupling $E$ and $F$ via separate Hadamard bounds** — can a genuinely coupled 2-packet matrix-level estimate (or a noncommutative-rank-exceeding-commutative-rank witness over $\mathbf{Z}[F_r]$) break straight through `1.8773` to $C_2$?
